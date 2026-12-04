import Lake
open Lake DSL

/-!
# lean-chat build configuration

Targets:
* `LeanChat`          — the library: protocol, OpenPGP, client/server logic, formal model and proofs.
* `lean-chat`         — the client CLI (`Main.lean`).
* `lean-chat-server`  — the HTTP/HTTPS relay server (`ServerMain.lean`).
* `Audit`             — the trust-boundary audit (`Audit/`), shared by `trust-report` and the tests.
* `trust-report`      — audits the trust boundary and the axioms used by the proofs (`TrustReport.lean`).
* `tests`             — the `lake test` driver (`Test/Main.lean`).
* `leanchat_c`        — static library of the C code (`c/`): vendored Monocypher and BearSSL plus our
                        binding shims, compiled with the clang that ships with the Lean toolchain and
                        linked into every executable.
-/

package «lean-chat» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib LeanChat

/-! ## C code

The C code is compiled *freestanding*: no system C headers are used. Lean's bundled clang has compiler
headers (`stdint.h`, ...) but no libc headers on Windows, so `c/include/string.h` declares the few libc
functions the vendored code calls. The linker resolves them from the C runtime that Lean executables
already link. The build is therefore identical on every OS and needs no system compiler.
-/

/-- BearSSL configuration: every CPU- and OS-specific backend off (see `c/shim/bearssl_portable.c`). -/
def bearsslFlags : Array String := #[
  "-DBR_AES_X86NI=0", "-DBR_SSE2=0", "-DBR_RDRAND=0", "-DBR_POWER8=0",
  "-DBR_USE_URANDOM=0", "-DBR_USE_WIN32_RAND=0",
  "-DBR_USE_UNIX_TIME=0", "-DBR_USE_WIN32_TIME=0"
]

/-- BearSSL sources that include compiler intrinsic headers even with their features disabled.
    They are replaced by `c/shim/bearssl_portable.c`. Paths relative to `c/vendor/bearssl/src`. -/
def excludedBearsslSources : List String := [
  "symcipher/aes_x86ni.c", "symcipher/aes_x86ni_cbcdec.c", "symcipher/aes_x86ni_cbcenc.c",
  "symcipher/aes_x86ni_ctr.c", "symcipher/aes_x86ni_ctrcbc.c",
  "hash/ghash_pclmul.c", "symcipher/chacha20_sse2.c", "rand/sysrng.c"
]

/-- All `.c` files under `dir`, sorted, as paths relative to `dir` with `/` separators. -/
def cSourcesIn (dir : System.FilePath) : IO (Array String) := do
  let files ← dir.walkDir
  let rels := files.filterMap fun f =>
    if f.extension == some "c" then
      let rel := (f.toString.drop (dir.toString.length + 1)).toString
      some (rel.map fun c => if c == '\\' then '/' else c)
    else none
  return rels.qsort (· < ·)

/-- A trace of every `.h` file under `dir`, so that editing any header rebuilds the C objects
    (`buildO` itself only tracks the `.c` file). -/
def headerTrace (dir : System.FilePath) : IO BuildTrace := do
  let headers := ((← dir.walkDir).filter (·.extension == some "h")).qsort (·.toString < ·.toString)
  headers.foldlM (init := BuildTrace.nil "C headers") fun t h => do
    return t.mix (BuildTrace.ofHash (← computeTextFileHash h) h.toString)

/-- Compile one C file into `build/c/<group>/<rel>.o`. -/
def compileC (pkg : Package) (group : String) (dir : System.FilePath) (rel : String)
    (includes flags : Array String) (headers : BuildTrace) : FetchM (Job System.FilePath) := do
  let src := dir / rel
  let oFile := pkg.buildDir / "c" / group / (rel ++ ".o")
  buildO oFile (← inputTextFile src) includes flags (← getLeanCc) (extraDepTrace := pure headers)

extern_lib leanchat_c pkg := do
  let cDir := pkg.dir / "c"
  let bear := cDir / "vendor" / "bearssl"
  let mono := cDir / "vendor" / "monocypher" / "src"
  -- Include paths: not traced (weak), so moving the checkout doesn't force a rebuild.
  let includes := #[
    "-I", (cDir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-I", (bear / "inc").toString, "-I", (bear / "src").toString,
    "-I", mono.toString, "-I", (mono / "optional").toString ]
  -- The toolchain's own C flags locate the bundled clang's compiler headers (stddef.h, ...),
  -- exactly as when Lake compiles Lean-generated C.
  let common := (← getLeanInstall).ccFlags ++ #["-O2", "-fno-strict-aliasing"] ++
    (if System.Platform.isWindows then #[] else #["-fPIC"])
  -- Vendored code: compiled as upstream ships it, warnings silenced (we don't edit it).
  let vendorFlags := common ++ #["-w"]
  -- Our own C: strict.
  let shimFlags := common ++ #["-Wall", "-Wextra", "-Werror"] ++ bearsslFlags
  let headers ← headerTrace cDir
  let bearSrcs := (← cSourcesIn (bear / "src")).filter (!excludedBearsslSources.contains ·)
  let bearJobs ← bearSrcs.mapM fun rel =>
    compileC pkg "bearssl" (bear / "src") rel includes (vendorFlags ++ bearsslFlags) headers
  let monoJobs ← #["monocypher.c", "optional/monocypher-ed25519.c"].mapM fun rel =>
    compileC pkg "monocypher" mono rel includes vendorFlags headers
  let shimJobs ← (← cSourcesIn (cDir / "shim")).mapM fun rel =>
    compileC pkg "shim" (cDir / "shim") rel includes shimFlags headers
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanchat_c") (bearJobs ++ monoJobs ++ shimJobs)

/-- The trust-boundary audit used by `trust-report` and the tests (`Audit/**`). -/
lean_lib Audit where
  globs := #[.andSubmodules `Audit]

/-- Test suites and the test framework (`Test/**`). Not part of the audited library. -/
lean_lib Test where
  globs := #[.andSubmodules `Test]

@[default_target]
lean_exe «lean-chat» where
  root := `Main

@[default_target]
lean_exe «lean-chat-server» where
  root := `ServerMain

@[default_target]
lean_exe «trust-report» where
  root := `TrustReport

/-- The `lake test` driver. Some suites run the `lean-chat` and `lean-chat-server` executables as separate
    processes, so they are
    built first. -/
@[test_driver]
lean_exe tests where
  root := `Test.Main
  needs := #[`@/«lean-chat», `@/«lean-chat-server»]
