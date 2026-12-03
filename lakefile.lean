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

The vendored C libraries (Monocypher, BearSSL) are added in Stage 3 as an `extern_lib`
target compiled with the clang that ships with the Lean toolchain.
-/

package «lean-chat» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib LeanChat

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

@[test_driver]
lean_exe tests where
  root := `Test.Main
