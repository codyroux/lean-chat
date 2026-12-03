# Building lean-chat

## Prerequisites

- Git.
- [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain pinned in
  `lean-toolchain` (currently `leanprover/lean4:v4.36.0`) is installed automatically on first use.
- **No system C compiler is needed.** Lake compiles the vendored C libraries with the clang that ships
  inside the Lean toolchain (see "C code" below).
- Optional, for later stages: GnuPG ≥ 2.2 (interop tests; Git for Windows ships one), the `openssl` CLI
  (development TLS certificates), and `curl`.

Windows: run the commands below in PowerShell or Git Bash. Linux and macOS: any POSIX shell.

## Build

```bash
lake build
```

This builds the default targets:

| Target | Kind | Source | Purpose |
|---|---|---|---|
| `LeanChat` | library | `LeanChat/`, `LeanChat.lean` | Everything: protocol, OpenPGP, client/server logic, model, proofs |
| `lean-chat` | executable | `Main.lean` | Client CLI |
| `lean-chat-server` | executable | `ServerMain.lean` | Relay server |
| `trust-report` | executable | `TrustReport.lean` | Trust-boundary and axiom audit |

The executables also link `leanchat_c`, the static library of all C code, which Lake builds
automatically.

Non-default targets: `Audit` (library used by `trust-report` and the tests), `Test` (test suites) and
`tests` (the `lake test` driver).

Executables are placed in `.lake/build/bin/`. Run them through Lake:

```bash
lake exe lean-chat --version
lake exe lean-chat --help
lake exe lean-chat-server --version
```

## C code

`lake build` compiles the C code in `c/` (vendored Monocypher and BearSSL, plus our shims in `c/shim/`)
into `.lake/build/lib/leanchat_c.a`. The first build compiles about 270 files; later builds only recompile
what changed, including after edits to any header under `c/`. To build just the C library:

```bash
lake build leanchat_c
```

Details (versions, archive hashes, flags, the freestanding libc shim, excluded files) are in
[c/VENDORED.md](../c/VENDORED.md). To check the vendored files against their upstream archives:

```bash
(cd c/vendor && sha256sum -c --quiet MANIFEST.sha256)
```

**Note for interactive use:** functions implemented in C (everything in `LeanChat.Trust.FFI`) only work
in compiled executables. `#eval` on them in the editor fails with "could not find native implementation
of external declaration". Exercise them through `lake test` or `lake exe lean-chat dev ...` instead.

## Clean

```bash
lake clean        # removes .lake/build
```

## Toolchain upgrades

Change `lean-toolchain`, then `lake build && lake test && lake exe trust-report`. `Std.Http` (used from
Stage 16) is a young API, so expect adaptation work in `LeanChat/Server` and `LeanChat/Net` on upgrades.
