# Building lean-chat

## Prerequisites

- Git.
- [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain pinned in
  `lean-toolchain` (currently `leanprover/lean4:v4.36.0`) is installed automatically on first use.
- **No system C compiler is needed.** From Stage 3 on, Lake compiles the vendored C libraries with the
  clang that ships inside the Lean toolchain.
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

Non-default targets: `Audit` (library used by `trust-report` and the tests), `Test` (test suites) and
`tests` (the `lake test` driver).

Executables are placed in `.lake/build/bin/`. Run them through Lake:

```bash
lake exe lean-chat --version
lake exe lean-chat --help
lake exe lean-chat-server --version
```

## Clean

```bash
lake clean        # removes .lake/build
```

## Toolchain upgrades

Change `lean-toolchain`, then `lake build && lake test && lake exe trust-report`. `Std.Http` (used from
Stage 16) is a young API, so expect adaptation work in `LeanChat/Server` and `LeanChat/Net` on upgrades.
