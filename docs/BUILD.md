# Building lean-chat

## Prerequisites

- Git.
- [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain pinned in
  `lean-toolchain` (currently `leanprover/lean4:v4.36.0`) is installed automatically on first use.
- **No system C compiler is needed.** Lake compiles the vendored C libraries with the clang that ships
  inside the Lean toolchain (see "C code" below).
- Optional tools, none needed by `lake build` or `lake test`:

  | tool | used by |
  |---|---|
  | GnuPG ≥ 2.2 (Git for Windows ships one) | `scripts/interop-gpg.sh`; importing a gpg key; regenerating the gpg fixtures |
  | `openssl` CLI | `scripts/gen-dev-cert.sh` (a certificate for HTTPS), `scripts/gen-tls-fixtures.sh` |
  | `curl` | the `tls-process` suite's curl checks (skipped without it); talking to the server by hand |
  | `jq` | the "server by hand" examples in [TESTING.md](TESTING.md) |
  | bash | the scripts in `scripts/` (Git Bash on Windows) |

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

## Install

The two programs are self-contained executables (the C code is linked in statically). To use them
without Lake, copy them anywhere on your `PATH`:

```bash
lake build lean-chat lean-chat-server
cp .lake/build/bin/lean-chat .lake/build/bin/lean-chat-server ~/.local/bin/     # Linux, macOS
```

On Windows the files are `lean-chat.exe` and `lean-chat-server.exe`. The user guide
([USER-GUIDE.md](USER-GUIDE.md)) explains how to use them.

## Test

```bash
lake test                  # every suite: about 90 seconds, prints one line per suite
lake exe trust-report      # the trust-boundary and axiom audit
bash scripts/interop-gpg.sh   # against your gpg (throwaway keyring)
```

Some suites start servers on free ports of 127.0.0.1 and run the executables as separate processes, so
`lake test` builds `lean-chat` and `lean-chat-server` first. See [TESTING.md](TESTING.md).

CI (`.github/workflows/lean_action_ci.yml`) runs `lake build --wfail`, `lake test`, `trust-report` and
the gpg interop script on Ubuntu and Windows, for every push and pull request.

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

## Troubleshooting

| symptom | cause |
|---|---|
| `could not find native implementation of external declaration` in the editor | C functions only exist in compiled executables; see the note under "C code" |
| the editor reports "Imports are out of date" | a dependency changed; run `lake build`, then restart the file in the editor |
| openssl fails in Git Bash on a subject like `C:/Program Files/Git/CN=…` | Git Bash rewrites `/CN=…` as a path; `scripts/gen-dev-cert.sh` and `gen-tls-fixtures.sh` set `MSYS2_ARG_CONV_EXCL="/CN="` against this. Do the same when running openssl by hand |
