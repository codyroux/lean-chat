# Testing lean-chat

## Quick reference

```bash
lake test                    # run every test suite
lake test -- cli trust       # run only suites whose name contains "cli" or "trust"
lake exe trust-report        # audit the trust boundary and the axioms used by all declarations
```

`lake test` and `lake exe trust-report` exit non-zero on failure. CI (`.github/workflows/lean_action_ci.yml`)
runs `lake build --wfail`, `lake test` and `lake exe trust-report` on Ubuntu and Windows.

## Test framework

`Test/Framework.lean` provides a tiny framework:

- `Suite` — a named group of checks with a body in `TestM` (IO plus recorded outcomes).
- `check name cond`, `checkEq name actual expected`, `checkThrows name action`.
- An exception escaping a suite body is recorded as a failure of that suite. It does not abort the run.

To add a suite: create `Test/<Area>/<Name>.lean` defining `suite : Suite`, import it in `Test/Main.lean`,
and append it to `allSuites`.

## Current suites

| Suite | File | Covers |
|---|---|---|
| `cli` | `Test/Unit/Cli.lean` | Argument parsing, exit codes, help text, version line |
| `trust-boundary` | `Test/Unit/TrustBoundary.lean` | The audit reports exactly the deliberate violations in `Test/Fixtures/TrustViolations*`, and none in `LeanChat` |
| `hex`, `base64` | `Test/Unit/Encoding.lean` | RFC 4648 §10 vectors; rejection of malformed and non-canonical input; roundtrips on pseudo-random data |
| `big-endian`, `crc24`, `ctEq` | `Test/Unit/Encoding.lean` | Fixed-width integers; CRC-24 check value `0x21CF02`; constant-time comparison |
| `armor-gpg` | `Test/Unit/Armor.lean` | Our decoding equals gpg's binary, and our encoding equals gpg's armor byte for byte, for a key, a signed message and a detached signature |
| `armor-robustness` | `Test/Unit/Armor.lean` | CRLF, trailing spaces, surrounding text, missing checksum, headers; roundtrip for every armor type |
| `armor-rejection` | `Test/Unit/Armor.lean` | A changed body character, wrong or malformed checksums, mismatched or missing END lines, unknown types, a missing blank line, non-base64 characters |
| `sha256` | `Test/Vectors/Hash.lean` | FIPS 180-4 example values (including multi-block and one-million-`a`), output length, inputs left unmodified |

Proofs checked by `lake build` (not runtime tests): `Hex.decode_encode`, `Base64.decode_encode`,
`BigEndian.decode_encode`, `BigEndian.decodeList_encodeList` and `BigEndian.encodeList_decodeList`.

## Fixtures

`Test/Fixtures/gpg/` holds GnuPG output, made by `bash scripts/gen-gpg-fixtures.sh`. The script uses a
throwaway `GNUPGHOME` and a test-only identity, `alice@example.org`, with no passphrase. Only her
*public* key is exported. Regenerating the fixtures creates a new key, so expected fingerprints in later
tests come from `alice-fpr.txt`, never from literals.

`.gitattributes` marks `Test/Fixtures/**` as `-text`, so Git never changes line endings in them.

When running gpg by hand against fixtures, set a temporary `GNUPGHOME` (as the script does), so gpg
doesn't create or modify your own `~/.gnupg`.

## The trust-boundary audit

`trust-report` (logic in `Audit/TrustBoundary.lean`) loads the compiled `LeanChat` library and enforces
the rules of `docs/PLAN.md` §6.4:

1. `@[extern]`, `@[implemented_by]` and `opaque` declarations may only appear in `LeanChat.Trust.*`
   modules. Constructs Lean generates itself (`partial def`, `ctorIdx`) are not counted.
2. No `axiom` declarations anywhere.
3. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. This excludes
   `sorry` and `native_decide`.

The audit is itself tested against `Test/Fixtures/TrustViolations.lean`, which contains one example of
each violation and of each accepted look-alike.

Known limitation: the executables' root modules (`Main.lean`, `ServerMain.lean`) are outside the audited
library. Keep them as thin wrappers with no declarations of their own beyond the CLI spec and `main`.

## Planned layers (see `docs/PLAN.md` §8)

Known-answer vectors (Stage 3+), unit/property tests, mutation tests (Stage 13), protocol attack suite
(Stage 14), end-to-end tests with a real server (Stage 19), and GnuPG interop (`scripts/interop-gpg.sh`,
Stage 13).
