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
| `sha1/sha512` | `Test/Vectors/Primitives.lean` | FIPS 180-4 example values, cross-checked with `sha1sum`/`sha512sum` |
| `aes` | `Test/Vectors/Primitives.lean` | FIPS 197 C.1–C.3 (AES-128/192/256), encryption and decryption; invalid key lengths rejected |
| `x25519` | `Test/Vectors/Primitives.lean` | RFC 7748 §5.2 (incl. 1 and 1,000 iterations) and §6.1; all-zero shared secret rejected |
| `ed25519` | `Test/Vectors/Primitives.lean` | RFC 8032 §7.1, all five vectors (public key, signature, verification); altered message/signature/key rejected |
| `contracts` | `Test/Unit/Contracts.lean` | Every contract in `LeanChat.Trust.Contracts`, on random inputs (check names = contract names) |
| `c-guards` | `Test/Unit/Contracts.lean` | Wrong input lengths give empty results or `false` from C, never a crash |
| `borrowing` | `Test/Unit/Contracts.lean` | C functions never modify their inputs. The test was checked against a shim that wipes the seed (it fails) |
| `random` | `Test/Unit/Contracts.lean` | OS randomness: sizes, multiple OS calls, distinct draws, bit balance, size limit |
| `cfb` | `Test/Vectors/Modes.lean` | SP 800-38A F.3.13/F.3.17 and a 37-byte partial-block vector (checked with OpenSSL); roundtrips at lengths 0..100; CFB's bit-flip behaviour |
| `cfb-openpgp` | `Test/Vectors/Modes.lean` | SEIPDv1 framing: prefix structure, roundtrip, too-short input rejected |
| `aes-keywrap` | `Test/Vectors/Modes.lean` | RFC 3394 §4.1–4.6 wrap and unwrap; every single-byte change, truncation, extension and wrong key is rejected |
| `pkcs5` | `Test/Vectors/Modes.lean` | Padding lengths and values; unpad ∘ pad = id; malformed padding rejected |
| `packets-vs-gpg` | `Test/Unit/Packet.lean` | For every gpg fixture, our packet headers equal `gpg --list-packets` line for line, including a message gpg streamed in partial chunks |
| `packet-headers` | `Test/Unit/Packet.lean` | Legacy 1/2/4-octet and indeterminate lengths; partial chunks; rejection of short first chunks, partial lengths on non-data packets, bit 7 clear, tag 0, truncation; error positions |
| `packet-serialize` | `Test/Unit/Packet.lean` | Header sizes at the length boundaries (191/192, 8383/8384); roundtrips |
| `mpi-oid` | `Test/Unit/Packet.lean` | MPI encoding, leading-zero and bit-count rejection; OID names and dotted form; the real key material in Alice's gpg key |

Proofs checked by `lake build` (not runtime tests): `Hex.decode_encode`, `Base64.decode_encode`,
`BigEndian.decode_encode`, `BigEndian.decodeList_encodeList` and `BigEndian.encodeList_decodeList`.
The following hold under the contracts, taken as a hypothesis: `Aes.decryptBlock_encryptBlock`,
`Aes.encryptBlock_decryptBlock`, `X25519.agree` and `Ed25519.verify_sign`.

Stage 5 adds:
- **Unconditional:** `Bytes.ctEqList_iff` and `Bytes.ctEq_iff` (the constant-time comparison is
  equality); `Cfb.decryptList_encryptList`, `Cfb.decrypt_encrypt` and
  `Cfb.openpgpDecrypt_openpgpEncrypt` (CFB decryption inverts encryption for *any* block function, so
  no contract is needed); `KeyWrap.pkcs5Unpad_pkcs5Pad`.
- **Under the contracts:** `Cfb.encryptList_isSome` (encryption never fails), and
  `KeyWrap.unwrapList_wrapList` and `KeyWrap.unwrap_wrap` (unwrapping inverts wrapping).

Stage 6 adds codec proofs, all unconditional: `OpenPGP.newLength_encodeNewLength`,
`OpenPGP.packet_serialize`, `OpenPGP.parsePackets_serializeAll` (parsing a serialized packet sequence
gives it back), `OpenPGP.mpi_encodeMpi` and `OpenPGP.oid_encodeOid`.

The test vectors for RFC 7748, RFC 8032 and RFC 3394 are in `Test/Vectors/RfcData.lean` and
`Test/Vectors/KeyWrapData.lean`. They were extracted mechanically from the RFC texts rather than typed in.

## Comparing packet parsing with gpg by hand

```bash
F=Test/Fixtures/gpg/big-enc.gpg
diff <(lake exe lean-chat dev pgp-dump --gpg-headers $F) <(gpg --list-packets --list-only $F | grep '^# off=')
lake exe lean-chat dev pgp-dump $F          # readable listing (also accepts armored input)
```

## Cross-checking against OpenSSL by hand

The `dev` commands expose the primitives, so an independent implementation can check them. With the
`openssl` CLI (3.x):

```bash
eval $(lake exe lean-chat dev ed25519-keygen | awk '{print toupper($1)"="$2}')   # SEED=..., PUBLIC=...
printf '302e020100300506032b657004220420%s' $SEED | xxd -r -p > ed.der             # PKCS#8 wrapping
openssl pkey -inform DER -in ed.der -pubout -outform DER | tail -c 32 | xxd -p -c 64  # = $PUBLIC
lake exe lean-chat dev ed25519-sign $SEED msg.txt | xxd -r -p > sig.bin
printf '302a300506032b6570032100%s' $PUBLIC | xxd -r -p > pub.der
openssl pkeyutl -verify -pubin -inkey pub.der -keyform DER -rawin -in msg.txt -sigfile sig.bin
```

## Fixtures

`Test/Fixtures/gpg/` holds GnuPG output, made by `bash scripts/gen-gpg-fixtures.sh`. The script uses a
throwaway `GNUPGHOME` and a test-only identity, `alice@example.org`, with no passphrase. Only her
*public* key is exported. The fixtures are:
- her public key;
- a signed message and a detached signature;
- messages encrypted to her (`hello-enc`), signed and encrypted (`hello-signenc`), and a 21 KB
  message gpg streams with partial lengths (`big-enc`);
- for each binary file, `gpg --list-packets` output (`*.packets`). Regenerating the fixtures creates a new key, so expected fingerprints in later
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
