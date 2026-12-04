#!/usr/bin/env bash
# Regenerate the fixtures in Test/Fixtures/lean-chat/: a key made by lean-chat, and gpg's view of it.
#
# The key is reproducible: `lean-chat dev keygen-from` builds it from fixed secrets (below), so the
# tests can regenerate it byte for byte and compare. These secrets are public; the key is for tests only.
#
# gpg (with a throwaway GNUPGHOME) then imports the public and secret keys and must accept both; the
# script fails otherwise. Outputs:
#   bob.pub.asc, bob.sec.asc   the key, as written by lean-chat
#   bob.packets, bob-sec.packets   `gpg --list-packets` of each
#   bob.check-sigs             `gpg --check-sigs --with-colons` after import (every signature must be good)
#   bob.colons, bob.fingerprint    gpg's listings with subkey fingerprints
#   hello-sig-by-gpg.asc       gpg's detached signature of ../gpg/hello.txt with the imported secret key
#   hello-enc-to-bob.gpg       ../gpg/hello.txt encrypted by gpg to the subkey; the script checks that gpg
#                              decrypts it with the imported secret subkey (lean-chat decrypts it in S11)
# Signed messages (Stage 10):
#   hello-signed-by-us.asc     ../gpg/hello.txt signed by `lean-chat dev pgp-sign` (reproducible: Ed25519
#                              is deterministic and the time is fixed); carries the chat tag
#   hello-signed-by-us.verify  gpg's status lines for `--verify` of it; the script fails unless gpg
#                              reports a good signature and the notation, and returns the data unchanged
#   hello-signed-by-gpg.gpg    gpg --sign -z 0 of ../gpg/hello.txt with Bob's imported key (no chat tag)
#   hello-signed-by-gpg-text.gpg   the same with --textmode (format t, signature type 0x01; gpg stores
#                              the data with CRLF line endings)
#   stdin-signed-by-gpg.gpg    400 lines "line of stdin data for lean-chat" signed from a pipe, which gpg
#                              writes with partial body lengths (its listing stops after the literal packet)
#   hello-signed-compressed.gpg    gpg --sign with gpg's default compression (lean-chat refuses it)
# and a `.packets` file (`gpg --list-packets`) for each uncompressed signed message.
#
# Usage: bash scripts/gen-lean-chat-fixtures.sh
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
out="$root/Test/Fixtures/lean-chat"
hello="$root/Test/Fixtures/gpg/hello.txt"
mkdir -p "$out"

# Fixed test secrets. The seed starts with a zero byte, so its MPI is shorter than 32 bytes.
seed=000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
scalar=202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f
created=1767225600   # 2026-01-01 00:00:00 UTC
uid='Bob Example <bob@example.org>'

cd "$root"
lake build lean-chat >/dev/null
rm -f "$out/bob.pub.asc" "$out/bob.sec.asc"
lake exe lean-chat dev keygen-from "$seed" "$scalar" "$created" "$uid" "$out/bob" >/dev/null

GNUPGHOME="$(mktemp -d)"
export GNUPGHOME
trap 'gpgconf --kill gpg-agent >/dev/null 2>&1 || true; rm -rf "$GNUPGHOME"' EXIT
gpg_() { gpg --batch --yes --quiet --pinentry-mode loopback --passphrase '' "$@"; }

cd "$out"
gpg --batch --list-packets bob.pub.asc > bob.packets 2>/dev/null
gpg --batch --list-packets bob.sec.asc > bob-sec.packets 2>/dev/null

# Listings of the public key from an empty keyring (no trust information).
gpg --batch --with-colons --with-subkey-fingerprints --show-keys bob.pub.asc > bob.colons 2>/dev/null
gpg --batch --with-subkey-fingerprints --fingerprint --show-keys bob.pub.asc > bob.fingerprint 2>/dev/null

gpg_ --import bob.pub.asc
gpg_ --import bob.sec.asc
gpg --batch --with-colons --check-sigs bob@example.org > bob.check-sigs 2>/dev/null
if grep -q '^sig:[^!]' bob.check-sigs; then
  echo "gpg reports a signature that is not good:" >&2
  cat bob.check-sigs >&2
  exit 1
fi
gpg --batch --list-secret-keys bob@example.org >/dev/null

gpg_ --armor --local-user bob@example.org --output hello-sig-by-gpg.asc --detach-sign "$hello"
gpg_ -z 0 --trust-model always --recipient bob@example.org --output hello-enc-to-bob.gpg \
  --encrypt "$hello"
if ! gpg_ --decrypt hello-enc-to-bob.gpg | cmp -s - "$hello"; then
  echo "gpg could not decrypt with the imported lean-chat secret subkey" >&2
  exit 1
fi

# Signed messages: ours, checked by gpg, and gpg's, for lean-chat to check.
rm -f hello-signed-by-us.asc
(cd "$root" && lake exe lean-chat dev pgp-sign "$out/bob.sec.asc" "$hello" --time "$created" \
  -o "$out/hello-signed-by-us.asc")
gpg --batch --status-fd 1 --verify hello-signed-by-us.asc > hello-signed-by-us.verify 2>/dev/null || true
for want in '^\[GNUPG:\] GOODSIG ' '^\[GNUPG:\] NOTATION_NAME protocol@lean-chat$' '^\[GNUPG:\] NOTATION_DATA v1$'; do
  if ! grep -q "$want" hello-signed-by-us.verify; then
    echo "gpg --verify of our signed message lacks $want:" >&2
    cat hello-signed-by-us.verify >&2
    exit 1
  fi
done
if ! gpg_ --decrypt hello-signed-by-us.asc | cmp -s - "$hello"; then
  echo "gpg does not return the data of our signed message unchanged" >&2
  exit 1
fi

gpg_ -z 0 --local-user bob@example.org --output hello-signed-by-gpg.gpg --sign "$hello"
gpg_ -z 0 --textmode --local-user bob@example.org --output hello-signed-by-gpg-text.gpg --sign "$hello"
for _ in $(seq 1 400); do printf 'line of stdin data for lean-chat\n'; done |
  gpg_ -z 0 --local-user bob@example.org --sign > stdin-signed-by-gpg.gpg
gpg_ --local-user bob@example.org --output hello-signed-compressed.gpg --sign "$hello"
for f in hello-signed-by-us.asc hello-signed-by-gpg.gpg hello-signed-by-gpg-text.gpg stdin-signed-by-gpg.gpg; do
  gpg --batch --list-packets "$f" > "${f%.*}.packets" 2>/dev/null
done

echo "fixtures written to $out"
