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
#   hello-signed-by-us.asc     ../gpg/hello.txt signed by `lean-chat dev pgp-sign --chat-tag` (reproducible:
#                              Ed25519 is deterministic and the time is fixed); carries the chat tag
#   hello-signed-by-us.verify  gpg's status lines for `--verify` of it; the script fails unless gpg
#                              reports a good signature and the notation, and returns the data unchanged
#   hello-signed-by-gpg.gpg    gpg --sign -z 0 of ../gpg/hello.txt with Bob's imported key (no chat tag)
#   hello-signed-by-gpg-text.gpg   the same with --textmode (format t, signature type 0x01; gpg stores
#                              the data with CRLF line endings)
#   stdin-signed-by-gpg.gpg    400 lines "line of stdin data for lean-chat" signed from a pipe, which gpg
#                              writes with partial body lengths (its listing stops after the literal packet)
#   hello-signed-compressed.gpg    gpg --sign with gpg's default compression (lean-chat refuses it)
# and a `.packets` file (`gpg --list-packets`) for each uncompressed signed message.
# Encrypted messages (Stage 11):
#   hello-enc-by-us.asc        ../gpg/hello.txt encrypted to Bob by `lean-chat dev pgp-encrypt`, reproducible
#                              (fixed time and --insecure-fixed-random)
#   hello-enc-by-us.decrypt    gpg's status lines for decrypting it; the script fails unless gpg decrypts it
#                              with a good MDC to exactly ../gpg/hello.txt
#   big-enc-to-bob.gpg         700 lines "lean-chat streaming test line" encrypted from a pipe (partial lengths)
#   hello-enc-to-bob-hidden.gpg    encrypted with --throw-keyids (the PKESK hides its recipient)
#   hello-enc-to-bob-and-carol.gpg two recipients; Carol is a gpg-made key whose secret stays in the
#                              throwaway keyring
#   hello-enc-to-carol.gpg     encrypted to Carol only (not to Bob)
#   hello-enc-default-to-bob.gpg   with gpg's default settings: gpg honours the key's "no compression"
#                              preference, so this decrypts
#   hello-enc-compressed-to-bob.gpg    compression forced with --compress-algo zlib (lean-chat refuses it)
#   hello-signenc-to-bob.gpg   signed by Bob and encrypted to Bob, no compression
# and a `.packets` file (`gpg --list-only --list-packets`: outer packets only) for each.
# Sealed messages (Stage 12), between Bob and Dana, a second reproducible lean-chat key:
#   dana.pub.asc, dana.sec.asc     Dana's key, from fixed secrets like Bob's
#   hello-sealed-by-us.asc     ../gpg/hello.txt sealed by `lean-chat dev seal --chat-tag`: signed by Dana
#                              (with the chat tag) and encrypted to Bob; reproducible
#   hello-sealed-by-us.decrypt gpg's status lines for decrypting it; the script fails unless gpg decrypts it
#                              (good MDC) to exactly ../gpg/hello.txt and reports a good signature by Dana
#                              with the lean-chat notation
#   hello-sealed-by-gpg.gpg    gpg --sign --encrypt -z 0: signed by Bob, encrypted to Dana
# and `.packets` listings of both.
# Cross-context replay (Stage 13):
#   envelope-dana-to-bob.bin   a valid chat envelope from Dana to Bob (`lean-chat dev envelope`, fixed id
#                              and time), with ../gpg/hello.txt as its body
#   replay-untagged.gpg        that envelope signed by Dana and encrypted to Bob by gpg, so without the
#                              chat tag: valid in every respect except that it was not signed for chat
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
(cd "$root" && lake exe lean-chat dev pgp-sign --chat-tag "$out/bob.sec.asc" "$hello" --time "$created" \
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

# Encrypted messages: ours, decrypted by gpg, and gpg's, for lean-chat to decrypt.
# Ephemeral scalar (32 bytes), session key (32), prefix block (16): public test values.
eph=404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f
skey=606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f
pre=808182838485868788898a8b8c8d8e8f
fixed_random="$eph$skey$pre"
rm -f hello-enc-by-us.asc
(cd "$root" && lake exe lean-chat dev pgp-encrypt "$out/bob.pub.asc" "$hello" --time "$created" \
  --insecure-fixed-random "$fixed_random" -o "$out/hello-enc-by-us.asc")
gpg_ --status-fd 1 --output decrypted.tmp --decrypt hello-enc-by-us.asc > hello-enc-by-us.decrypt || true
for want in '^\[GNUPG:\] DECRYPTION_OKAY$' '^\[GNUPG:\] GOODMDC$' '^\[GNUPG:\] END_DECRYPTION$'; do
  if ! grep -q "$want" hello-enc-by-us.decrypt; then
    echo "gpg's decryption of our message lacks $want:" >&2
    cat hello-enc-by-us.decrypt >&2
    exit 1
  fi
done
if ! cmp -s decrypted.tmp "$hello"; then
  echo "gpg decrypted our message to something other than $hello" >&2
  exit 1
fi
rm -f decrypted.tmp

gpg_ --quick-gen-key 'Carol Example <carol@example.org>' ed25519 sign,cert never
carol="$(gpg --with-colons --list-keys carol@example.org | awk -F: '/^fpr:/ { print $10; exit }')"
gpg_ --quick-add-key "$carol" cv25519 encr never
enc() { gpg_ -z 0 --trust-model always "$@"; }
for _ in $(seq 1 700); do printf 'lean-chat streaming test line\n'; done |
  enc --recipient bob@example.org --encrypt > big-enc-to-bob.gpg
enc --throw-keyids --recipient bob@example.org --output hello-enc-to-bob-hidden.gpg --encrypt "$hello"
enc --recipient bob@example.org --recipient carol@example.org --output hello-enc-to-bob-and-carol.gpg \
  --encrypt "$hello"
enc --recipient carol@example.org --output hello-enc-to-carol.gpg --encrypt "$hello"
# gpg's defaults: it honours Bob's preference for no compression. Forcing zlib overrides it.
gpg_ --trust-model always --recipient bob@example.org --output hello-enc-default-to-bob.gpg \
  --encrypt "$hello"
gpg_ --trust-model always --compress-algo zlib --recipient bob@example.org \
  --output hello-enc-compressed-to-bob.gpg --encrypt "$hello"
enc --local-user bob@example.org --recipient bob@example.org --output hello-signenc-to-bob.gpg \
  --sign --encrypt "$hello"
for f in hello-enc-by-us.asc big-enc-to-bob.gpg hello-enc-to-bob-hidden.gpg hello-enc-to-bob-and-carol.gpg \
    hello-enc-to-carol.gpg hello-enc-default-to-bob.gpg hello-enc-compressed-to-bob.gpg \
    hello-signenc-to-bob.gpg; do
  gpg --batch --list-only --list-packets "$f" > "${f%.*}.packets" 2>/dev/null
done

# Sealed messages between Bob and Dana.
dana_seed=505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f
dana_scalar=707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f
rm -f dana.pub.asc dana.sec.asc
(cd "$root" && lake exe lean-chat dev keygen-from "$dana_seed" "$dana_scalar" "$created" \
  'Dana Example <dana@example.org>' "$out/dana" >/dev/null)
gpg_ --import dana.pub.asc
gpg_ --import dana.sec.asc
dana_keyid="$(gpg --with-colons --list-keys dana@example.org | awk -F: '/^pub:/ { print $5; exit }')"
(cd "$root" && lake exe lean-chat dev seal --chat-tag "$out/dana.sec.asc" "$out/bob.pub.asc" "$hello" \
  --time "$created" --insecure-fixed-random "$fixed_random" -o "$out/hello-sealed-by-us.asc")
gpg_ --status-fd 1 --output decrypted.tmp --decrypt hello-sealed-by-us.asc > hello-sealed-by-us.decrypt || true
for want in '^\[GNUPG:\] DECRYPTION_OKAY$' '^\[GNUPG:\] GOODMDC$' "^\\[GNUPG:\\] GOODSIG $dana_keyid " \
    '^\[GNUPG:\] NOTATION_NAME protocol@lean-chat$' '^\[GNUPG:\] NOTATION_DATA v1$'; do
  if ! grep -q "$want" hello-sealed-by-us.decrypt; then
    echo "gpg's decryption of our sealed message lacks $want:" >&2
    cat hello-sealed-by-us.decrypt >&2
    exit 1
  fi
done
if ! cmp -s decrypted.tmp "$hello"; then
  echo "gpg opened our sealed message to something other than $hello" >&2
  exit 1
fi
rm -f decrypted.tmp
enc --local-user bob@example.org --recipient dana@example.org --output hello-sealed-by-gpg.gpg \
  --sign --encrypt "$hello"
for f in hello-sealed-by-us.asc hello-sealed-by-gpg.gpg; do
  gpg --batch --list-only --list-packets "$f" > "${f%.*}.packets" 2>/dev/null
done

# Cross-context replay: a chat envelope signed with gpg, which adds no chat tag.
(cd "$root" && lake exe lean-chat dev envelope "$out/dana.pub.asc" "$out/bob.pub.asc" "$hello" \
  --id 000102030405060708090a0b0c0d0e0f --time "$created" -o "$out/envelope-dana-to-bob.bin")
enc --local-user dana@example.org --recipient bob@example.org --output replay-untagged.gpg \
  --sign --encrypt envelope-dana-to-bob.bin

echo "fixtures written to $out"
