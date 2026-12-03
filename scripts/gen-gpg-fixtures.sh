#!/usr/bin/env bash
# Regenerate the GnuPG-produced test fixtures in Test/Fixtures/gpg/.
#
# Uses a throwaway GNUPGHOME, so it never touches your own keyring. The key is a test-only identity
# (alice@example.org) with no passphrase; its SECRET key is not exported.
#
# Outputs, each in armored (.asc) and binary (.gpg) form, where the binary form is produced by gpg itself:
#   alice-pub        transferable public key: Ed25519 primary (sign, certify) + Cv25519 subkey (encrypt)
#   hello-signed     inline-signed message of hello.txt (no compression)
#   hello-sig        detached signature of hello.txt
#   hello-sig-text   detached text-mode signature (type 0x01: line endings hashed as CRLF)
#   hello-sig-tag    detached signature carrying the lean-chat notation protocol@lean-chat=v1
#   hello-sig-crit   detached signature carrying a critical notation lean-chat does not know
# and, binary only (encrypted from a pipe):
#   hello-enc        hello.txt encrypted to alice (no compression)
#   hello-signenc    hello.txt signed by alice and encrypted to her (no compression)
#   big-enc          about 20 KB encrypted to alice: large enough that gpg streams it with partial
#                    body lengths
# plus hello.txt, alice-fpr.txt (primary fingerprint, uppercase hex), for every .gpg file a
# <name>.packets file holding `gpg --list-packets` output, which the tests compare with our parser, and
# gpg's listings of Alice's key: alice-pub.colons (`--with-colons`) and alice-pub.fingerprint
# (`--fingerprint`), both with subkey fingerprints.
#
# Usage: bash scripts/gen-gpg-fixtures.sh
set -euo pipefail

out="$(cd "$(dirname "$0")/.." && pwd)/Test/Fixtures/gpg"
mkdir -p "$out"
GNUPGHOME="$(mktemp -d)"
export GNUPGHOME
trap 'gpgconf --kill gpg-agent >/dev/null 2>&1 || true; rm -rf "$GNUPGHOME"' EXIT

gpg_() { gpg --batch --yes --quiet --pinentry-mode loopback --passphrase '' "$@"; }

gpg_ --quick-gen-key 'Alice Example <alice@example.org>' ed25519 sign,cert never
fpr="$(gpg --with-colons --list-keys alice@example.org | awk -F: '/^fpr:/ { print $10; exit }')"
gpg_ --quick-add-key "$fpr" cv25519 encr never

cd "$out"
printf 'hello, lean-chat\n' > hello.txt
printf '%s\n' "$fpr" > alice-fpr.txt

gpg_ --armor --export "$fpr" > alice-pub.asc
gpg_ --export "$fpr" > alice-pub.gpg

gpg_ --armor -z 0 --local-user "$fpr" --output hello-signed.asc --sign hello.txt
gpg_ --armor --local-user "$fpr" --output hello-sig.asc --detach-sign hello.txt
gpg_ --armor --textmode --local-user "$fpr" --output hello-sig-text.asc --detach-sign hello.txt
gpg_ --armor --sig-notation protocol@lean-chat=v1 --local-user "$fpr" --output hello-sig-tag.asc \
  --detach-sign hello.txt
gpg_ --armor --sig-notation '!critical@example.org=yes' --local-user "$fpr" --output hello-sig-crit.asc \
  --detach-sign hello.txt

# Binary forms of the armored messages, as gpg itself decodes them.
for f in hello-signed hello-sig hello-sig-text hello-sig-tag hello-sig-crit; do
  gpg_ --output "$f.gpg" --dearmor "$f.asc"
done

enc() { gpg_ -z 0 --trust-model always --recipient "$fpr" "$@"; }
enc --encrypt < hello.txt > hello-enc.gpg
enc --local-user "$fpr" --sign --encrypt < hello.txt > hello-signenc.gpg
for _ in $(seq 1 700); do printf 'lean-chat streaming test line\n'; done | enc --encrypt > big-enc.gpg

# gpg's own view of each packet stream. Decryption is not attempted (--list-only), so the encrypted
# fixtures list only their outer packets. The tests compare the "# off=..." header line of every
# packet, and the detail lines of key, subkey and user ID packets.
for f in *.gpg; do
  gpg --batch --list-only --list-packets "$f" > "${f%.gpg}.packets" 2>/dev/null || true
done

# gpg's listings of the exported key, read from the file by a gpg with an empty keyring, so no trust
# or validity information from this run's keyring appears in them.
show_home="$(mktemp -d)"
show() { GNUPGHOME="$show_home" gpg --batch --with-subkey-fingerprints --show-keys "$@" 2>/dev/null; }
show --with-colons alice-pub.gpg > alice-pub.colons
show --fingerprint alice-pub.gpg > alice-pub.fingerprint
GNUPGHOME="$show_home" gpgconf --kill gpg-agent >/dev/null 2>&1 || true
rm -rf "$show_home"

echo "fixtures written to $out (primary fingerprint $fpr)"
