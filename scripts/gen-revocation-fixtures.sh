#!/usr/bin/env bash
# Regenerate the revocation fixtures in Test/Fixtures/revocation/ (Stage 41), with a throwaway
# GNUPGHOME, so it never touches your own keyring:
#   dana-revoked.pub.asc   Dana's lean-chat key (../lean-chat/dana.sec.asc) revoked by gpg
#                   (`--edit-key revkey`: reason "key has been compromised", 2, with a description) and
#                   exported: the revocation follows the primary key
#   dana.rev.gpg    that revocation signature alone (one packet, binary)
#   greg.pub.asc    a key made by gpg (ed25519 primary, cv25519 subkey, no passphrase)
#   greg.rev        the revocation certificate gpg wrote when it made Greg's key
#                   (openpgp-revocs.d/<FPR>.rev: explanatory text, and a BEGIN line with a ':' in front
#                   so that it is not imported by accident), reason "no reason specified" (0)
#   *.packets       `gpg --list-packets` of each
# (gpg's --gen-revoke needs a terminal on Windows, so Dana's key is revoked in the keyring instead.)
#
# Usage: bash scripts/gen-revocation-fixtures.sh
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
out="$root/Test/Fixtures/revocation"
mkdir -p "$out"

work="$(mktemp -d)"
GNUPGHOME="$work/gnupg"
mkdir "$GNUPGHOME"
chmod 700 "$GNUPGHOME" 2>/dev/null || true
export GNUPGHOME
trap 'gpgconf --kill gpg-agent >/dev/null 2>&1 || true; rm -rf "$work"' EXIT
gpg_() { gpg --batch --yes --quiet --pinentry-mode loopback --passphrase '' "$@"; }

# Dana: gpg revokes a key lean-chat made.
gpg_ --import "$root/Test/Fixtures/lean-chat/dana.sec.asc"
dana_fpr="$(gpg --with-colons --list-keys dana@example.org | awk -F: '/^fpr:/ { print $10; exit }')"
# revkey asks: really revoke? (y), reason (1: compromised), description lines (ended by an empty line),
# okay? (y).
printf 'y\n1\nTest revocation of Dana\n\ny\n' |
  gpg --batch --yes --pinentry-mode loopback --passphrase '' --command-fd 0 \
    --edit-key "$dana_fpr" revkey save >/dev/null 2>&1
gpg_ --armor --export "$dana_fpr" > "$out/dana-revoked.pub.asc"
gpg --list-packets "$out/dana-revoked.pub.asc" > "$out/dana-revoked.pub.packets"
grep -q 'sigclass 0x20' "$out/dana-revoked.pub.packets"
# The revocation is the packet after the primary key: cut it out of the binary export.
gpg_ --export "$dana_fpr" > "$work/dana.gpg"
gpg --list-packets "$work/dana.gpg" | awk '/^# off=/ { n++; split($2, a, "="); off[n] = a[2] }
  END { print off[2], off[3] - off[2] }' > "$work/span"
read -r start len < "$work/span"
dd if="$work/dana.gpg" of="$out/dana.rev.gpg" bs=1 skip="$start" count="$len" status=none
gpg --list-packets "$out/dana.rev.gpg" > "$out/dana.rev.packets"
grep -q 'sigclass 0x20' "$out/dana.rev.packets"

# Greg: a gpg key, and the certificate gpg writes when it makes one.
gpg_ --quick-generate-key 'Greg Example <greg@example.org>' ed25519 sign never
greg_fpr="$(gpg --with-colons --list-keys greg@example.org | awk -F: '/^fpr:/ { print $10; exit }')"
gpg_ --quick-add-key "$greg_fpr" cv25519 encr never
gpg_ --armor --export "$greg_fpr" > "$out/greg.pub.asc"
cp "$GNUPGHOME/openpgp-revocs.d/$greg_fpr.rev" "$out/greg.rev"
sed 's/^:-----BEGIN/-----BEGIN/' "$out/greg.rev" | gpg --list-packets > "$out/greg.rev.packets"
grep -q 'sigclass 0x20' "$out/greg.rev.packets"

echo "wrote $out"
