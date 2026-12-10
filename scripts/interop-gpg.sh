#!/usr/bin/env bash
# The GnuPG interoperability matrix: {keygen, sign, encrypt, sign+encrypt} x {lean-chat -> gpg, gpg -> lean-chat}.
#
# Runs with fresh keys in a throwaway GNUPGHOME, so it never touches your own keyring:
#   Lena  a key made by `lean-chat keygen`
#   Greg  a key made by gpg (ed25519 primary, cv25519 subkey, no passphrase), exported to files
# Every cell checks the receiving side's verdict, and that the data arrives unchanged:
#   keygen        gpg imports Lena's public and secret keys, all signatures good  |  lean-chat reads
#                 Greg's public and secret keys, all self-signatures good
#   sign          gpg --verify of our signed message: good, with the lean-chat notation  |  lean-chat
#                 verifies gpg's signed message and detached signature
#   encrypt       gpg decrypts ours (good MDC)  |  lean-chat decrypts gpg's -z 0 message
#   sign+encrypt  gpg decrypts ours and verifies Lena's signature  |  lean-chat opens gpg's -s -e message
#                 and verifies Greg's signature
#   revoke        gpg imports `lean-chat revoke`'s certificate and lists Lena's key as revoked  |
#                 gpg revokes Greg's key; `lean-chat contact import` of the export stops using him
# plus a row where lean-chat uses gpg-made secret keys: it seals with Greg's key to Lena and opens it.
# and offline chat (`lean-chat seal`/`open`) between a profile holding Greg's key and one holding Lena's.
#
# Usage: bash scripts/interop-gpg.sh     (exit 0 if every cell passes; logs of failures are printed)
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
lake build lean-chat >/dev/null
bin="$root/.lake/build/bin/lean-chat"
if [ -x "$bin.exe" ]; then bin="$bin.exe"; fi

work="$(mktemp -d)"
GNUPGHOME="$work/gnupg"
mkdir "$GNUPGHOME"
chmod 700 "$GNUPGHOME" 2>/dev/null || true   # gpg warns about open permissions; Windows ignores modes
export GNUPGHOME
trap 'gpgconf --kill gpg-agent >/dev/null 2>&1 || true; rm -rf "$work"' EXIT
gpg_() { gpg --batch --yes --quiet --pinentry-mode loopback --passphrase '' --trust-model always "$@"; }
lc() { "$bin" "$@"; }

cd "$work"
printf 'interop test message: héllo, lean-chat\n' > msg.txt

# Keys.
lc keygen 'Lena Example <lena@example.org>' lena >/dev/null
gpg_ --quick-gen-key 'Greg Example <greg@example.org>' ed25519 sign,cert never 2>/dev/null
greg_fpr="$(gpg --with-colons --list-keys greg@example.org 2>/dev/null | awk -F: '/^fpr:/ { print $10; exit }')"
gpg_ --quick-add-key "$greg_fpr" cv25519 encr never 2>/dev/null
gpg_ --armor --export greg@example.org > greg.pub.asc 2>/dev/null
gpg_ --armor --export-secret-keys greg@example.org > greg.sec.asc 2>/dev/null

# Each cell is a function run in a subshell with `set -e`, one check per line, so the first failing
# command fails the cell. (Bash ignores `set -e` inside `if` conditions, `&&` lists and after `!`, so
# the cells use none of those for their checks.) Output goes to a log, shown only if the cell fails.
fails=0
declare -A result
cell() {
  local name="$1"; shift
  local rc=0
  set +e
  ( set -e; "$@" ) > "$work/$name.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    result[$name]="PASS"
  else
    result[$name]="FAIL"
    fails=$((fails + 1))
  fi
}
has() { grep -q "$1" "$2"; }
lacks() { if grep -q "$1" "$2"; then echo "unexpected: $1 in $2"; return 1; fi; }
atLeast() { [ "$(grep -c "$2" "$3")" -ge "$1" ]; }

keygen_us() {
  gpg_ --import lena.pub.asc lena.sec.asc
  gpg --batch --with-colons --check-sigs lena@example.org > sigs.txt
  atLeast 2 '^sig:!' sigs.txt
  lacks '^sig:[^!]' sigs.txt
  gpg --batch --list-secret-keys lena@example.org
}
keygen_gpg() {
  lc dev pgp-dump greg.pub.asc > greg.pub.dump
  lc dev pgp-dump greg.sec.asc > greg.sec.dump
  for f in greg.pub.dump greg.sec.dump; do
    atLeast 2 '^  good ' "$f"
    lacks '^  BAD ' "$f"
    lacks 'not a lean-chat' "$f"
  done
}
sign_us() {
  # Without a lean-chat tag by default (Stage 48), as gpg signs.
  lc dev pgp-sign lena.sec.asc msg.txt -o plain-by-us.asc
  gpg --batch --status-fd 1 --verify plain-by-us.asc > st.txt 2>/dev/null
  has '^\[GNUPG:\] GOODSIG ' st.txt
  lacks 'NOTATION_NAME' st.txt
  lc dev pgp-sign --chat-tag lena.sec.asc msg.txt -o signed-by-us.asc
  gpg --batch --status-fd 1 --verify signed-by-us.asc > st.txt 2>/dev/null
  has '^\[GNUPG:\] GOODSIG ' st.txt
  has '^\[GNUPG:\] NOTATION_NAME protocol@lean-chat$' st.txt
  gpg_ --output out.txt --decrypt signed-by-us.asc
  cmp out.txt msg.txt
}
sign_gpg() {
  gpg_ -z 0 --local-user greg@example.org --output signed-by-gpg.gpg --sign msg.txt
  lc dev pgp-verify greg.pub.asc signed-by-gpg.gpg -o out.txt
  cmp out.txt msg.txt
  gpg_ --local-user greg@example.org --output msg.sig --detach-sign msg.txt
  lc dev pgp-verify greg.pub.asc msg.sig msg.txt
}
encrypt_us() {
  lc dev pgp-encrypt greg.pub.asc msg.txt -o enc-by-us.asc
  gpg_ --status-fd 1 --output out.txt --decrypt enc-by-us.asc > st.txt
  has '^\[GNUPG:\] DECRYPTION_OKAY$' st.txt
  has '^\[GNUPG:\] GOODMDC$' st.txt
  cmp out.txt msg.txt
}
encrypt_gpg() {
  gpg_ -z 0 --recipient lena@example.org --output enc-by-gpg.gpg --encrypt msg.txt
  lc dev pgp-decrypt lena.sec.asc enc-by-gpg.gpg -o out.txt
  cmp out.txt msg.txt
}
seal_us() {
  lc dev seal --chat-tag lena.sec.asc greg.pub.asc msg.txt -o sealed-by-us.asc
  gpg_ --status-fd 1 --output out.txt --decrypt sealed-by-us.asc > st.txt
  has '^\[GNUPG:\] GOODMDC$' st.txt
  has '^\[GNUPG:\] GOODSIG ' st.txt
  has '^\[GNUPG:\] NOTATION_NAME protocol@lean-chat$' st.txt
  cmp out.txt msg.txt
}
seal_gpg() {
  gpg_ -z 0 --local-user greg@example.org --recipient lena@example.org --output sealed-by-gpg.gpg \
    --sign --encrypt msg.txt
  lc dev open lena.sec.asc greg.pub.asc sealed-by-gpg.gpg -o out.txt
  cmp out.txt msg.txt
}
gpg_keys_in_lean_chat() {
  lc dev seal --chat-tag greg.sec.asc lena.pub.asc msg.txt -o sealed-with-greg.asc
  lc dev open --require-tag lena.sec.asc greg.pub.asc sealed-with-greg.asc -o out.txt
  cmp out.txt msg.txt
  lc dev seal --chat-tag lena.sec.asc greg.pub.asc msg.txt -o sealed-to-greg.asc
  lc dev open --require-tag greg.sec.asc lena.pub.asc sealed-to-greg.asc -o out2.txt
  cmp out2.txt msg.txt
}
# Offline chat (Stage 15) between a profile holding Greg's gpg-made key and one holding Lena's.
fpr_of() { lc whoami -p "$1" | awk 'f { sub(/^ +/, ""); print; exit } /^lean-chat fingerprint/ { f = 1 }'; }
offline_chat() {
  export LEAN_CHAT_HOME="$work/home"
  lc keygen --import greg.sec.asc -p greg
  lc keygen --import lena.sec.asc -p lena
  lc contact add lena lena.pub.asc --fingerprint "$(fpr_of lena)" -p greg
  lc contact add greg greg.pub.asc --fingerprint "$(fpr_of greg)" -p lena
  lc seal lena hello from greg -p greg -o g2l.asc
  lc open g2l.asc -p lena > shown.txt
  has 'From greg' shown.txt
  has 'hello from greg' shown.txt
  lc open g2l.asc -p lena > again.txt 2> again.err || true
  has 'replay' again.err
  lacks 'hello from greg' again.txt
  # gpg (holding Lena's secret key since keygen_us) opens it too, and sees Greg's tagged signature.
  gpg_ --status-fd 1 --output g2l.txt --decrypt g2l.asc > st.txt
  has '^\[GNUPG:\] GOODSIG ' st.txt
  has '^\[GNUPG:\] NOTATION_NAME protocol@lean-chat$' st.txt
  echo "hi greg" | lc seal greg -p lena -o l2g.asc
  lc open l2g.asc -p greg > shown2.txt
  has 'hi greg' shown2.txt
}
# Revocation (Stage 42), after the offline chat: Lena's profile revokes its key and gpg imports the
# certificate; gpg revokes Greg's key and Lena's profile imports it.
revoke_us() {
  export LEAN_CHAT_HOME="$work/home"
  lc revoke -p lena --reason retired -o lena.rev
  gpg_ --import lena.rev
  gpg --batch --with-colons --list-keys lena@example.org > cols.txt
  has '^pub:r:' cols.txt
}
revoke_gpg() {
  export LEAN_CHAT_HOME="$work/home"
  printf 'y\n3\nretired by gpg\n\ny\n' |
    gpg --batch --yes --pinentry-mode loopback --passphrase '' --command-fd 0 \
      --edit-key "$greg_fpr" revkey save
  gpg_ --armor --export greg@example.org > greg-revoked.asc
  lc contact import greg-revoked.asc -p lena > imported.txt
  has "greg's key is revoked" imported.txt
  lc contact list -p lena > list.txt
  has 'NOT USED' list.txt
  lc seal greg 'still there?' -p lena -o refused.asc 2> refused.err || true
  has 'revoked' refused.err
}
# A cell that must fail: it checks that the harness really detects failures.
harness_detects_failure() {
  has 'this text is not in the file' msg.txt
  true
}

cell keygen_us keygen_us
cell keygen_gpg keygen_gpg
cell sign_us sign_us
cell sign_gpg sign_gpg
cell encrypt_us encrypt_us
cell encrypt_gpg encrypt_gpg
cell seal_us seal_us
cell seal_gpg seal_gpg
cell gpg_keys gpg_keys_in_lean_chat
cell offline offline_chat
cell revoke_us revoke_us
cell revoke_gpg revoke_gpg
cell harness harness_detects_failure
if [ "${result[harness]}" = PASS ]; then
  echo "the test harness did not detect a failing check" >&2
  exit 1
fi
unset 'result[harness]'
fails=$((fails - 1))

echo "gpg $(gpg --version | head -1 | awk '{print $3}')"
printf '%-14s %-18s %-18s\n' "" "lean-chat -> gpg" "gpg -> lean-chat"
printf '%-14s %-18s %-18s\n' keygen "${result[keygen_us]}" "${result[keygen_gpg]}"
printf '%-14s %-18s %-18s\n' sign "${result[sign_us]}" "${result[sign_gpg]}"
printf '%-14s %-18s %-18s\n' encrypt "${result[encrypt_us]}" "${result[encrypt_gpg]}"
printf '%-14s %-18s %-18s\n' sign+encrypt "${result[seal_us]}" "${result[seal_gpg]}"
printf '%-14s %-18s %-18s\n' revoke "${result[revoke_us]}" "${result[revoke_gpg]}"
echo "lean-chat sealing and opening with gpg-made secret keys: ${result[gpg_keys]}"
echo "offline chat between profiles with a gpg-made and a lean-chat key: ${result[offline]}"

if [ "$fails" -gt 0 ]; then
  for name in "${!result[@]}"; do
    if [ "${result[$name]}" = FAIL ]; then
      echo "--- $name log:"
      cat "$work/$name.log"
    fi
  done
  exit 1
fi
