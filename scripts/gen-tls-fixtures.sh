#!/usr/bin/env bash
# Regenerate the TLS fixtures in Test/Fixtures/tls/. The keys are for tests only: they are public.
#
#   cert.pem, key.pem          self-signed EC P-256 (localhost, 127.0.0.1), key in PKCS#8
#   key-sec1.pem               the same key in SEC1 form ("EC PRIVATE KEY", as `openssl ec` writes it)
#   other-cert.pem, other-key.pem   a second P-256 certificate and key (a pin that does not match)
#   p384-cert.pem, p384-key.pem     self-signed EC P-384
#   chain.pem, leaf-key.pem    an EC P-256 certificate issued by an RSA CA, followed by the CA's
#                              certificate (a chain of two, with an RSA issuer)
#   rsa-key.pem                an RSA key (refused: lean-chat serves EC keys only)
#   key-encrypted.pem          key.pem encrypted with a passphrase (refused)
#   *.pin                      openssl's pin (SHA-256 of the SubjectPublicKeyInfo, base64, as curl's
#                              --pinnedpubkey) of cert, other-cert, p384-cert, and chain.pem's CA
#
# The certificates are valid for 100 years, so the tests do not expire. Needs the openssl command.
set -euo pipefail
export MSYS2_ARG_CONV_EXCL="/CN="   # Git Bash: do not rewrite "/CN=..." as a Windows path
cd "$(dirname "$0")/../Test/Fixtures"
mkdir -p tls
cd tls

san="subjectAltName=DNS:localhost,IP:127.0.0.1"
ec_cert() {  # curve, key file, cert file
  openssl req -x509 -newkey ec -pkeyopt "ec_paramgen_curve:$1" -nodes -days 36500 \
    -subj "/CN=localhost" -addext "$san" -keyout "$2" -out "$3" 2>/dev/null
}
ec_cert P-256 key.pem cert.pem
openssl ec -in key.pem -out key-sec1.pem 2>/dev/null
ec_cert P-256 other-key.pem other-cert.pem
ec_cert P-384 p384-key.pem p384-cert.pem

openssl req -x509 -newkey rsa:2048 -nodes -days 36500 -subj "/CN=lean-chat test CA" \
  -keyout ca-key.tmp -out ca-cert.tmp 2>/dev/null
openssl req -new -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -subj "/CN=localhost" \
  -keyout leaf-key.pem -out leaf.csr.tmp 2>/dev/null
printf '%s\n' "$san" > leaf.ext.tmp
openssl x509 -req -in leaf.csr.tmp -CA ca-cert.tmp -CAkey ca-key.tmp -CAcreateserial -days 36500 \
  -extfile leaf.ext.tmp -out leaf-cert.tmp 2>/dev/null
cat leaf-cert.tmp ca-cert.tmp > chain.pem
rm -f ./*.tmp ./*.srl

openssl genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out rsa-key.pem 2>/dev/null
openssl pkcs8 -topk8 -in key.pem -v2 aes-256-cbc -passout pass:test -out key-encrypted.pem
pin() {  # certificate file -> its pin, as curl --pinnedpubkey takes it
  printf 'sha256//%s\n' "$(openssl x509 -in "$1" -pubkey -noout | openssl pkey -pubin -outform der |
    openssl dgst -sha256 -binary | openssl base64)"
}
pin cert.pem > cert.pin
pin other-cert.pem > other-cert.pin
pin p384-cert.pem > p384-cert.pin
awk '/END CERTIFICATE/{n++; if(n==1){next}} n>=1' chain.pem | sed -n '/BEGIN/,$p' > ca.tmp
pin ca.tmp > chain-ca.pin
rm -f ca.tmp
echo "wrote $(pwd)"
ls
