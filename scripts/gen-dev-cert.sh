#!/usr/bin/env bash
# Make a self-signed EC P-256 certificate for running lean-chat-server over HTTPS during development.
#
#   bash scripts/gen-dev-cert.sh [DIR]          (default DIR: ./dev-tls)
#
# Writes DIR/cert.pem (valid one year, for localhost and 127.0.0.1) and DIR/key.pem (unencrypted
# PKCS#8, readable only by you). Then:
#
#   lake exe lean-chat-server serve --port 8443 --tls-cert DIR/cert.pem --tls-key DIR/key.pem
#   curl --cacert DIR/cert.pem https://localhost:8443/v1/health
#
# Needs the openssl command (Git for Windows ships one). TLS hides metadata from passive observers;
# lean-chat's security does not depend on it (docs/PLAN.md §4).
set -euo pipefail
export MSYS2_ARG_CONV_EXCL="/CN="   # Git Bash: do not rewrite "/CN=..." as a Windows path (paths still are)

dir="${1:-./dev-tls}"
mkdir -p "$dir"
umask 077
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -days 365 \
  -subj "/CN=localhost" -addext "subjectAltName=DNS:localhost,IP:127.0.0.1" \
  -keyout "$dir/key.pem" -out "$dir/cert.pem"
chmod 600 "$dir/key.pem"
chmod 644 "$dir/cert.pem"
echo "wrote $dir/cert.pem and $dir/key.pem"
openssl x509 -in "$dir/cert.pem" -noout -subject -enddate -fingerprint -sha256
