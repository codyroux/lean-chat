#!/usr/bin/env bash
# Re-create c/vendor/ from the upstream release archives, verifying them against pinned hashes.
#
# What gets vendored (unmodified upstream files only):
#   c/vendor/monocypher/  src/monocypher.{c,h}, src/optional/monocypher-ed25519.{c,h}, LICENCE.md, README.md
#   c/vendor/bearssl/     inc/, src/, LICENSE.txt, README.txt
# Not vendored: docs, tests, tools, build files, and BearSSL's prebuilt T0Comp.exe.
#
# Also writes c/vendor/MANIFEST.sha256 (SHA-256 of every vendored file), so anyone can check the tree
# against the archives without re-running this script.
#
# How the pinned archive hashes were checked (2026-12-03):
#   monocypher-4.0.3.tar.gz  matches the SHA-512 published at https://monocypher.org/download/
#   bearssl-0.6.tar.gz       no checksum is published upstream; matches the SHA-256 and size recorded
#                            independently in FreeBSD ports (security/bearssl/distinfo, 2018)
#
# Usage: bash scripts/vendor-c.sh
set -euo pipefail

MONO_VER=4.0.3
MONO_URL="https://monocypher.org/download/monocypher-${MONO_VER}.tar.gz"
MONO_SHA256=8cc9bc341a66249016db9bd70e9142d8d0aef9945973744b1ac05dbc55d8ee66

BEAR_VER=0.6
BEAR_URL="https://bearssl.org/bearssl-${BEAR_VER}.tar.gz"
BEAR_SHA256=6705bba1714961b41a728dfc5debbe348d2966c117649392f8c8139efc83ff14

root="$(cd "$(dirname "$0")/.." && pwd)"
vendor="$root/c/vendor"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fetch() {  # url sha256 file
  curl -sSfL "$1" -o "$work/$3"
  local got
  got="$(sha256sum "$work/$3" | cut -d' ' -f1)"
  if [ "$got" != "$2" ]; then
    echo "SHA-256 mismatch for $3: expected $2, got $got" >&2
    exit 1
  fi
  echo "verified $3"
}

fetch "$MONO_URL" "$MONO_SHA256" mono.tar.gz
fetch "$BEAR_URL" "$BEAR_SHA256" bear.tar.gz

mkdir -p "$work/mono" "$work/bear"
m="monocypher-${MONO_VER}"
tar -xzf "$work/mono.tar.gz" -C "$work/mono" \
  "$m/src/monocypher.c" "$m/src/monocypher.h" \
  "$m/src/optional/monocypher-ed25519.c" "$m/src/optional/monocypher-ed25519.h" \
  "$m/LICENCE.md" "$m/README.md"
b="bearssl-${BEAR_VER}"
tar -xzf "$work/bear.tar.gz" -C "$work/bear" "$b/inc" "$b/src" "$b/LICENSE.txt" "$b/README.txt"

rm -rf "$vendor/monocypher" "$vendor/bearssl"
mkdir -p "$vendor"
cp -R "$work/mono/$m" "$vendor/monocypher"
cp -R "$work/bear/$b" "$vendor/bearssl"

(cd "$vendor" && find monocypher bearssl -type f | LC_ALL=C sort | xargs sha256sum) > "$vendor/MANIFEST.sha256"
echo "vendored Monocypher $MONO_VER and BearSSL $BEAR_VER into $vendor"
echo "$(wc -l < "$vendor/MANIFEST.sha256") files listed in c/vendor/MANIFEST.sha256"
