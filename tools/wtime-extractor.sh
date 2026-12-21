#!/usr/bin/env bash
# Build only the model extractor. The compiler under proof has its own pin.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -sm) != 'Linux x86_64' ]]; then
    echo 'The pinned wtime extractor requires Linux x86-64.' >&2
    exit 1
fi
mkdir -p build/releases
tmp=$(mktemp -d build/extract-wtime.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT

# Keep only the downloaded archives. Recheck them before each extraction,
# including cache hits. Both compiler paths come from the pinned archives.
release() {
    local project=$1 tag=$2 name=$3 sha=$4 archive="build/releases/$3"
    if [[ ! -f "$archive" ]]; then
        curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
            "https://github.com/mewhhaha/$project/releases/download/$tag/$name" -o "$tmp/$name"
        echo "$sha  $tmp/$name" | sha256sum --check --status
        mv "$tmp/$name" "$archive"
    fi
    echo "$sha  $archive" | sha256sum --check
    tar -xzf "$archive" -C "$tmp" --no-same-owner
}

seed=goose-to-wasm-v2026.6-12-linux-x64
release goose-to-wasm v2026.6-12 "$seed.tar.gz" \
    d0f8c656dda190fe85314f6baecb634d917e12508e61d7da7f992cb1e3cee638
release wtime v0.18.18 wtime-aot-v0.18.18-x86_64-unknown-linux-gnu.tar.gz \
    d3600d2113329646e82ebca9ea1cf0c202b4ad3e58b2576df53cabe423c0e1fc
goosew="$tmp/$seed/bin/goosew"
seed_sha=4e1a2d8b46b09f981ca48a73bd6697947f3b5ceb72f01fdd4658a9ba2531ad7a
echo "$seed_sha  $goosew" | sha256sum --check
python3 - "$tmp/$seed/build-info.json" "$seed_sha" <<'PYTHON'
import json, sys
with open(sys.argv[1]) as f:
    build = json.load(f)
if build["fixed_point"] is not True or build["executable_sha256"] != sys.argv[2]:
    sys.exit("unexpected Goosew release build metadata")
PYTHON
echo "82c380d266d628ad90360cae1236f45cc203a703e53fd79c90ca94e806585f83  $tmp/wtime-aot" | sha256sum --check
test "$("$goosew" --version)" = 'goose-to-wasm v2026.6-12 (Goose v2026.6)'

# Goose's documented large-program Memory64 layout reserves sparse address
# space for fixed regions. This does not set the compiler module's profile.
"$goosew" --no-daemon --stdlib "$tmp/$seed/bin/stdlib" src/main.goose \
    --target wasm-direct -O2 --wasm-memory64 --wasm-max-pages 4194304 -o "$tmp/extract.wasm"
"$tmp/wtime-aot" "$tmp/extract.wasm" --backend x64 -o "$tmp/extract"
mv -f "$tmp/extract.wasm" build/extract-wtime.wasm
mv -f "$tmp/extract" build/extract-wtime
