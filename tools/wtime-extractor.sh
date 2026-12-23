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

seed=goose-to-wasm-v2026.6-18-linux-x64
release goose-to-wasm v2026.6-18 "$seed.tar.gz" \
    39083d4f19847448574878d76729a34098663450b2c7aaeeaa92371bdce6963c
release wtime v0.18.39 wtime-aot-v0.18.39-x86_64-unknown-linux-gnu.tar.gz \
    1956ca338902ad0500a88e5eae6175e3a6d82d78ddd7e0bada488abba69bd2b0
goosew="$tmp/$seed/bin/goosew"
seed_sha=eaddd335cafe437d2b65a3005615e12570b74e1d86ad426f074b3ecc277bdd0e
echo "$seed_sha  $goosew" | sha256sum --check
python3 - "$tmp/$seed/build-info.json" "$seed_sha" <<'PYTHON'
import json, sys
with open(sys.argv[1]) as f:
    build = json.load(f)
if build["fixed_point"] is not True or build["executable_sha256"] != sys.argv[2]:
    sys.exit("unexpected Goosew release build metadata")
PYTHON
echo "276648f3bf0c013aa70ec35327419267f5b91c17fea4213b4e2711d16ab07f71  $tmp/wtime-aot" | sha256sum --check
test "$("$goosew" --version)" = 'goose-to-wasm v2026.6-18 (Goose v2026.6)'

# Fixed regions are required. Without them this Goosew's read_stdin returns
# zeros for all but the last page of a large input. The layout reserves
# sparse address space and does not set the compiler module's profile.
"$goosew" --no-daemon --stdlib "$tmp/$seed/bin/stdlib" src/main.goose \
    --target wasm-direct -O2 --wasm-memory64 --wasm-max-pages 4194304 --wasm-fixed-regions -o "$tmp/extract.wasm"
# CI builds this once and runs it on other machines. By default wtime-aot
# targets the build machine's CPU, and an older one then refuses to start.
"$tmp/wtime-aot" "$tmp/extract.wasm" --backend x64 --target-cpu x86-64-v2 -o "$tmp/extract"
mv -f "$tmp/extract.wasm" build/extract-wtime.wasm
mv -f "$tmp/extract" build/extract-wtime
