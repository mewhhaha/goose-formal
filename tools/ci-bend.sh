#!/usr/bin/env bash
# Install only into this job's temporary directory. Verify downloads before extraction.
set -euo pipefail
cd "${RUNNER_TEMP:?}"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
curl --fail --location --retry 3 --silent --show-error \
    https://github.com/bendlang/bend/releases/download/v2.0.41/bend-2.0.41-linux-x64.tar.gz -o "$scratch/bend.tar.gz"
echo "dd76436bd4f9fca944ca3a9afe5c4bfeb1d0049ec82186f174da470ffb73e25b  $scratch/bend.tar.gz" | sha256sum -c -
tar --warning=no-unknown-keyword -xzf "$scratch/bend.tar.gz"

curl --fail --location --retry 3 --silent --show-error \
    https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-linux.tar.zst -o "$scratch/lean.tar.zst"
echo "caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b  $scratch/lean.tar.zst" | sha256sum -c -
tar -C "$scratch" -xf "$scratch/lean.tar.zst"
export PATH="$scratch/lean-4.34.0-linux/bin:$PWD/bend/bin:$PATH"
export BEND_DIR="$PWD/bend/bend2" BENDTT="$PWD/bendtt"
(
    cd "$scratch"
    cp "$BEND_DIR/bendtt.lean" .
    lean --version
    lean -c bendtt.c bendtt.lean
    leanc -O3 -DNDEBUG bendtt.c -o "$BENDTT"
)
echo "da51d56caf013a84caa49188b1f73027a176e1c5939b3176761c040fbf98e0fe  $BENDTT" | sha256sum -c -
test "$(bend version)" = 'bend 2.0.41'
echo "$PWD/bend/bin" >> "$GITHUB_PATH"
printf 'BEND_DIR=%s\nBENDTT=%s\n' "$BEND_DIR" "$BENDTT" >> "$GITHUB_ENV"
