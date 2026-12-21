#!/usr/bin/env bash
# Readiness only. The two builds share neither outputs nor timing files.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
: "${GITHUB_ENV:?}" "${GITHUB_PATH:?}" "${GITHUB_STEP_SUMMARY:?}" "${GOOSEW:?}"
mode=${CI_BOOTSTRAP-serial}
case "$mode" in
    serial) options=() ;;
    split) options=(--jobs 3) ;;
    *) echo "Invalid bootstrap mode" >&2; exit 2 ;;
esac
echo "Goosew bootstrap mode: $mode"
work=$(mktemp -d "${RUNNER_TEMP:?}/ci-bootstrap.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
touch "$work/kernel.md" "$work/bootstrap.md"

# Keep command output private. Publish only timing, exit status and tool digests.
# Stage the runner file commands until both builds and the pin checks succeed.
timing="$PWD/tools/ci_timing.py"
SECONDS=0
GITHUB_STEP_SUMMARY="$work/kernel.md" GITHUB_ENV="$work/env" GITHUB_PATH="$work/path" \
    python3 "$timing" kernel-build bash tools/ci-bend.sh >/dev/null 2>&1 &
kernel_pid=$!
(
    cd ../goose-to-wasm
    test "$GOOSEW" = "$PWD/build/bin/goosew"
    GITHUB_STEP_SUMMARY="$work/bootstrap.md" GITHUB_ENV="$work/bootstrap.env" GITHUB_PATH="$work/bootstrap.path" \
        python3 "$timing" bootstrap python3 scripts/bootstrap.py --verify "${options[@]}"
) >/dev/null 2>&1 &
bootstrap_pid=$!

kernel_status=0
bootstrap_status=0
wait "$kernel_pid" || kernel_status=$?
wait "$bootstrap_pid" || bootstrap_status=$?
{
    cat "$work/kernel.md" "$work/bootstrap.md"
    printf -- '- Combined wall time %s s. Exit codes kernel-build=%s bootstrap=%s.\n' \
        "$SECONDS" "$kernel_status" "$bootstrap_status"
} | tee -a "$GITHUB_STEP_SUMMARY"
if (( kernel_status != 0 )); then exit "$kernel_status"; fi
if (( bootstrap_status != 0 )); then exit "$bootstrap_status"; fi

# GITHUB_ENV and GITHUB_PATH only take effect in subsequent steps.
BENDTT="$RUNNER_TEMP/bendtt"
export PATH="$RUNNER_TEMP/bend/bin:$PATH"
printf 'BEND_DIR=%s/bend/bend2\nBENDTT=%s\n' "$RUNNER_TEMP" "$BENDTT" | cmp -s - "$work/env"
printf '%s/bend/bin\n' "$RUNNER_TEMP" | cmp -s - "$work/path"
test "$(command -v bend)" = "$RUNNER_TEMP/bend/bin/bend"
if [[ "$mode" == split ]]; then
    GITHUB_ENV="$work/split.env" python3 tools/ci_split.py
    [[ $(<"$work/split.env") =~ ^CI_SPLIT_SHA256=[0-9a-f]{64}$ ]]
fi
version=$("$GOOSEW" --version 2>/dev/null)
test "$version" = 'goose-to-wasm v2026.6-2 (Goose v2026.6)'
sha256sum "$GOOSEW" "$BENDTT" "$(command -v bend)"
cat "$work/env" >> "$GITHUB_ENV"
if [[ "$mode" == split ]]; then cat "$work/split.env" >> "$GITHUB_ENV"; fi
cat "$work/path" >> "$GITHUB_PATH"
