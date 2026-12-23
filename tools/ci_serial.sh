#!/usr/bin/env bash
# Run from the repository root after the pinned toolchain and checkout checks.
set -euo pipefail

time_stage() {
    python3 tools/ci_timing.py "$@"
}

check_fixed_writers() {
    local work fixed
    mkdir -p build
    work=$(mktemp -d build/writers-XXXXXXXX)
    # Four of these at once come close to the 16 GB of a hosted runner.
    GOOXEDO_JOBS=3 time_stage writers-generate ./gooxedo batch "$SELFHOST/main.goose" examples/emission/fixed/plan.json \
        --coverage "$SELFHOST" | tee "$work/fixed.log"
    fixed=$(tail -n 1 "$work/fixed.log")
    time_stage writers-replay ./gooxedo replay "$fixed" --require-current
    time_stage writers-negatives python3 tests/fixed_writers.py "$fixed"
    time_stage decimal-generate ./gooxedo batch "$SELFHOST/main.goose" examples/emission/decimal/plan.json \
        --coverage "$SELFHOST" | tee "$work/decimal.log"
    time_stage decimal-replay ./gooxedo replay "$(tail -n 1 "$work/decimal.log")" --require-current
}

prepare_stdlib() {
    mkdir -p build/ci
    { printf 'import std;\n'; cat examples/gate/gate.goose; } > build/ci/stdlib.goose
}

check_coverage() {
    local report=$1 module
    module=$(dirname "$report")/module.json
    test -n "$BASE"
    git show "$BASE:examples/compiler.json" > build/ci/base-plan.json
    time_stage coverage python3 tools/ci-coverage.py "$report" build/ci/manifest.json build/ci/base-plan.json
    time_stage milestones python3 tools/milestones.py build/ci/manifest.json --through M6
    if [[ ${2-} == parallel ]]; then
        # Each check reads the completed report and uses private fixtures.
        # Collect all statuses even if an earlier process has already failed.
        local queue negatives variants status=0
        time_stage coverage-queue python3 tools/coverage_queue.py build/ci/manifest.json "$module" > build/ci/queue.csv &
        queue=$!
        time_stage compiler-negatives python3 tests/compiler.py "$report" &
        negatives=$!
        time_stage specializations python3 tests/specializations.py build/ci/manifest.json "$module" &
        variants=$!
        wait "$queue" || status=$?
        wait "$negatives" || status=$?
        wait "$variants" || status=$?
        return "$status"
    fi
    time_stage coverage-queue python3 tools/coverage_queue.py build/ci/manifest.json "$module" > build/ci/queue.csv
    time_stage compiler-negatives python3 tests/compiler.py "$report"
    time_stage specializations python3 tests/specializations.py build/ci/manifest.json "$module"
}

run_serial_gate() {
    local report
    time_stage interfaces make interfaces
    test -s "$SELFHOST/main.goose"
    time_stage regression make test
    check_fixed_writers

    prepare_stdlib
    # The compiler always includes arithmetic as the first of the five programs.
    time_stage compiler ./gooxedo compiler ../goose-to-wasm --all-planned --self-compile \
        --program examples/gate/gate.goose examples/gate/plan.json \
        --program examples/linked/lookup.goose examples/linked/plan.json \
        --program build/ci/stdlib.goose examples/gate/plan.json \
        --program examples/links/list.goose examples/links/plan.json | tee build/ci/compiler.log
    report=$(tail -n 1 build/ci/compiler.log)
    time_stage compiler-replay python3 tools/manifest.py "$report" --replay full \
        --checkout ../goose-to-wasm > build/ci/manifest.json
    check_coverage "$report"
}

case "${1-}:$#" in
    all:1) run_serial_gate ;;
    writers:1) check_fixed_writers ;;
    stdlib:1) prepare_stdlib ;;
    coverage:2|parallel-coverage:2)
        [[ $2 = /* ]] || { echo "Expected an absolute compiler report path" >&2; exit 2; }
        check_coverage "$2" "${1%-coverage}"
        ;;
    *)
        echo "Usage: bash tools/ci_serial.sh {all|writers|stdlib|coverage /path/to/compiler-check.json|parallel-coverage /path/to/compiler-check.json}" >&2
        exit 2
        ;;
esac
