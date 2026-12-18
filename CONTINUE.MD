# Continue compiler verification

Updated 2026-12-18. **402 of 2,803 selfhost functions (14.34%)** passed
[full source and Wasm replay](docs/manifest.md#reverse-lifetime-marks)
at Gooxedo `28e9515` with goose-to-wasm `2ac9298`. **2,401 remain**.
This percentage measures declarations. It cannot estimate the effort
remaining or establish correctness of the whole compiler.

The run covered 202 functions without source entry conditions and 200
with them. All 371 captured call pairs, 264 runtime cases, five programs
and the Wasm self-build passed. [M0 through M6](docs/implementation-plan.md)
passed against the previous 400. M7 still needs `cc_frame_size`
([#22](https://github.com/mewhhaha/goose-formal/issues/22)).
442 original M8 candidates remain. See the [trust boundary](docs/trust.md)
and [project tracker](https://github.com/mewhhaha/goose-formal/issues/1).

## Start here

Use the [pinned tools](README.md#prove-a-standard-library-function) with
Bend 2.0.41, Node, and the built sibling compiler at `2ac9298`.
Run from the repository root. Keep source and receipt paths stable.

```sh
set -eu
compiler=$(realpath ../goose-to-wasm)
export GOOSEW="$compiler/build/bin/goosew" SELFHOST="$compiler/selfhost"
export GOOXEDO_JOBS=5
git -C "$compiler" rev-parse --short HEAD
"$GOOSEW" --version
mkdir -p build
work=$(mktemp -d build/continue-XXXXXXXX)
```

Run the full regression suite in the same shell.

```sh
make test > "$work/test.log" 2>&1 || { tail -n 40 "$work/test.log"; exit 1; }
```

**First open check** is [#272](https://github.com/mewhhaha/goose-formal/issues/272).
The last full suite stopped when `wc_load` accepted an IR stride of 16
against a token spelling 8. Commit `3c037f4` checks signed literals before
choosing the multiplication rule. The focused run rejected all 12 changed
IR cases for `wc_load` and `wc_store`. The full suite has yet to run on
that fix. Record the result on #272 and track any new failure separately.

## Continue the four fixed writers

[The plan](examples/emission/fixed/plan.json) passed **source-only** replay
at the end of the session. The source laws check the prefix and exact bytes.
Encoding, frame and linkage checks also passed in isolation. Execution of
the optimized bodies is still open. Keep them out of the 402 until it passes.
To reproduce the source checks independently of the long test suite, use
the environment and work directory above.

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/emission/fixed/plan.json \
  --coverage "$SELFHOST" > "$work/fixed.log"
fixed=$(tail -n 1 "$work/fixed.log")
./gooxedo replay "$fixed" --require-current
python3 tests/fixed_writers.py "$fixed"
```

| Writer | Output bytes, narrow / wide | Peak scratch bytes |
| --- | ---: | ---: |
| `cg_prefix_mapping_body` | 90 / 88 | 192 |
| `cg_allocator_body` | 72 / 73 | 168 |
| `cg_float_wrap_body` | 114 / 114 | 216 |
| `cg_header_publish_body` | 99 / 101 | 224 |

1. Start [#270](https://github.com/mewhhaha/goose-formal/issues/270)
   by adding `--wasm -O2` to the batch. Isolate `cg_prefix_mapping_body`
   first. In [Wasm.bend](src/Wasm.bend), the normal allowance traps on the
   first nested `wb_u`. Passing the checked 192-byte peak to `run_in`
   produced the narrow output in a probe. Require the audited reservation
   in [capture](trusted/capture.py) and [kernel](trusted/kernel.py).
   Reject a shorter budget and check stack restoration and disjoint frames.
2. On `cg_allocator_body`, the first 12 bytes worked in a probe. The next
   stop was `wa_const(7)`. Split long traces at calls and carry explicit
   equalities for intermediate states, as [the source proof](src/FixedWriter.bend)
   does. Check both counters, capacity, unchanged prefix and signed immediates.
3. Exercise both widths. Reject changed operands, branches, counters and
   overwritten bytes. Add passing bodies to [the compiler plan](examples/compiler.json)
   and rerun full replay before closing [#246](https://github.com/mewhhaha/goose-formal/issues/246).
   The separate [resolver](https://github.com/mewhhaha/goose-formal/issues/269)
   first needs two local assignments to survive a branch. Correctness of
   the code these writers emit belongs to [#13](https://github.com/mewhhaha/goose-formal/issues/13).

## Other useful work

- [#197](https://github.com/mewhhaha/goose-formal/issues/197) can reuse
  [Decimal.two](src/Decimal.bend) and [DecimalGuard.agreement](src/DecimalGuard.bend)
  from `94803b0`. Four [examples](examples/division/digits.goose) passed
  optimized Wasm replay, 1,360 runtime cases and 34 rejection checks.
  `cc_number` still needs the backwards loop, scratch suffix and signed
  fallback. It was the first blocker in 21 rows of the 402-function run.
- For broader coverage, [#104](https://github.com/mewhhaha/goose-formal/issues/104)
  tracks `cg_record` (113 first blockers) and
  [#126](https://github.com/mewhhaha/goose-formal/issues/126) tracks
  `diagnose` (67). A shared model for nested record and buffer updates
  takes more work than the four writers but could help more callers.
  These counts measure first failures. Removing one may expose another.

## Rebuild the coverage report

The 402-function run preceded the latest writer, literal and decimal
changes. Generate a fresh baseline on this checkout. Keep its manifest
for the next comparison. The previous five-worker build and replay took
about 49 minutes combined.

```sh
{ printf 'import std;\n'; cat examples/gate/gate.goose; } > "$work/stdlib.goose"
./gooxedo compiler "$compiler" --all-planned --self-compile \
  --program examples/gate/gate.goose examples/gate/plan.json \
  --program examples/linked/lookup.goose examples/linked/plan.json \
  --program "$work/stdlib.goose" examples/gate/plan.json \
  --program examples/links/list.goose examples/links/plan.json > "$work/compiler.log"
report=$(tail -n 1 "$work/compiler.log")
module=$(dirname "$report")/module.json
python3 tools/manifest.py "$report" --replay full --checkout "$compiler" > "$work/manifest.json"
python3 tools/milestones.py "$work/manifest.json" --through M6
python3 tools/coverage_queue.py "$work/manifest.json" "$module" > "$work/queue.csv"
python3 tests/compiler.py "$report"
python3 tests/specializations.py "$work/manifest.json" "$module"
```

On subsequent runs add `--previous path/to/prior/manifest.json` to
`tools/milestones.py`. Keep reports, generated inputs and receipts in
`build/`. Update [#14](https://github.com/mewhhaha/goose-formal/issues/14)
and the [manifest notes](docs/manifest.md) only after replay passes.
