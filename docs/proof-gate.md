# Running and reviewing the proof gate

The required results are **Regression** and **Compiler**. Readiness checks
the proposed merge, tool bootstrap and a small Wasm proof. It cannot establish
either final result. A pull request must test the synthetic merge with the
event's exact base and head as parents. Compare its tree with the actual
main push, which runs the complete gate on that commit again.

## Work and evidence

The standard Ubuntu 24.04 jobs use three local proof workers each. At most
ten compiler and ten regression jobs run concurrently. The final jobs can
start independently as soon as their own inputs are complete. The compiler
partition uses the elapsed time from the proof-directory log to the
receipt log in [the serial run](https://github.com/mewhhaha/goose-formal/actions/runs/50703114353)
and [the first sharded run](https://github.com/mewhhaha/goose-formal/actions/runs/50714029300).
An interval of at least 40 and 80 seconds respectively gets weight six,
or at least 20 and 40 seconds gets weight three. All other entries,
including new ones, get weight one. Logging waits for earlier receipts,
so these are approximate scheduling hints. The scheduler assigns larger
weights first to the lightest group, then restores declaration request order.
Both final jobs derive their expected assignments from the checked plan.

* Readiness builds the pinned Goosew and BendTT releases concurrently.
  Both the fixed point and kernel checksum must pass before tool
  publication. A one-day artifact contains the resulting tools.
  Every consumer checks out the same sources, recomputes the run, attempt,
  workflow, revision and tree binding, verifies the digest from the producing
  job and checks each tool before use.
* Regression partitions the same functions called by `make test`. It
  requires the entire ordinary Wasm plan, runtime oracles and the additional
  checks on their assigned receipts. The final job verifies exact assignments
  and independently rebuilds the ordinary IR and Wasm. One job runs both
  interface levels and the four source-only writers, replay and negatives.
  Up to two independent runtime oracles run together. All 49 follow-up
  checks stay ordered after their runtime checks. The row suite checks
  three distinct member folders at a time and joins before the final fixture.
* Each compiler job uses the hosted memory and region profile. It creates
  fresh proofs and performs full module replay on its own disjoint set.
  Replay audits the archive, extracts again, elaborates again and runs
  BendTT again. The reproduced receipt digests must match the originals.
  Workers transfer only the required files as deduplicated blobs. The final
  job builds its own IR, statistics and Wasm, reconstructs the entire
  inventory and checks both the exact partition and its replay bindings.
  It runs the shared compiler and report checks including cross-shard calls,
  entry, runtime probes, self-build and all five programs in both passes.
  The self-build overlaps the five ordered programs in separate Node
  processes using the same checked, read-only compiler. After the report
  snapshot, saved-inventory verification overlaps fresh replay extraction.
  Both checks must finish successfully before replay can execute. Only then
  does the job generate the manifest and run the coverage and milestones.
  The queue, specialization and negative tests read those completed files
  concurrently. Every process must succeed and the receipts must stay fixed.
* Each matrix entry emits a distinct digest through an Actions job output.
  Both final jobs require the exact output and artifact sets for the current
  attempt. Partial reruns cannot borrow any results from earlier attempts.
  If transfer fails, use a fresh full run or the serial reproduction below.

Job outputs and artifacts depend on the workflow code in the proposed
tree. Review changes to that code independently. A run provides no
certification of unproved declarations or of an unreviewed workflow.

## Regression scheduling

The ten jobs consist of four standard groups, five ordinary example groups
and one interface and writer job. The standard groups divide the ten
arithmetic cases from `tests/check.py` without dividing any case's batch,
replays or mutations. The serial suite uses the same functions in its
original order. Replacing the single arithmetic assignment with ten named
cases increases the assignment count by nine.

The schedule uses observations from [the frame PR](https://github.com/mewhhaha/goose-formal/actions/runs/50735782854),
[its main push](https://github.com/mewhhaha/goose-formal/actions/runs/50740391774)
and [the extraction experiment](https://github.com/mewhhaha/goose-formal/actions/runs/50744670924).
Arithmetic took 1,082, 1,046 and 788 seconds respectively. We estimated
case costs from consecutive completion messages. Moving whole cases to
the four standard groups frees one job for examples within the same cap.

For the initial example weights, start with eight times the existing
compiler proof weight. Add the median interval in seconds between the
first and last runtime messages beginning with that function name,
rounded to seconds per run, and four per follow-up. A missing interval
contributes zero. This estimates relative cost with three proof workers
and two runtime workers. Interleaved messages and the difference between
ordinary and hosted proof costs make these estimates approximate.
Scores of at least 85, 50 and 25 have weights 8, 5 and 3 respectively.
All other names, including newly added ones, have weight 1. The scheduler
assigns heavy items first, breaking ties by plan position and then lowest
loaded job index. Each job runs its assigned requests in plan order and
keeps their runtime checks and ordered follow-ups together.

To refine these hints, use the `Regression timing` lines from a successful
run on the exact plan. They record nanoseconds inside each worker before
ordered reporting. The zero-based indices refer to `ARITHMETIC_CHECKS`,
the full `examples/compiler.json` before subset selection, and
`COMPILER_CASES` for follow-ups. The `case-ns` lines retain the runtime,
follow-up and `arithmetic_checks:<function>` names across schedule changes.
These named and positional timers cover the same calls. Use either series
for each call and account for overlapping workers. Timings do not control
the running schedule or count as evidence for any check.

## Serial reproduction

Use the pinned sibling checkout, Bend installation, Node and Python from
[the workflow](../.github/workflows/proofs.yml). Start with a clean build
directory. Verify the compiler bootstrap with `python3 scripts/bootstrap.py
--verify` from the sibling directory. With the same Bash environment and
working directory as the proof steps, run the following commands. Supply
the actual base commit in `BASE` so lost coverage is an error.

```sh
set -eu
: "${BASE:?set the base commit to check for lost coverage}"
export BASE
export GOOSEW="$(realpath ../goose-to-wasm/build/bin/goosew)"
export SELFHOST="$(realpath ../goose-to-wasm/selfhost)"
export GOOXEDO_JOBS=2
export CI_ROW_JOBS=1
test -s "$SELFHOST/main.goose"
python3 -c 'import sys; sys.exit(0 if __debug__ else "Python assertions are disabled")'
bash tools/ci_serial.sh all
```

This runs the original complete local commands including `make test` and
`tools/manifest.py --replay full`. It needs no Actions artifacts. A local
run cannot replace required hosted results.

## Timing

Compare exact checkouts, proof plans, pins and runner classes. Measure wall
time from workflow creation through the last required completion, including
queue time. Sum each job's start-to-finish duration for runner time.
Stage summaries show elapsed seconds and the maximum individual process RSS
on Linux. Overlapping phase times cannot be added to obtain wall time.
Elaboration and kernel times use the proof book's write time to approximate
the split. Timings never determine acceptance.
