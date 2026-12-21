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

## Split bootstrap qualification

Only a same-repository PR from `astra/qualify-split-readiness` selects
`CI_BOOTSTRAP=split`. Main, forks and all other branches select `serial`.
The mode enters both the attempt identity and the tool manifest. Readiness
runs the pinned Bend build alongside Goosew in either mode. Split adds
`--jobs 3` to `python3 scripts/bootstrap.py --verify` and requires the
[development recipe](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/bootstrap.py#L244-L274)
on both native stages. Each links the runtime and three program objects
in order with Clang 18, `-std=gnu11 -O2 -lm -ldl -pthread`. The split
build disables PGO. The checked-in profile targets Clang 23, so the paired
Clang 18 serial control also built without PGO.

Before smoke, check the exact commands, input hashes, Clang identity,
both C generations and installed compiler against the bootstrap records.
Require the same native digest again when packing the bundle. Each consumer
still checks the producer digest and installed tool bytes. A missing unit,
failed build, changed pin or mismatched evidence fails qualification.
There is no retry with a different recipe. To return to serial, use the
ordinary branch path or explicitly select `serial` in a reviewed revision
and run the entire gate anew. Only a successful split run qualifies split.

The [single-runner pilot](https://github.com/mewhhaha/goose-formal/actions/runs/50759433083/job/156634856366)
ran serial first and split second, before Bend. Cold build directories
took 207.669 and 97.396 seconds respectively. CPU rose from 206.127 to
275.797 seconds and sampled peak summed RSS from 2,068,500 to 2,356,536 KiB.
Both C fixed points, checked IR, Wasm and bindings in both profiles matched.
The native binaries differed. Four compiles can contend with Bend on the
four-core runner. Readiness records combined CPU and wall time, largest
process RSS and the peak sum of resident pages sampled about every 50 ms.
Samples can miss short peaks and count shared pages more than once.

Compare both full final jobs, queue, runner time and peak memory against
the matching main push before considering any default change. A successful
qualification remains specific to the pinned inputs and runner profile.
It does not establish equivalence of native binaries or release eligibility.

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
