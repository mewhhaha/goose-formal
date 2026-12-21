# Running and reviewing the proof gate

The required results are **Regression** and **Compiler**. Readiness checks
the proposed merge, tool bootstrap and a small Wasm proof. It cannot establish
either final result. A pull request must test the synthetic merge with the
event's exact base and head as parents. Compare its tree with the actual
main push, which runs the complete gate on that commit again.

## Work and evidence

The standard Ubuntu 24.04 jobs use three local proof workers each. At most
eight compiler and twelve regression jobs run concurrently. The final
jobs can start independently as soon as their own inputs are complete.

* Readiness verifies the fixed point of the pinned Goosew build and the
  pinned BendTT binary. A one-day artifact contains the resulting tools.
  Every consumer checks out the same sources, recomputes the run, attempt,
  workflow, revision and tree binding, verifies the digest from the producing
  job and checks each tool before use.
* Regression partitions the same functions called by `make test`. It
  requires the entire ordinary Wasm plan, runtime oracles and the additional
  checks on their assigned receipts. The final job verifies exact assignments
  and independently rebuilds the ordinary IR and Wasm. One job runs both
  interface levels and the four source-only writers, replay and negatives.
* Each compiler job uses the hosted memory and region profile. It creates
  fresh proofs and performs full module replay on its own disjoint set.
  Replay audits the archive, extracts again, elaborates again and runs
  BendTT again. The reproduced receipt digests must match the originals.
  Workers transfer only the required files as deduplicated blobs. The final
  job builds its own IR, statistics and Wasm, reconstructs the entire
  inventory and checks both the exact partition and its replay bindings.
  It runs the shared compiler and report checks including cross-shard calls,
  entry, runtime probes, self-build and all five programs in both passes.
  Only then does it generate the manifest and run the coverage, milestones,
  queue, specialization and negative tests.
* Each matrix entry emits a distinct digest through an Actions job output.
  Both final jobs require the exact output and artifact sets for the current
  attempt. Partial reruns cannot borrow any results from earlier attempts.
  If transfer fails, use a fresh full run or the serial reproduction below.

Job outputs and artifacts depend on the workflow code in the proposed
tree. Review changes to that code independently. A run provides no
certification of unproved declarations or of an unreviewed workflow.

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
