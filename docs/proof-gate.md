# Running and reviewing the proof gate

The project requires **Compiler**, **Regression** and **PR verification policy**
before merging a ready PR. Contributors check this manually. GitHub does
not enforce these results on main. Collaborators with write access can
merge manually or push directly without waiting for verification. A push
to main runs the full proof gate unless a PR run already passed it on the
same tree and base. Every night a scheduled run rebuilds the tools and
repeats the whole gate on main without using any cache.

## Draft feedback

Opening, reopening or updating a draft, or converting a PR to draft,
runs **Draft feedback (no proofs)**. It checks the prospective merge
parents, runs the readiness unit tests and generates the two matrices.
It also compares the conditions on every call between planned functions
with [check_calls.py](../tools/check_calls.py), if main has saved a compiler
build for the current pins. Readiness makes the same comparison before any
shard starts. It gives no proof credit. Run it locally in about 12 seconds
with `python3 tools/check_calls.py`, or add names to see only those callers.
It publishes no tools or receipts. **PR verification policy** deliberately
fails on drafts. A successful feedback job cannot authorize a merge.

## Checking a ready PR

1. Marking ready starts a new full run even at the same head SHA. Opening,
   reopening and updating a ready PR also run the full gate. Record the
   newest relevant event and its new run ID. A rerun of an older event is
   insufficient. PR concurrency requests cancellation of superseded runs.
2. Confirm the PR is still open, ready and targeting main. Match the
   policy log's event, base, head and prospective merge to the live PR and
   current main tip. Check the merge parents in base, head order and compare
   the checked tree with the reviewed tree. Review changes to the workflow
   itself independently. The policy sees an event snapshot, not live state.
3. Check the latest attempt of that run. Require actual success for
   Readiness, all compiler, regression and example shards, Compiler,
   Regression and PR verification policy. Only draft feedback should be
   skipped, along with the main-only **Already proven**, and the jobs that
   the policy log's `selection` leaves out after a change of [only tests or
   documents](#a-change-of-only-tests-or-documents). Any other missing,
   skipped, cancelled or failed proof job cannot count.
   Never substitute a job from another run or attempt. The only reuse
   inside a job is the checked base evidence and the identical tool
   verdicts described below.
4. Immediately before merging, recheck the live PR state, latest event,
   revisions and results. If anything changed, stop and require fresh
   evidence. After merging, check the push. **Already proven** either names
   the PR run that tested this exact tree on this base, or all proof jobs
   must succeed on the push. Both PR-only jobs are excluded on main.

## Work and evidence

The standard Ubuntu 24.04 jobs use four local proof workers each. At most 20
jobs run at once, for all runs together. The nightly run has 38 jobs in three
waves:

1. Readiness checks the plan and publishes the tools. It takes no proof
   work, because every other job waits for it.
2. Twelve compiler shards cover the planned functions. Beside them run the
   regression shards that need none of those proofs. Three of them divide the
   partial proofs of examples/agreed.json and examples/reported.json.
   Callers that need the same proof stay together, even when they reach
   it through different full proofs. Each of these jobs checks its own
   calls and proves each dependency once in the same batch.
3. The final Compiler job, and twelve example shards with the runtime checks
   of the planned functions. Each example shard has the functions of one
   compiler shard and can download its verdicts. If a function needs a
   fresh check and its verdict is missing, the example job proves it again.

PRs and pushes prove with the fast servers, so most of a small job would be its
setup, about a minute, and the wait for a free runner. They do the same work
in 18 jobs (`CI_JOBS=few`): three compiler shards, two example shards for each
of them, and five regression jobs that do several shards one after the other
(`JOBS` in [ci_gate.py](../tools/ci_gate.py)). Every shard still publishes its
own result, and the final jobs require all of them. On 2027-01-01 such a run
took 161 machine minutes, 21 of them for setup, instead of 187 and 42. With 8
machines that is 30 minutes.

For partial proofs, [ci_agreed.py](../tools/ci_agreed.py) uses scheduling
hints to put callers of the same full proof together. Only the two partial
plans select roots. The caller and each partial callee stay together, including
calls through a full proof. New callers can put a full proof on several
shards. The dispatch test detects repeated work in the current plans.
Adjust the relevant hints when it does.
Joining groups keeps the most existing hints, breaking ties by shard number.
A group without hints hashes its first leaf in lexical order, or its first
member if there are no leaves. Edits cannot move an unrelated group.

Balance can drift as the plans grow. Review changes to the hints separately.
Count shared full callees once per shard. Compare repeated timings under
similar cache conditions and keep a separate eye on memory reservations.
Successful batches log `case-ns bend proof:NAME NS`. Large scripts and
the short scripts listed in `memory.SEPARATE_KERNEL` can release Bend
before starting BendTT. In that case add `case-ns bendtt proof:NAME NS`
for the separate kernel check, including any retries. Those durations
already contribute to the job's `bendtt` total. The kernel must accept
the saved book before publication. Worker times can overlap and exclude
admission waits and engine tests. Check whole-job wall time before
accepting a scheduling change.

On Linux, `tree-kb proof:NAME` samples Bend and its children together.
`tree-kb bendtt:NAME` measures a separately launched kernel. Use the
larger of the two peaks for the reservation and compare with `peak-kb`
(one process). `over-share-kb` flags a sample above the reservation.
A sample can miss a brief peak.

One partition in [ci_compiler.py](../tools/ci_compiler.py) serves both waves.
It balances two rough costs, of the proofs and of the runtime checks, and
assigns the most expensive functions first. A new function gets the lowest
cost. The costs are only scheduling hints. They fit the jobs of a PR. After it adds many functions, a PR
should read the times in the job logs (`case-ns`) and correct them.
Both final jobs derive their expected assignments from the checked plan.

* Readiness builds the pinned Goosew and BendTT releases concurrently.
  Both the fixed point and kernel checksum must pass before tool
  publication. The verified builds are cached under the compiler revision,
  C compiler, runner image and build scripts. A cached build must match the
  same kernel checksum, compiler version and bootstrap report. GitHub lets
  a PR read caches from main but not from other PRs. Nightly and manually
  started runs always build again. A one-day artifact contains the resulting tools.
  Every consumer checks out the same sources, recomputes the run, attempt,
  workflow, revision and tree binding, verifies the digest from the producing
  job and checks each tool before use.
* Regression partitions the same functions called by `make test`. It
  requires the entire ordinary Wasm plan, runtime oracles and the additional
  checks on their assigned receipts. The final job verifies exact assignments
  and independently rebuilds the ordinary IR and Wasm. One job runs both
  interface levels and the four source-only writers, replay and negatives.
  Up to four independent runtime oracles and four arithmetic checks run
  together, each arithmetic check in its own process and directory. All 49 follow-up
  checks stay ordered after their runtime checks. The row suite checks
  three distinct member folders at a time and joins before the final fixture.
* Each compiler job uses the hosted memory and region profile. It creates
  fresh proofs for its assigned functions that lack matching evidence from
  the verified base, audits them and checks each book once. On a PR or a push
  that uses the [fast servers](#fast-servers). The nightly run also performs
  full module replay: it audits the archive, extracts and searches again, and
  the reproduced receipt digests must match the originals. Its second
  elaboration of a byte-identical book reads the verdict of the first.
  Workers transfer only the required files as deduplicated blobs. The final
  job builds its own IR, statistics and Wasm, reconstructs the entire
  inventory and checks both the exact partition and its replay bindings.
  It runs the shared compiler and report checks including cross-shard calls,
  entry, runtime probes, self-build and all five programs. The nightly run
  makes a second pass over all of it, the replay.
  The self-build overlaps the five ordered programs in separate Node
  processes using the same checked, read-only compiler. After the report
  snapshot, saved-inventory verification overlaps fresh replay extraction.
  Both checks must finish successfully before replay can execute. Only then
  does the job generate the manifest and run the coverage and milestones.
  The queue and specialization tests read those completed files concurrently.
  The checks with changed inputs ([tests/compiler.py](../tests/compiler.py))
  start in three groups, as soon as the source, the assembled members and the
  report are there. The manifest says why each other function can't be read.
  That list depends only on the checked IR, the sources and the reader's
  code, and takes 22 processor minutes. So each compiler shard makes a part of
  it, which is kept beside the verdicts and reused under the same rules. The
  nightly run makes it again.
  Every process must succeed and the receipts must stay fixed.
* After every proof job succeeds on a ready PR, the policy job publishes
  an artifact named for the tested base and tree. On a push to main,
  [ci_proven.py](../tools/ci_proven.py) looks for that name. It accepts only
  a successful run of this workflow for the PR whose merge produced the
  pushed commit. A lookup failure or any mismatch runs the full gate.
  If GitHub has dropped the tool builds saved by main, or the pins are new,
  the push also runs Readiness, which builds and saves them again.
* Each matrix entry emits a distinct digest through an Actions job output.
  Both final jobs require the exact output and artifact sets for the current
  attempt. Partial reruns cannot borrow shard results from earlier attempts.
  If transfer fails, use a fresh full run or the serial reproduction below.

Job outputs and artifacts depend on the workflow code in the proposed
tree. Review changes to that code independently. A run provides no
certification of unproved declarations or of an unreviewed workflow.

## Incremental checks on a ready PR

Readiness compares the proposed merge to its exact base on main. The
[selector](../tools/ci_incremental.py) accepts changes of only tests and
Markdown documents, or of only example data and documents. A change to proof
search, the interpreter, the verifier, the workflow, the files `tests/ci_*`,
or any other shared input runs the whole suite. Pushes, local runs, manual
runs and nightlies never use this selection.

### A change of only tests or documents

[ci_affected.py](../tools/ci_affected.py) finds the checks that can read a
changed file, and only their jobs start. Most tests belong to a few functions,
so such a change often needs one example job. It starts at the functions of
`tests/check.py` that a check calls and follows imports, file names in the
text and, inside `tests/check.py`, the functions that a function names. In
`compiler_runtime` it follows only the branches that the planned function can
take. Everything found in the old or the new tree counts as an input. A change
of a document starts no proof job.

This needs a successful run on the exact base, as below. Without one, everything
runs. The selection is in the summary of Readiness, in the policy log and in
the results of the jobs, whose final checks require exactly the selected work.

Some files of `tests/` belong to no check of CI. A change of them starts no
job. But a changed part of `tests/check.py` that the search finds for no check
runs everything.

A test could name a file in a way that the search misses. So each
shard looks at which files of `tests/` were read while it ran, and fails if the
search finds one of them for none of the shard's checks. Then write the file's
name in full in the test that uses it. This comparison is per shard. It misses a
file that the search finds only for another function of the same shard. The
nightly run is the last check. New files and new functions need no list.

### A change of only example data

For each entry in `examples/compiler.json`, Readiness compares the complete
request, its contracts and the entire proof file or directory. A shared
directory change therefore checks every member of that family. The existing
call-condition check supplies the caller graph, including nested calls and
specialization origins. New or changed functions and all transitive callers
need fresh work. Removing a planned function disables reuse and the usual
coverage check still rejects lost coverage.

A result must come from a successful Proof gate on the exact base commit
or the successful PR that produced that tree on its first parent. A push
that skipped its Compiler job cannot supply results. Each job downloads
only its corresponding artifact from that run and attempt. It checks the
base tree, plan, shard, and verified tool and source digests. Missing,
expired or incompatible evidence costs a fresh check. Transfer artifacts
last one day. When an entire shard appears unchanged and its artifact
arrives, the job omits the large verdict cache download. A subsequent
miss still requires a fresh check. The first run of this workflow change
checks everything.

* The compiler shard copies only the unchanged members' checked blobs and
  replay digests. It proves the rest. The final Compiler job
  still extracts every member, checks the combined inventory against the
  fresh compiler, verifies cross-function calls, and runs self-build,
  program, coverage and rejection checks.
* The example shard requires an unchanged function's runtime and all its
  mutation checks together. The final Regression job still checks the
  complete assignment against a fresh compilation. The ten other
  regression shards run in full.

The nightly run has other shards than a PR. After a base that only the nightly
run checked, a shard finds the results of some of its functions and checks the
others.

Every shard emits a new result bound to this run and attempt. The job
summary reports the number reused and checked. A failed fresh check
fails the job. The nightly run independently rebuilds everything.

## Fast servers

Official Bend starts again for each function, translates the shared files
again and repeats most of the comparisons that BendTT makes afterwards. BendTT
follows every occurrence of a term by itself. On PRs, pushes and in the local
gate, [ci_fast.py](../tools/ci_fast.py) therefore gives new proofs to two
programs that stay up:

* Bend itself with [bend.patch](../tools/fast/bend.patch). It keeps the shared
  files between proofs and leaves out three comparisons that the checker of
  the finished book makes again. The build pins the program before and after
  the patch. The official Bend writes the same book byte for byte.
* [checker.cpp](../tools/fast/checker.cpp), which follows the rules of
  `bendtt.lean`. It keeps equal terms once, so it does the same work on them
  once, and it doesn't check an unchanged definition again.

They can only confirm a proof. (Tests that break a proof on purpose also take
the checker's refusal, through `ci_fast.refusal`. At night BendTT refuses
them.) If they refuse, crash, take too long or get a
request with an unusual setting, the official tools decide, and every refusal
shown is theirs. A mistake in `checker.cpp` could let a wrong proof onto main
until the next night. **The nightly run takes no verdict from these programs.**
Bend and BendTT check every proof there, and a failure opens an issue. The
fast checker has no budget of steps, so a true proof that BendTT can't finish
also shows up only at night.

The same goes for a comparison that the official Bend can't finish, since the
patch leaves it out. Two causes are known. Bend follows every use of a
definition again, so results that hold earlier results cost a multiple for
each step; [proof_sharing.py](../proof_sharing.py) binds each one to a variable
instead. And it writes out `2^63` in successors when two spellings of a term
with such a limit differ; state the step for a variable and use it at the
value. Try a new proof with many calls, or one written by hand, once with the
official programs.

Their verdicts have keys of their own, which also cover the sources of both
programs. Nothing that looks for an official verdict can read them.
[tests/ci_fast.py](../tests/ci_fast.py) compares them with the official tools:
good and bad books for each rule, 600 randomly changed books, a changed shared
file and mistakes in a source. `CHANGED_BOOKS=20000` tries more. Run it after a
change of either program or a new Bend, together with
`python3 tools/local_gate.py --official` on a few shards.

## Reused verdicts

PR runs and pushes to main reuse a Bend or BendTT verdict when all of its
inputs are byte-identical to an earlier check. This also applies to work
selected for fresh verification above.
**The nightly run on main reads no verdicts of earlier runs** and checks every
proof from scratch, once: its replay and its example shards use the verdicts
that its own compiler shards just made for byte-identical inputs. Start the
workflow by hand on main for the same full check.

[ci_memo.py](../tools/ci_memo.py) puts launchers in front of the verified
tools. A key covers the arguments, both tool binaries, the Bend library,
stack settings, the entry file, all transitive local imports and the names
of the Bend files beside them. A kernel key covers the kernel and the exact
book. Foreign imports, packages, missing files and other commands always
run, as does anything reached through a symbolic link or outside the entry
directory. A rejection is recorded only with a specific failing goal.
Crashes, kills, stack overflows and unknown failures are never recorded. A
failed job keeps only its successful verdicts. Each record is sealed with
its own key and exit code.

Records from main are readable by all branches. A PR's own records are
visible only to that PR until it merges. The example shards also read the
records that the compiler shards of the same run just made. Then main adds the records that
the PR run which proved its tree made or used. Some may come from an earlier
push to the same PR with the same workflow and launcher. The compiler shards,
the example shards and the other regression jobs each have a store of their
own, and a job downloads only its own. A store keeps the records used last, up
to a limit somewhat above what one full run needs (`GROUPS` in `ci_memo.py`).
The nightly records replace the stores. An example shard gets the records that
its compiler shard read from main through an artifact of the same run.
Changing `ci_memo.py` starts empty stores. Receipts name the launcher's
digest, which pins the real tools, so hosted and local tool digests differ.
A wrong record could last until the next successful nightly run. Treat a
nightly failure as a failure on main. If the nightly rejects a proof that
main accepted, first repair the fast server that accepted it, which also
drops its verdicts. If an official record was wrong, change `ci_memo.py` or
delete the `memo-main` caches.

## Local gate

`python3 tools/local_gate.py` runs this complete gate without GitHub. It
uses the same shards and final checks through `tools/ci_gate.py`, on a
private checkout of the current commit, then prints a summary with the
tested tree for the PR. Merge main first, since the result counts only for
that exact tree on that base. `--quick` stops after the checks without proofs.

The private checkout shares `build/releases` with the checkout that starts
the gate. The extractor build verifies the pinned archives on every run
and builds a new executable in the private checkout. A previous local
extractor build can therefore supply both downloads offline. If an archive
fails its checksum, remove that archive and run again to download it.

The quick gate checks no proofs, so it can't see that a change of the proof
search breaks an older one. After such a change, or any other that reaches
the files of a proof, also compare with a commit whose proofs all passed:

    python3 tools/generated_proofs.py --out old.json                             in a checkout of that commit
    python3 tools/generated_proofs.py --out new.json --base old.json --check     here

A change that should only add functions can be compared in a minute first:

    python3 tools/compare_targets.py ../main

This lists the planned functions whose decoded code, plan, inputs or records in
the replay check differ from
those in the other checkout. It proves nothing, and it doesn't see changes
of the machine or of the proof search.

The second command proves every function whose files differ and runs its
engine test. What Bend reads for a proof search is kept in `build/exports`,
so searching again is much faster while `src/` and the function stay the same.

Other machines can run the same command with `--join`. Each takes the next
shard that nobody has claimed. The example shards come last, because they
prove the functions of the compiler shards again with byte-identical inputs
and then only look up those verdicts. Each worker renews its claim every
15 minutes while it runs a shard and publishes the result. If the worker
disappears, another machine can take the shard 45 minutes after the last
renewal. Workers check the digest of each result in chunks when polling.
The first machine waits for all shards and checks the digest again on the
exact bytes it unpacks for the final checks. `--status`
lists the shards, and `--shards NAME` repeats a failed one.

Workers write results and failure logs to temporary files before renaming
them into place. If a machine cannot publish either file, it releases the
claim and leaves that shard out of its queue for the rest of the run.
With `--stop` it takes no more shards. After fixing the storage problem,
use `--shards NAME` to retry. A missing result still prevents the gate
from passing.

New proofs go to the [fast servers](#fast-servers). `--official` gives them
to Bend and BendTT instead, and `--fresh` looks up nothing from earlier gates.

It looks up verdicts under the rules above, from a folder that several
authors can share (`GOOXEDO_GATE`). Each stage adds one pack there, named
by its digest. A seal detects damage. It can't detect a forged record, so
only trusted authors may write to the folder. The nightly run doesn't read it.

A PR that merged on a local run gets its first full check without reuse at
night. If that fails, the workflow opens the issue **The nightly proof run on
main failed**, and closes it after the next pass. Fix that before other work.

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
