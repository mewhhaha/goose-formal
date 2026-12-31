# Trying unplanned compiler functions

[Issue #404](https://github.com/mewhhaha/goose-formal/issues/404) lists
111 functions outside both plans. The [report](proof-search.csv) records
the first obstacle in a **default** automatic proof of totality and Wasm
agreement at `-O2`. No entry conditions, named callees, partial proofs or
assumed calls were supplied. A function may need other options even to
reach the search. These attempts add no compiler coverage.

## Observations on 2026-12-26

This run used Gooxedo `ea5279a`, goose-to-wasm `2ac9298`, the wtime
extractor and Bend 2.0.41. The four-second survey ran in three groups
on a shared machine. Four timeouts were retried with a two-minute
limit. The report keeps the longer attempt for those functions.
The `limit_seconds` column records the time budget.

**26 functions had a specific diagnostic.** Seventeen stopped before
proof search and nine returned errors before a proof script was written.
The other 85 timed out, so the cause remains open. None of these runs
produced a receipt.

* `parse_deprecated` and `parse_function_start` both hit a loop limit
  that depends on a slice outside the query's inputs.
* `source_embed_literal` and `cg_heap_type_can_grow` both need a condition
  on the rows visited by a recursive query.
* `cg_copy_frame_prefix` and `cc_channel_target` need a loop rule for
  a callee. The search expected a read-only query with no other kind of loop.
* `cc_raw_array` and `cc_run_bind` call a function that appends a slice
  of unknown length.
* Six captures end at `diagnose`, including `validation_value_type`,
  `validation_thread_call_target` and `region_sum` in addition to the
  three listed in the issue.
* With more time, `life_walk_set_has` stopped at `answers_start` on
  a branch where the table is nonempty and the initial masked slot
  has its high bit set. `cg_data_slot` stopped at the same goal on a
  branch where the signed subtraction of one from the slot count
  fails its safety test. This attempt did not reach a reported overflow
  in the hash constant. The search did not establish that either branch
  is reachable.
* `ws_life_clear` and `watch_chk_end_build` both hit the two-minute
  limit before writing either proof script. This run cannot attribute
  those timeouts to proof size.

## Following up on the byte-table probes

The [compiler plan](../examples/compiler.json) now supplies entry conditions
for [`cg_signature_slot`](../examples/loops/cg_signature_slot.json) and
[`cg_data_slot`](../examples/loops/cg_data_slot.json). The conditions
start at the masked FNV-1a hash, bound each table lookup and byte range,
and require the probe sequence to reach an empty slot. A matching row
can stop the function earlier. Callers still have to establish these
conditions.

With the bounds in place, conversion of the initial hash loop exposed
a second problem. Its empty-input branch widens the u32 offset basis
`2166136261` to an i64. Comparing two evaluations can expand that value
in unary before the input length is known. The model now keeps the
seven-bit groups of the initializer behind a case split on the length.
Both cases return the original groups. The generated proofs check that
the source tree, condition and emitted instructions are unchanged in
both cases before applying loop induction.

## Clearing module tables

The [compiler plan](../examples/compiler.json) includes `ws_life_clear`,
`watch_chk_end_build`, `watch_chk_save_replay_marks` and
`life_isl_watch_clear` with no entry conditions. The first two procedures
clear 32 and 37 tables respectively. Saving replay marks clears three
slot lists and records 22 table lengths before the next build.

The [search](../proof_paths.py) proves the source record one statement
at a time. It uses [Refine.returned](../src/Refine.bend) to carry that
successful result to every modulus. The Wasm proof follows the execution
plan between clears and names the record shared by addresses into its
fields. The kernel checks the initial state, each section, and their
composition against the original instructions.

The lifetime watcher and its two helpers clear 31 tables and reset
eight scalars. The proof follows each source call in its own local
environment. Wasm inlines the fingerprint reset and still calls
`life_isl_clear_dec_tables` with no stack arguments. The module record
represents variables in memory. The [audit](../trusted/kernel.py)
checks each call's argument count against its Wasm signature.
The proof splits that callee into sections too, checks its borrowed
fields and returns the updated tables to the caller.

The [controls](../tests/record_writers.py) redirect a scalar and a table
to other variables of the same type. They also change the pending-function
sentinel and two replay marks, and remove the decision table call. Each
changed body must disagree with the [memory checks](../tests/step_writers.mjs)
and fail the proof that connects the sections to the quoted code.

## Run the search

Use the [pinned tools](../GUIDE.md#prove-a-standard-library-function)
and a fresh output directory. Set `SELFHOST` if the compiler isn't next to
this repository. The tool uses one proof worker at a time and requires
POSIX process groups and Python's `fork` support.

```sh
mkdir -p build
python3 tools/try_proofs.py docs/proof-search.csv --out build/search --seconds 4 \
  --isolate cc_emit_simple_while_leaf --isolate cc_param \
  --isolate cc_split_finish_u48 --isolate cc_split_source_path 2>build/search-errors.log
python3 tools/try_proofs.py docs/proof-search.csv --out build/longer \
  --only life_walk_set_has --only cg_data_slot \
  --only ws_life_clear --only watch_chk_end_build --seconds 120
```

Only `function` and `module` are read from the CSV. Use one row per name
and paths relative to `SELFHOST`. The process exits with status 1 if any
request lacks a receipt. It flushes each result to `report.csv` in input
order. Keep stderr for extractor diagnostics. For each verification
attempt see `FUNCTION/log` and the generated files in
`FUNCTION/function-ROOT/`. The report shows only the first line
of each reason, up to 240 characters.

The time limit (default 120 seconds) starts **after extraction** and
includes proof generation, elaboration, kernel checking and auditing.
Four seconds is a short diagnostic run. A timeout can happen before
the verifier has even written a candidate, and says nothing about whether
the theorem holds. Try a longer limit on the functions of interest.

| Status | Observation |
| --- | --- |
| `preflight` | Python capture, Wasm decoding or a separate Goose extractor check failed, or the capture ends at an unproved call. This function did not reach proof search. |
| `extract` | The ordinary extraction failed for this request alone. |
| `search` | The verifier reported an error before writing a proof script. |
| `check` | The verifier reported an error after writing a proof script. See the log for the exact stage and diagnostic. |
| `timeout` | The time limit expired. The result is inconclusive. |
| `error` | The worker exited unexpectedly or left no result. |
| `receipt` | The ordinary verifier returned successfully and left a receipt. Review and replay it before proposing a plan change. |

To avoid recompiling the entire compiler once per refusal, a multi-row
run first screens the requests with the Python capture and Wasm decoder.
It then runs ordinary extraction on the remaining requests, splitting
a failed group until the rejected members are isolated. Use `--isolate`
to try the Goose extractor separately on a suspected failure before
batching. Every survivor still goes through ordinary extraction. A single
request without `--isolate` goes directly to ordinary extraction.

The `bytes` column sums `PROOF.bend` and `BACKEND.bend` as left on disk.
A zero means no script bytes were observed. The `large` flag uses
[Gooxedo's threshold](../gooxedo) for running Bend and BendTT separately.
It measures generated text only. It cannot diagnose an out-of-memory
failure or measure the size of the elaborated proof.

## The walk-set probe

The [entry condition](../examples/loops/life_walk_set_has.json) for
`life_walk_set_has` returns immediately for an empty table. Otherwise
it checks the three i32 conversions and follows the masked probe until
the generation changes or the pair matches. A full table can cycle.
Even a non-full table can cycle if masking skips an empty slot. The
condition must reach its answer within the loop budget.

The proof search shares repeated products of the two unsigned hash
constants. It also checks the guard with the loop abstracted, then
connects the loop to its actual body. This keeps the kernel from
recomputing the hash in every branch of the entry proof. The
[boundary tests](../tests/walk_set.py) evaluate the checked entry and
the source on the same inputs, including cycles, wraparound and both
sides of the signed conversion range.

## Removing a checker effect

The [removal condition](../examples/loops/check_effect_remove.json)
checks the three inputs to the key, the length of the table and the
probe itself. The first empty slot leaves the record unchanged. At
the first matching nonzero key, the compiler writes the tombstone
`15` and invalidates both cached function identifiers. The
[tests](../tests/effect_remove.py) include a probe that skips an
empty slot and cycles.

For a single probe loop, the proof can relate the compiled hash
prefix to the first step of the induction while the number of rounds
is still a variable. It then applies that result at the actual bound.
This avoids unfolding the first probe while comparing the two hashes.

### Scanning a stack backwards

[lin_real_fn](../examples/loops/lin_real_fn.json) starts at
`checking_count - 1`. On an empty stack this is already negative. A
proof that assumes a nonnegative starting index would lose the ordinary
empty-stack case. When proof search cannot relate that index to the
remaining rounds at entry, it tries the scan again without the countdown
invariant. The generated proof must then justify the subtraction in the
initial state and in every round that continues.

For the separate proof that the entry condition can hold, search first
tries one row with a matching tag. Starting that proof with an empty
stack can make the checker expand the 64-bit value of `0 - 1` in
every comparison. The totality proof still quantifies over all inputs
that meet the condition, including empty stacks.

The entry check only visits rows up to the first matching function. It
checks the fallback index if the search reaches it. The caller
[lin_in_trusted](../examples/loops/lin_in_trusted.json) proves the same
entry condition for its call and checks the flag of the selected node.
[Regression cases](../tests/stack_scan.py) distinguish out-of-range rows
that the scan visits from rows that it skips.

## Looking up a module symbol

The [condition for `life_mod_map_get`](../examples/loops/life_mod_map_get.json)
requires a nonempty key table whose length fits a signed word and a
symbol that fits i32. The compiler initializes the three arrays with
256 entries and doubles them together. The proof follows the individual
reads, so it can also handle arrays with different lengths.

Every probe reads a generation. A stale generation returns −1 without
reading the key or the value. Only a matching key needs a value slot.
The [tests](../tests/module_map.py) check these cases, signed results
and probes that wrap around. A cycle exhausts the loop budget and does
not satisfy the condition.
