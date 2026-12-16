# Compiler verification implementation plan

**Goal** — Replay source and optimized Wasm proofs for every implemented
top-level function in the pinned Goose selfhost tree, then check every
captured call against its callee's proof. Publish the exact laws, entry
conditions and [remaining assumptions](trust.md) with the result.

The [baseline](manifest.md#unverified-functions-by-category) is **215 of
2,803** bodies. Of the 215, 81 have source entry conditions. The
[2,588 missing functions](backlog.csv) are grouped by their original first
failure. Of these, 395 first fail in another function. They are already
included in the 2,588. Keep this snapshot fixed throughout the plan.

## Milestones and acceptance criteria

These are proposed minimums for the pinned inventory. Each milestone
retains every previously accepted proof. The counts are cumulative.
A new diagnostic, successful projection or standalone frontend lemma
earns zero body credit. Each milestone also needs its tests below.

| Milestone | What must replay | Minimum total |
|---|---|---:|
| M0 — Reproduce baseline | The original 215 functions | 215 |
| M1 — Append and return an index | `new_node`, `parse_node`, `life_new_set`, `cg_local` | 219 |
| M2 — Signed slice loads | `life_fn_owned_by`, `life_par_dec_root` | 221 |
| M3 — Parser calls | `parse_word`, `parse_ahead`, `parse_from`, `parse_coro` | 225 |
| M4 — Multiple objects | `cg_record`, `add_type`, `check_list_push`, `parse_link` | 229 |
| M5 — Table traversal and writes | `check_place_root`, `append_child` | 231 |
| M6 — Arithmetic and writers | `wc_load`, `wc_store`, `wa_op`, `cg_ws_pack_hflags` | 235 |
| M7 — Recursive layouts | `cc_size_class`, `cc_frame_size` | 237 |
| M8 — Expand coverage | All 563 baseline functions with zero unverified named direct callees, plus earlier milestones | 783 |
| M9a / M9b / M9c — Expand each category | At least 25% / 50% / 75% of each original category | 930 / 1,517 / 2,160 |
| M9 — Complete body inventory | 100% in all nine categories, zero missing roots | 2,803 |
| M10 — Check calls and reproduce | Complete batch, checked call obligations and clean replay | 2,803 |

M1–M7 are reusable proof rules tested on 22 named functions. Seventeen
also belong to M8, so M8 adds at least 546 more. Start applying each
rule to its broader group as soon as its pilots pass. M9 thresholds
round up **within each category** and retain the M8 set. For example,
M9a requires 151 of the 602 writable-record cases and 103 of the 411
type cases. Passing the total alone is insufficient.

## Run the acceptance checks

Use the [pinned compiler and standard library](platform.md) and
[local toolchain](../README.md#prove-a-standard-library-function).
Keep the compiler path fixed between measurements because the checked
IR includes paths. From the repository root, run the following for M0.

```sh
set -eu
mkdir -p build/milestones
export GOOXEDO_JOBS=8
make compiler > build/milestones/M0.log
receipt=$(tail -n 1 build/milestones/M0.log)
python3 tools/manifest.py "$receipt" --replay full > build/milestones/M0.json
python3 tools/milestones.py build/milestones/M0.json --through M0
```

For each subsequent milestone change the two stage names below. Supply
the last accepted full report, including coverage gained beyond the
minimum. Keep the compiler log, receipt directory and both reports.

```sh
set -eu
stage=M1
previous=M0
make test
make compiler > "build/milestones/$stage.log"
receipt=$(tail -n 1 "build/milestones/$stage.log")
python3 tools/manifest.py "$receipt" --replay full > "build/milestones/$stage.json"
python3 tools/milestones.py "build/milestones/$stage.json" \
  --through "$stage" --previous "build/milestones/$previous.json"
```

[The coverage checker](../tools/milestones.py) reads generated reports.
It rejects a changed declaration inventory, incomplete replay evidence
for counted bodies, missing required functions and losses from the
previous report. It reports progress against the original categories
even if a function's first error changes. The manifest command performs
the actual proof replay. The coverage checker cannot authenticate an
edited report, evaluate the strength of a law or run the tests below.

For every new rule, add the Goose fixture, Bend law, optimized Wasm check
and negative cases to [the regression suite](../tests/check.py). Test a
valid but semantically different source or Wasm body against the original
law. Require rejection for the intended reason after rebuilding the
fixture. A stale digest or malformed module does not test the law. Review
new or changed entry conditions, check that each admits intended inputs,
and document any excluded paths. A proof with an impossible precondition
fails acceptance. Run `make interfaces` when changing shared frontend checks.

## Implementation and tests

### M1 — First delivery

**All four roots now reach Wasm proof generation.** The
[extractor](../src/lower.goose) and independent [IR capture](../trusted/capture.py)
both model one push to the table whose length was saved. The result pairs
the saved index (plus the parameter count in `cg_local`) with the updated
table. [Source checking](../trusted/syntax.py) checks explicit arguments
at the call site and omitted defaults against the original struct, even
when it lives in a different file. This rule covers root functions only.
Calls to these helpers still need to propagate the table change.

Run `make m1-test` to replay the captured rows, compare the four
[models](../tests/row_push.bend) with the independent interpreter and
check that successful exact executions agree with wrapping arithmetic.
[The append laws](../src/RowPush.bend) cover the saved index, length,
inserted row and unchanged prefix. The tests reject wrong receivers,
returns, field bindings and defaults. The [Wasm tests](../tests/row_push.mjs)
exercise both node helpers with reserved storage, exhaustion and stack
growth. Array relocation remains untested.

Run `make m1-goals` to generate four unchecked drafts. Automatic
`Safety.total` still leaves a fault branch for the two node helpers
(checked narrowing) and `cg_local` (index addition). A source-only
`--auto --library` proof of `life_new_set` replays, but `--auto --wasm -O2`
stops at `Target.execution`. None of the four counts toward M1 yet.

1. **Vertical slice, 217 bodies.** Prove the node casts safe on admitted
   inputs. Connect the optimized stores and growth path to the logical
   update in [Wasm semantics](../src/Wasm.bend). Add laws and both
   node functions to [the compiler plan](../examples/compiler.json).
2. **Generalize, 219 bodies.** Apply the Wasm proof to the default record
   in `life_new_set` and scalar append in `cg_local`. Prove the index
   addition safe. The existing [byte append check](../trusted/append.py)
   has a narrower signature and cannot establish these body proofs.
3. **Acceptance.** Exercise empty, non-empty with spare capacity, forced
   growth and exhausted storage. On success prove length increases by
   one, the old prefix is unchanged, the last element has the expected
   fields and the result is the old length plus the specified offset.
   Prove the failure behavior or explicitly prove and enforce the
   capacity requirement at callers. Reject returning the new length,
   storing in the previous slot and swapping the node fields.

**Why first** — Medium estimated effort. The two node helpers share the
same body and 21 other functions stop inside them. Recheck those 23
functions after step 1 and all 33 affected by the four helpers after
step 2. Record how many replay and the next failure for each survivor.
Only four new proofs are required at M1.

### M2–M3 — Read paths and parser composition

- **M2.** Extend [slice semantics](../src/Slices.bend) and the captured
  type and load rules for read-only i32 and i64 slices. Check negative
  indices, empty input, index zero, the last element and one past the
  end. Exercise negative i32 values and i64 values above 32 bits. Reject
  zero extension of a signed load, a wrong stride and an omitted guard.
  Recheck all 68 typed-slice cases, beginning with the 22 with no
  unverified named direct callees.
- **M3.** Permit a mutable reference to be borrowed read-only for a
  compatible call. Carry literal bytes and length through Wasm data
  references. Check the default argument of `parse_ahead` against its
  explicit form. Exercise EOF, a matching keyword with the wrong next
  token, and valid `from` and `coro` forms. Reject the reverse borrow,
  a changed literal byte, a changed default and an off-by-one length.
  In a projection experiment, relaxing the borrow alone let only one of
  45 reference mismatches pass. Retest the full group after composition.

### M4–M5 — Shared mutable state

**High estimated effort, largest opportunity.** Record and reference
categories account for 960 first failures. An [earlier experiment](manifest.md#writable-records)
tried each writable destination and passed **0 of 450** cases. With the
first destination, 317 next failed on void actions and 63 on table reads.

- **M4.** First support local bindings and reading a table row across a
  disjoint scalar write. Extend [record updates](../trusted/updates.py)
  and [Bend updates](../src/Update.bend) to track object identity, live
  borrows and changed fields through calls and branch joins. Include
  records by value. Check event recording both enabled and disabled,
  empty and non-empty lists, and the negative-node early return.
  Prove unrelated objects unchanged. Reject unproved aliasing, a write
  through a read-only borrow and an update to the wrong row.
- **M5.** Extend [table proofs](../src/Tables.bend) with a loop invariant,
  a bound or decreasing measure, and a description of permitted writes.
  Check empty, single-node and multi-node traversals, early exits and
  appending a chain. Reject a cyclic witness without a termination
  argument, a dangling next index and an unrelated field write.
  Recheck the 450 cases after both steps and separate new proofs from
  functions that merely advanced to a later failure.

### M6–M7 — Code generation and recursion

- **M6.** Generalize offset multiplication, shifts, branch joins and
  writer calls. Check Wasm32 word offsets 0, 1 and the largest admitted
  value, plus the first excluded value. Prove emitted opcode, alignment,
  offset bytes and preserved prefix. Test flag counters 0, 1, 2 and 3
  for saturation. Reject a doubled stride, wrong opcode and shifted bit.
- **M7.** Add recursive summaries and a decreasing measure over the type
  graph. Relate memo hits to fresh computation, including the encoded
  cache value and preserved entries. Exercise a scalar, a nested record,
  padding, a shared subtype and a repeated lookup. Reject a stale memo
  witness and a recursive edge without a decrease. Recheck the 25 other
  functions blocked in `cc_size_class` and 15 in `cc_frame_size`.
  These helpers depend on the update, traversal and arithmetic rules.

## M8–M10 — Scale and close the inventory

For M8, filter the CSV by `unverified_direct_callees == 0`. These
functions can still use builtins or unsupported operations. For M9,
group unresolved rows by the latest failure and blocking function.
Within a category start with the helper blocking the most other bodies.
Add the smallest reusable rule and its negative tests, then rerun the
affected callers. Report newly replayed roots, lost roots, changed entry
conditions and unresolved calls after each batch. If a batch adds zero
proofs, inspect the next failures before extending the rule again.

Start M10 work during M3. The baseline has three captured calls from
`same_name` and `token_is` to `same_bytes` at roots 743568 and 743643.
The verified declaration is root 18601. Establish a checked relation
between each generated body and the declaration or verify it separately.
Matching just the name or source line is insufficient. Test this first
on a small complete module. Reject one altered specialization, one
omitted function, one duplicate root and a mismatched call condition.

At M10 run the complete proof plan in a clean checkout.

```sh
set -eu
src=../goose-to-wasm/selfhost
mkdir -p build/milestones
./gooxedo batch "$src/main.goose" examples/compiler.json --coverage "$src" \
  --complete --check-calls --wasm -O2 > build/milestones/M10.log
receipt=$(tail -n 1 build/milestones/M10.log)
./gooxedo replay "$receipt" --require-current --check-calls
python3 tools/manifest.py "$receipt" --replay full > build/milestones/M10.json
python3 tools/milestones.py build/milestones/M10.json --through M9
```

Require **2,803 source proofs, 2,803 Wasm proofs, 2,803 full replays,
zero missing declarations and zero unresolved captured calls**.
Check the call report against [module checking](../trusted/modulecheck.py)
and list any entry assumptions for outside callers. Repeat from a
second clean checkout with the same compiler path and compare the
inventory, replayed roots and Wasm digest. Publish those results with
the toolchain revision and trust assumptions.

This establishes the selected function laws and their checked call
conditions for the pinned Wasm32 build. A theorem that the compiler
preserves the meaning of every possible Goose program would require a
separate specification and proof of the compiler passes.
