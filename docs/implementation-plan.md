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

The [current coverage plan](coverage-plan.md) started at 229 replays.
[Full replay at 402](manifest.md#reverse-lifetime-marks)
retained the previous 400 proofs and passed all gates through M6.
M7 includes a conditional proof of the recursive size-class body and
separate proofs of the [cache writes](trust.md#editing-a-column-without-appending).
The [fresh law](contracts.md#when-a-size-cache-can-be-trusted) covers
sound caches. The frame-size body remains open.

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
[local toolchain](../GUIDE.md#prove-a-standard-library-function).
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

The [compiler plan](../examples/compiler.json) now checks the four
[append proofs](../examples/row_push) against optimized Wasm. Each law
specifies the returned index and the entire updated table. Both the
[extractor](../src/lower.goose) and independent [IR capture](../trusted/capture.py)
require the push to use the table whose length was saved. [Source checking](../trusted/syntax.py)
checks explicit arguments at the call site and omitted defaults against
the original struct, including declarations from another file.

| Bodies | Source precondition | Result and appended row |
|---|---|---|
| `new_node`, `parse_node` | Both arguments fit signed i32 | Old length and a 64-byte node with the two narrowed fields and all defaults |
| `life_new_set` | None | Old length and a 37-byte packed set with all defaults |
| `cg_local` | Parameter count plus old length fits signed i64 | That sum and the 8-byte type argument |

Each conditional proof includes a concrete admissible input. All four
Wasm success proofs assume [one reserved row](trust.md#saved-indices-and-table-updates).
The [machine](../src/Wasm.bend) runs the quoted instructions, checks
the stores against the column layout and observes the index, updated
length, arena cursor and table contents. [The append laws](../src/RowPush.bend)
establish the saved index, length increase, last row and unchanged prefix.

Run `make m1-test` for the four helpers, ten wrappers and packed example.
`make m1-goals` generates drafts for the helpers and `operation_ident`.

- Replay the independent projection, check arithmetic preservation and
  reject incorrect receivers, returns, field bindings and defaults.
- Vary the [available bytes](../tests/row_capacity.bend) while keeping
  every source input symbolic. Check that the modeled execution faults
  for every reservation below the required size and agrees with the
  certified run at exactly that size.
- [Run the real Wasm](../tests/row_push.mjs) on empty and populated tables
  with no space, one byte too little, exactly enough and extra space.
  Force stack memory growth for the three helpers with scratch frames
  and all ten wrappers.
  Check the exhaustion message and surrounding memory. Table relocation
  is outside this profile.
- Reject returning the new length, copying over the previous slot and
  swapping node fields. Re-encode changed instructions and require the
  execution theorem to fail. Seven mutations of the compiler wrappers
  vary the index, stride, alignment, width, row bounds, destination field
  and stored value. Three more make `operation_member` link to itself,
  return the second index or change the identifier kind. Four more
  change the nested type argument, synthetic flag, right link or key
  token in the other `new_node` wrappers. The parser tests shift a scratch
  row, copy the wrong slot, change the name kind, link the last node
  to itself and return the middle index. Two mutations change the store
  offsets in the packed example.
- Keep the parser instructions fixed and change a byte before, inside
  and after the [encoding split](wasm.md). Each change must fail the
  corresponding encoding proof.

The [standalone example](../examples/row_push/packed/items.goose)
appends a 24-byte row and writes a key and a value. The optimized
code multiplies the index by 24 and encodes offsets 12 and 4 in the
stores. The [law](../examples/row_push/packed/LAWS.bend) also covers
the three untouched fields. This example is outside the compiler count.

```sh
dir=examples/row_push/packed
./gooxedo verify "$dir/items.goose" revise_item "$dir" \
  --contracts "$dir/conditions.json" --wasm -O2
```

### M1 callers

The original 33 failures inside the four helpers include the four
helpers themselves. Run `make m1-callers` to select the other 29 from
[the original inventory](backlog.csv), report each remaining failure,
and check every caller that passes projection. The [test](../tests/row_callers.py)
checks source syntax and replays the archived IR rows before asking Bend
to prove translation and preservation of successful arithmetic.

| Original blocker | Callers | Translation and preservation | Full source and Wasm proof |
|---|---:|---:|---:|
| `new_node` | 17 | 11 | 11 |
| `parse_node` | 4 | 1 | 1 |
| `life_new_set` | 6 | 0 | 0 |
| `cg_local` | 2 | 2 | 2 |
| **Total** | **29** | **14** | **14** |

The six single-row [wrapper proofs](../examples/row_push) check the call to
`new_node` and establish the saved index, the original prefix and all
14 columns of the final row. Tokens and values narrowed to i32 must fit
signed i32. The wrapper and callee share one 64-byte scratch reservation.
The [field update lemmas](../src/NodeWrites.bend) apply the writes in
program order, including repeated use of the same saved index.

| Wrapper | Fields changed after `new_node` |
|---|---|
| [operation_ident](../examples/row_push/ident) | None |
| [operation_integer](../examples/row_push/integer) | The i64 literal |
| [operation_bool](../examples/row_push/bool) | Set the literal to one for true, retain zero for false |
| [operation_type](../examples/row_push/type) | The i32 type ID |
| [operation_binary](../examples/row_push/binary) | Left and right links, then the operator |
| [coro_ident](../examples/row_push/coro) | Symbol, auxiliary flag and token payload |

Four wrappers append multiple rows. For an original length `n`, the
three `new_node` wrappers return `n`. The parser returns `n + 2`. The
[link proofs](../src/NodeLinks.bend) track the length at each call.
Each proof preserves the original rows and checks every column of the
appended rows and the conditions at nested calls.

| Wrapper | Appended rows and links | Inputs and indices that must fit signed i32 | Table space |
|---|---|---|---:|
| [operation_member](../examples/row_push/member) | Member with left link to the identifier at `n + 1` | Both tokens and `n + 1` | 128 bytes |
| [check_expansion_fixed](../examples/row_push/expansion) | Synthetic cast with left link `value` and right link to the type node at `n + 1` | `token`, `type_id`, `value` and `n + 1` | 128 bytes |
| [operation_index](../examples/row_push/index) | Synthetic index with left and right links to the base and key identifiers at `n + 1` and `n + 2` | Both tokens, `n + 1` and `n + 2` | 192 bytes |

The three wrappers above reuse one 64-byte scratch frame.
[`parse_coro_state_field`](../examples/row_push/state_field) inlines
three `parse_node` calls. It uses a 192-byte scratch frame and needs 192
contiguous bytes of free table space. The name at `n` stores `frame_tok`
as both token and integer and sets `aux` to one. The members at `n + 1`
and `n + 2` store `coro_tok` and `field_tok` and link to their respective
predecessors. Those three tokens and the stored indices `n` and `n + 1`
must fit signed i32. The unused `base_tok` and the i64 result need no
such condition.

The [capacity checks](../tests/row_push.py) cover every byte count below
the required reservation. The [runtime
tests](../tests/row_push.mjs) also check the memory left behind if a
later push aborts. For example, when two rows fit in `operation_index`,
the index already has its flag and left link, and its right link is
still unset.

Two operand constructors compose the type walk with these appends.
They follow type references, require a valid terminal type, and
return the old node length `n` with the complete updated table.
The [source and call proofs](../src/OperandSafety.bend) check the
conditions of the selected constructors. The [Wasm proof](../src/OperandMachine.bend)
also accounts for a failed lookup or an exhausted visit budget.
Native termination requires the acyclic path in the entry contract.

| Caller | Type at the endpoint | Appended rows | Maximum reservation |
|---|---|---|---:|
| [operation_array_operand](../examples/row_push/array_operand) | Array or slice | Synthetic index, base identifier and index identifier | 192 bytes |
| [operation_field_operand](../examples/row_push/field_operand) | Struct | Member with the original field token, then the base identifier | 128 bytes |

Other types produce just the base identifier. The entry conditions
conservatively require the inputs and new links for the larger result
to fit signed i32 even on the short branch. The field contract requires
a valid original node. The [execution tests](../tests/operands.mjs) also
exercise an invalid field on the short branch and check that all unused
space stays unchanged.

Two [proofs that read a second table](../src/NodeProjection.bend) keep
that table available through the node writes.
[`coro_frame_field`](../examples/row_push/frame) reads the name token
at a valid symbol index, appends the identifier at `n` and returns the
member at `n + 1` with its left link set to `n`. The two tokens, symbol
and link must fit signed i32. The unused token is unrestricted.
[`operation_leaf_binary`](../examples/row_push/leaf) only needs a valid
type index for equality. Reference equality selects `T_DOTEQ`. A negative
right operand produces unary minus even if it is outside signed i32.
The token, left operand and any nonnegative right operand must fit.

[`cg_save` and `cg_tee`](../examples/events/allocate) allocate a local,
optionally record an event and emit the opcode and slot. The
[emitter tests](../tests/events.mjs) exercise 84 cases for these two.
[`cg_wire_advance`](../examples/events/advance) and
[`cg_sp_node_ptr`](../examples/events/node) call several of these writers
[in sequence](trust.md#writing-consecutive-instructions).
The [node tests](../tests/row_callers.mjs) check 28 optimized Wasm
cases across the other 12 callers. They compare the index, length,
cursor, old and new rows, surrounding memory and restored stack pointer.
Independent Bend checks of [the cast](../tests/row_expansion.bend) and
[the index](../tests/row_index.bend) also specify the Wasm results directly.
Only the complete compiler receipts count toward replay coverage.

**15 callers** still fail projection. Six are lifetime helpers that
need support for default arguments or local records and multiple tables.
The other nine need combinations of additional borrows, conversions,
branch joins, loops and void calls. M4–M5 need to track writable objects
across calls and branch joins, including aliasing, update order and capacity.

### M2–M3 — Read paths and parser composition

- **M2.** Extend [slice semantics](../src/Slices.bend) and the captured
  type and load rules for read-only i32 and i64 slices. Check negative
  indices, empty input, index zero, the last element and one past the
  end. Exercise negative i32 values and i64 values above 32 bits. Reject
  zero extension of a signed load, a wrong stride and an omitted guard.
  Recheck all 68 typed-slice cases. The number with no unverified
  named direct callee in the inventory grew from 22 at M0 to 24
  at the 229-body replay.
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

- **M4.** [The by-value rule](coverage-plan.md#turn-two-examples-into-a-family)
  covers `add_type`. The [event rule](../examples/events) covers `cg_record`
  and five callers. The [list proofs](../examples/links) cover
  `parse_link` and `check_list_push` for empty and non-empty lists,
  including the negative-node early return. The state records one
  old-row update alongside disjoint endpoint updates. The proofs
  assume the [storage and alias conditions](trust.md#saved-indices-and-table-updates).
  The tests reject a changed destination or value.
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

The [cache agreement proof](contracts.md#when-a-size-cache-can-be-trusted)
covers the `cc_size_class` part of M7. The graph condition and a
valid cache suffice for a fresh result, an admissible updated receiver
and an identical immediate retry. A matching stale entry can affect a
parent even when all graph edges are valid. The general size theorem
continues to describe that behavior. Frame size and the remaining
layout callers still need proofs.

### Checking the layout equations on a compiler build

Run this with a full replay manifest and its matching optimized
`module.json`. Both files must come from the pinned compiler inventory.

```sh
make extractor
python3 tests/layouts.py "$report" "$receipt"
```

The [source check](../tests/recursive_fields.py) extracts
`cc_size_class` from that build twice. The Goose extractor recurses
over a schedule. The independent Python capture builds a scoped
expression with a recursive call and a field loop. The
[field proof](../src/FieldAgreement.bend) relates one iteration to
two continuations, the child query and the remaining fields.
The [query proof](../src/QueryAgreement.bend) discharges the child
assumption by induction for arbitrary input rows, cache contents and
keys. The observations include the returned class and the revised
record. A query starts with one more level than the number of types.
Each query gets one more loop test than the number of nodes. Running
out of either budget gives a fault. Agreement includes those faults.

The [source theorem](../src/SizeSource.bend) also relates both
projections to an independent [classification rule](../src/SizeClass.bend).
The result is a fault or one of three classes paired with the updated
type table. Real hits return the stored two-bit answer, including a
stale answer if the caller supplied one. Every successful traversal
preserves the number of types and every cell outside the memo tag and
flags columns. The checker challenges the maximum, array, lookup and
write rules separately.

The [recursive Wasm check](../tests/recursive_wasm.py) binds the
original instruction bytes and call signatures. A single reference
to the current function is allowed inside a loop with one terminal
`br 0`. The encoder checks the location and the auditor checks the
function index and arity. The interpreter substitutes a smaller copy
of the same function at that call. Each invocation gets its own loop
budget. The loop retains an enclosing label for outward branches and
requires an empty stack on every backedge. Further recursion or visits
at zero budget trap. Ordinary linked helper bodies remain unchanged.
The [execution cases](../tests/reentry.bend) cover a child called on
the second visit, a shared write, parent locals, empty input and
exhaustion. Seven more [optimized execution cases](../tests/size_paths.bend)
run with `--check-only` because full reduction exhausts the kernel fuel.

The [BendTT execution theorem](../src/SizeWasm.bend) relates the actual
optimized body to the modular source for arbitrary input tables, keys,
header addresses and modulus. It includes faults. The [field walk](../src/SizeTurn.bend)
has separate induction hypotheses for the child query and the remaining
fields. The child restores the parent's locals and passes its updated
cache to the next visit. The [query proof](../src/SizeConnect.bend)
covers early exits, cache reads, scalar and array decisions, fixed
enums, the root override, cache writes and return. The
[composition theorem](../src/CodeJoin.bend) rejoins instruction
prefixes to their original continuations. The checker re-quotes 16
changes to these instructions and the linked helper, then checks that
the corresponding step proofs fail. These include dropping the final
class store and reversing the comparison with a child.

The [entry contract](contracts.md#ranked-layouts) checks reachable
types, declarations and fields independently of the cache. On that
domain, [totality](../src/SizeSafety.bend) gives a class in 0 through
2 and an updated type table. The [call proof](../src/SizeChecked.bend)
inserts the conditions for `cc_memo_get2`, `cc_memo_set2`,
`cc_memo_prepare` and `root_struct_type` at each actual argument
binding. The result agrees with the unguarded source even for
failing inputs. [The laws](../examples/memo/size_class/LAWS.bend)
also specify the stale-hit behavior independently of this domain.

The [image search proof](../src/ImageWasm.bend) covers a second
recursive pattern. `cc_image_fields` can descend into an array
element before any loop or search non-padding fields until a child
returns true. The [linker proof](../src/ImageCode.bend) checks both
calls against the original body. The [field step](../src/ImageStep.bend)
distinguishes a skipped child, a fault, an early return and a continued
scan. [The contract](contracts.md#ranked-image-searches) guarantees
a Boolean answer. The [source](../src/ImageSource.bend) and execution
theorems also cover failed reads and exhausted budgets. The
[tests](../tests/image_fields.py) exercise 18 input graphs and
re-quote eight changes to the optimized code, including wrong
child keys and a change to the early exit.

The [contract tests](../tests/ranked_layout.py) compare four small
cases with kernel reductions. A diagnostic evaluator exercises twelve
closed expressions in the exported book using compact natural numbers
for signed sentinels. It runs only in tests and cannot issue a receipt.

The [witness checker](../tools/layout_witness.py) walks each field
chain in the checked IR and gives each type a rank. The rank is zero
for leaves and one more than the maximum child rank otherwise. Each
occurrence contributes to the layout, even when two fields have the
same type. The check rejects cycles, missing links, out-of-range child
indices and arithmetic outside the admitted widths. It follows arrays
to their elements, so some recursive data structures may fall outside
this domain. It checks matching cache entries against the equations
for the current graph. A matching tag alone allows stale values.

The [execution check](../tests/layouts.mjs) exposes the two private layout
functions without changing their instructions. It preserves node IDs
and packs the fields they use at their original byte offsets. It checks
returned values, cache slots, stack restoration and surrounding memory.
On `2ac9298`, 30,774 calls matched across 5,129 type rows with 4,252
field links and maximum rank four. Another 216 calls on 27 constructed
types covered padding, enums, variable-width images, shared fields,
root owners and relative tails. Both functions returned a deliberately
stale value when given a matching tag. The checker rejected each hit.
These are finite comparisons. The two M7 execution theorems remain open.

The same command [checks the byte-record cache](../tools/byte_records.py)
for the Wasm backend. It follows `Type.first` through the entire signed
field chain, checks the declaration and computes each answer independently
of the memo. It rejects a present slot with a matching key and the wrong
result. A different key is a miss. This checks freshness on the supplied
graph. An edit to the graph requires a new check.

On the same checkout, 25,645 calls to `cg_byte_record` matched over
the 5,129 type IDs. All 342 structs with 3,491 fields classified false.
The 27 constructed types supplied another 135 calls and two positive
cases, one for an encoded integer and one for a relative reference.
Each pass checks the full memory image. The test deliberately inserts
a stale answer after the successful passes. Wasm returns it and the
checker rejects it.

The same check links the two cache flag operations to the compiler build.
It requires the exact checked literal shifts, the unsigned column at byte
164 and the optimized load, mask, compare and OR instructions at bits
20 and 21. The [four small bodies](../examples/layout_flags/flags.goose)
isolate these operations for complete source and Wasm proofs. In Bend,
[FlagField](../src/FlagField.bend) proves that a read tests just the
selected bit when the tag matches. A write preserves both surrounding
bit ranges and every other table cell. The reads require a valid row
whose ID fits a signed 32-bit tag. Writes require a valid row.
Run `python3 tests/layout_flags.py`
to check the examples and their negative tests.

The same command also checks [the cached evaluation theorem](../src/LayoutDag.bend)
in Bend. Every query must have a rank below its caller and a fresh
result equal to the one assigned to that key. The theorem quantifies
over every cache with correct live entries. Evaluation completes,
agrees with fresh computation and keeps the cache correct. An arbitrary
key absent from the query tree has the same lookup afterward. A second
visit can reuse a write from a previous sibling.

The [equation generator](../tools/layout_equations.py) uses the graph
and selected branches from Python. It renumbers the reachable keys
within each query, preserving duplicate references. On the compiler,
10,258 queries reduce to 458 distinct equations, including ranks and
answers. The extra examples add 18. Bend rejects a non-decreasing edge,
a changed child answer and a stale cache hit. The theorem assumes the
selected equations. Relating the compiler's field reads, branch choices,
signed arithmetic and updates to those equations still requires checking
the source and Wasm executions.

### Lifetime bitmaps

The [three optimized scans](wasm.md#lifetime-bitmap-scans) share a
[first-cell law](../examples/bitmap/scan/LAWS.bend) conditional on the
[directory and cursor](contracts.md#bitmap-scans). The focused check is
`make bitmap-test`. It selects these three roots in the compiler plan.
Keep whole-compiler totals tied to a fresh compiler manifest.

The two direct callers still stop at parameter projection. At the
pinned compiler revision, `life_shrink_array` (line 6566) calls both
holder scans and `life_candidates` (line 7006) calls the live scan.
`gooxedo goals` reports “unsupported record field type” for the first
and “expected an immutable scalar initializer” for the second. Neither caller has a replayed proof here. Modeling their
parameters is separate work. [`life_set_live`](../examples/lifetimes/set-live)
is proved to preserve the three directories.

## M8–M10 — Scale and close the inventory

For M8, filter the CSV by `unverified_direct_callees == 0`. These
functions can still use builtins or unsupported operations. For M9,
group unresolved rows by the latest failure and blocking function.
Within a category start with the helper blocking the most other bodies.
Add the smallest reusable rule and its negative tests, then rerun the
affected callers. Report newly replayed roots, lost roots, changed entry
conditions and unresolved calls after each batch. If a batch adds zero
proofs, inspect the next failures before extending the rule again.

The [specialization check](../tools/specializations.py) covers the
generated byte-slice predicates encountered through M3. The baseline
had three captured pairs reaching generated versions of `same_bytes`.
At 239 replays, eight callers reach root 743568 and seven reach 743643.
Both point to verified root 18601. For a full report and its matching
module, run

```sh
python3 tools/specializations.py "$report" "$receipt"
python3 tests/specializations.py "$report" "$receipt"
```

The check requires an unconditional leaf predicate, the same source
token and a checked origin. It independently captures the specialized
rows, checks source syntax and compares the entire generated
`Capture.bend` and `Target.bend` with the original proof inputs. The
Wasm ABI, local declarations and instruction bytes must also match.
Reversing the length comparison in either body fails the check.
The [compiler call gate](trust.md) checks these 15 pairs and separately
proves the concrete signed minimum used in the flag packer. A manifest
replayed from a compiler report labels these calls `specialization`.
A bare module inventory labels them `outside plan`. Neither adds
top-level declarations.

For M10 integrate this check into the complete-module call gate.
Test a small complete module and reject an altered specialization,
an omitted function, a duplicate root and a mismatched call condition.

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
