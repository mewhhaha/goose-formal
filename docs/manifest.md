# Compiler coverage by declaration

Pass the `compiler-check.json` printed by
[`gooxedo compiler`](../GUIDE.md#verify-parts-of-the-compiler) to the
[manifest tool](../tools/manifest.py). Keep the original sources available.
This checks the entire report, including any self-build and program
comparisons, and counts only declarations in the compiler tree.

```sh
python3 tools/manifest.py "$report" --replay full --checkout ../goose-to-wasm > manifest.json
jq '.totals, .modules, .records, .first_failure, .captured_calls' manifest.json
jq '.functions[] | select(.entry != null) | {function, exported, callers, entry}' manifest.json
jq '.functions[] | select(.records | index("CgModule")) | {function, line, failure, blocker}' manifest.json
```

The `captured_calls` counts distinguish direct unconditional calls,
matching entry conditions and calls to verified specializations. Each
`specialization` records the `origin` of the proof it uses. These calls
add no top-level declarations.

For just the [compiler batch](../GUIDE.md#measure-coverage-across-modules),
pass its `module.json` and omit `--checkout`. Use `--replay full` or
`--replay kernel`. Module replay alone leaves generated declarations
marked `outside plan` because it skips the compiler's specialization check.
Without a replay option the proof columns count reports in member
receipts and the replay count is zero. Use replay before trusting the
evidence. The report checks source and IR hashes and runs the current
projection again. When a caller uses a callee's own proof, the report
repeats the projection and syntax check with the callee declarations
and loop readings recorded in the capture. The initial survey of the
checked IR has no such proof list. A new projector may accept more or
fewer declarations than an old archive proves. IDs are local to the
checked IR hash.

## Reverse lifetime marks

Full replay at `28e9515` verified **402 of 2,803** functions (14.34%)
at `goose-to-wasm` commit `2ac9298`. Of these, 202 have no source
entry condition and 200 have one. **2,401 remain unverified**,
including 442 original M8 candidates.

[`life_defer_target_mark` and `life_defer_target_hold_mark`](../examples/tables/scans/defer-marks)
return the corresponding signed mark from the last row matching the
requested node, or −1 on a miss. Both require a nonnegative signed
length of `defer_targets`. The [reverse search](../src/LastMark.bend)
covers the empty table, duplicate keys and a match at index zero.
The [Wasm proof](../src/MarkMachine.bend) checks the decrement and
signed column loads.

All 400 previous proofs and 371 captured call pairs passed, including
233 unconditional calls, 111 matching entry conditions and 27
specializations. With five workers the compiler build, self-build, five
programs and 264 runtime cases took 1,675 seconds. Full replay took
another 1,246 seconds. All gates through M6 and the compiler and
specialization tests passed.

## Alignment and multiplication

Full replay at `b2d4f5e` verified **400 of 2,803** functions (14.27%)
at `goose-to-wasm` commit `2ac9298`. Of these, 202 have no source
entry condition and 198 have one. **2,403 remain unverified**,
including 444 original M8 candidates.

[`check_align`](../examples/checker/align.json) returns the input for
alignments at most one. For larger alignments it computes a signed
quotient and product. The caller must meet the arithmetic conditions.
[`opt_mul_safe`](../src/MulLimit.bend) checks whether the signed product
fits for every pair of 64-bit inputs, including the minimum integer and
both orders of the operands. The proof uses the optimizer's comparisons
against quotients of the signed endpoints.

All 398 previous proofs and 371 captured calls passed, including 233
unconditional calls, 111 matching entry conditions and 27 specializations.
The compiler build, self-build, five programs and 264 runtime cases took
1,294 seconds. Full replay took another 1,847 seconds. All gates through
M6 and the compiler and specialization tests passed.

## Signed strides and lifetime access

Full replay at `a48db0d` verified **398 of 2,803** functions (14.20%)
at `goose-to-wasm` commit `2ac9298`. Of these, 201 have no source
entry condition and 197 have one. **2,405 remain unverified**,
including 446 original M8 candidates.

The [word count](../examples/emission/word-count) and
[vector offset](../examples/emission/vector-offset) proofs check signed
scaling before writing bytes. The [lifetime hash](../examples/lifetime/assume_hash)
proof checks that the result is nonnegative. The [lookup](../examples/lifetime/leaf-offered-in)
and [its caller](../examples/lifetime/leaf-offered) check table reads
and the conditions for the nested call.

The run retained all 393 previous proofs. It matched 371 calls,
including 233 unconditional calls, 111 matching entry conditions and
27 specializations. All 264 runtime cases, five compiled programs and
the compiler self-build passed. Full replay took 1,447 seconds. M0
through M6 passed.

## Address writers

Full replay at `882a208` verified **393 of 2,803** compiler functions
(14.02%) at `goose-to-wasm` commit `2ac9298`. Of these, 201 have no
source entry condition and 192 have one. **2,410 remain unverified**,
including 450 original M8 candidates.

The [address constant](../examples/emission/address-const) chooses a
signed constant writer by target width. The [offset addition](../examples/emission/address-add)
also skips a zero offset. The [integer field writer](../examples/emission/integer-field)
uses the selected output buffer. The [index scaling](../examples/emission/scale)
proof checks the empty path, the shift choices and the multiplication
fallback against the emitted Wasm.

The run retained all 389 previous proofs and verified 369 calls,
including 232 unconditional calls, 110 matching entry conditions and
27 specializations. The 264 runtime cases, five programs and compiler
self-build passed. Full replay took 1,353 seconds. M0 through M6 passed.

## Signed constants

Full replay at `90733b7` verified **389 of 2,803** compiler functions
(13.88%) at `goose-to-wasm` commit `2ac9298`. Of these, 197 have no
source entry condition and 192 have one. **2,414 remain unverified**,
including 450 original M8 candidates.

The [32-bit](../examples/emission/const32) and [64-bit](../examples/emission/const64)
constant writers prove the emitted tag and shortest signed LEB128
immediate. The proof covers the low 32 bits for `i32.const` and the
whole 64-bit word for `i64.const`. The two slice count writers select
the correct lane or extract the high word for the active address width.

The run retained all 385 previous proofs and verified 339 calls,
including 206 unconditional calls, 106 matching entry conditions and
27 specializations. The 264 runtime cases, five programs and compiler
self-build passed. Full replay took 1,158 seconds. M0 through M6 passed.

## Signed writers

The proof sources in `c268748` passed full replay for **385 of 2,803**
compiler functions (13.74%) at `goose-to-wasm` commit `2ac9298`. Of these,
193 have no source entry condition and 192 have one. **2,418 remain
unverified**, including 450 original M8 candidates.

The [signed](../examples/emission/slice-signed) and
[unsigned](../examples/emission/slice-unsigned) slice writers require
ten bytes from the starting offset. The [signed instruction
writer](../examples/emission/signed-op) proves that the eleven-byte
private buffer covers the opcode and immediate. The emitted prefix is
checked through the final copy. The two-group short path can encode a
small value in more than its minimum number of bytes.

All 382 previous proofs and 315 calls passed, including 186 unconditional
calls, 102 matching entry conditions and 27 specializations. The run
checked 264 runtime cases, five programs and the compiler self-build.
Full replay took 1,182 seconds. M0 through M6 passed.

## Nested output

Full replay at `eb433d9` verified **382 of 2,803** compiler functions
(13.63%) at `goose-to-wasm` commit `2ac9298`. Of these, 192 have no
source entry condition and 190 have one. **2,421 remain unverified**,
including 452 original M8 candidates.

The [usage](../examples/output/usage) and [editor](../examples/output/editor)
proofs establish output order across calls. The [help text](../examples/output/text)
proof binds the version to the immutable value set before the compiler
enters `main`. These proofs cover the requests made to the host. Delivery
depends on the host.

All 379 previous proofs and 313 call sites passed, including 185
unconditional calls, 101 matching entry conditions and 27 specializations.
The run checked 264 runtime cases, five programs and the compiler self-build.
Full replay with the [manifest fix](https://github.com/mewhhaha/goose-formal/commit/4120b7f)
took 987 seconds. M0 through M6 passed.

## Compiler output

At `3728711`, full `-O2` replay verified **379 of 2,803**
compiler functions (13.52%) at `goose-to-wasm` commit `2ac9298`.
Of these, 189 have no source entry condition and 190 have one.
**2,424 remain unverified**. Each projected declaration at this
revision has a source proof and an optimized Wasm proof. Of the original
M8 candidates, 452 still lack a proof.

Eleven functions prove the order, destination and bytes of output
requests, including [driver errors](../examples/output/error)
and [guide headings](../examples/output/header). Two more prove the
absence of effects in Wasm platform procedures. The runtime comparison
matched 210 requests. Host delivery lies outside the
[output contract](contracts.md#check-ordered-output).

Four [option setters](../examples/options) joined later. Each stores a
known option, or prints a diagnostic and marks the options as rejected.
The numbers in this section predate them.

All 366 earlier proofs, 311 captured calls (183 unconditional, 101
matching entry conditions and 27 specializations), 264 runtime cases,
five compiled programs, the self-build and M0 through M6 passed.
The compiler run took 1,076 seconds and full replay took another 1,555.

## Optimizer and numeric searches

At `a2492f6`, full `-O2` replay verified **366 of 2,803**
compiler functions (13.06%) at `goose-to-wasm` commit `2ac9298`.
Of these, 176 have no source entry condition and 190 have one.
**2,437 remain unverified**. All 366 projected declarations at
that revision have source and optimized Wasm proofs. Of the original
M8 candidates, 454 still lack a proof.

The [backward search](../examples/tables/scans/opt-has-nonneg)
checks the optimizer's list of nonnegative facts. Its caller
[adds a symbol](../examples/optimizer/add-nonneg) to that list. A
related function [adds a guard](../examples/optimizer/add-guard), a row
of seven columns, unless one with the same index and array is present.
Another [adds a relation](../examples/optimizer/add-length) between the
lengths of two arrays in the same way. The
[numeric type search](../examples/checker/numeric-value-type)
examines the four candidate rows beginning at a supplied index.
Runtime checks covered 585 returns and 176 expected traps.
Bend rejected 15 changed Wasm bodies.

All 364 earlier proofs, 311 captured calls (183 unconditional, 101
matching entry conditions and 27 specializations), 264 runtime cases,
five compiled programs, the self-build and M0 through M6 passed.
The compiler run took 768 seconds and full replay took another 1,096.

## Paired slice comparisons

At `afa4865`, full `-O2` replay verified **364 of 2,803**
compiler functions (12.99%) at `goose-to-wasm` commit `2ac9298`.
Of these, 176 have no source entry condition and 188 have one.
**2,439 remain unverified**. All 364 projected declarations at
that revision have source and optimized Wasm proofs. Of the original
M8 candidates, 456 still lack a proof.

The [ordered comparison](../examples/iterate/specs-order) reads two
constant slices of signed 32-bit elements. The [byte comparisons](../examples/iterate/match-bytes)
start at a supplied offset and short-circuit on a mismatch. The same
laws can be used on [standalone Goose code](../examples/iterate/paired.goose).
Runtime checks covered 250 returns and 42 expected invalid reads.
Bend rejected 22 changed Wasm bodies.

All 361 earlier proofs, 311 captured calls (183 unconditional, 101
matching entry conditions and 27 specializations), 264 runtime cases,
five compiled programs, the self-build and M0 through M6 passed.
The compiler run took 845 seconds and full replay took another 869.

## Ordered row searches

At `5d7dd92`, full `-O2` replay verified **361 of 2,803**
compiler functions (12.88%) at `goose-to-wasm` commit `2ac9298`.
Of these, 175 have no source entry condition and 186 have one.
**2,442 remain unverified**. All 361 projected declarations at
that revision have source and optimized Wasm proofs. Of the original
M8 candidates, 459 still lack a proof.

[Eight row searches](../examples/tables/scans) select the first or
last eligible row, with the original fallback on a miss. The
[range proof](../src/RowBound.bend) accounts for signed loop bounds,
and the [machine proof](../src/RowLoop.bend) includes copies through
24-byte and 40-byte scratch records. The runtime checks covered 2,014
returns and 826 expected traps. Bend rejected 22 changed Wasm bodies.

The full run retained all 353 earlier proofs. All 311 captured calls
(183 unconditional, 101 matching entry conditions and 27 specialization
calls), 264 runtime cases, five compiled programs, the compiler self-build
and M0 through M6 passed. The compiler run took 692 seconds and full
replay took another 871.

## Signed roots and identifier keys

At `5564aa4`, full `-O2` replay verified **353 of 2,803**
compiler functions (12.59%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 180 have one.
**2,450 remain unverified**. All 353 projected declarations at that
revision have source and optimized Wasm proofs. Of the original M8
candidates, 467 still lack a proof.

[Root lookup](../examples/checker/root-head/LAWS.bend) decodes signed
node and symbol IDs. Its entry condition excludes negation of the
minimum signed i64. [Identifier keys](../examples/tokens/ident-key/LAWS.bend)
return a negative interned ID or the low 31 bits of a byte hash.
The [entry condition](../examples/tokens/ident-key/conditions.json)
requires a valid byte range only when the token text is read.
The [loop proof](../src/KeyLoop.bend) relates the optimized loads to the
original text at the selected offset. Runtime checks covered 135 root
lookups and 260 identifier cases, including 90 expected read faults.

The full run retained all 351 earlier proofs. All 311 captured calls
(183 unconditional, 101 matching entry conditions and 27 specialization
calls), 264 runtime cases, five compiled programs, the compiler self-build
and M0 through M6 passed. The compiler run took 551 seconds and full
replay took another 697.

## Namespace alias lookup

At `4b3677e`, full `-O2` replay verified **351 of 2,803**
compiler functions (12.52%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 178 have one.
**2,452 remain unverified**. All 351 projected declarations at that
revision have source and optimized Wasm proofs. Of the original M8
candidates, 469 still lack a proof.

The [alias search](../examples/parser/ns-alias/LAWS.bend) compares
token spellings in a nested loop. The [range condition](../examples/parser/ns-alias/conditions.json)
covers the text views. The [execution proof](../src/NSAliasMachine.bend)
keeps the copied alias row and caller locals across the comparison.
The optimized body passed 29 matches, 340 misses and 111 expected
faults, including spellings up to 8,193 bytes.

The full run retained all 350 earlier proofs. All 310 captured calls
(182 unconditional, 101 matching entry conditions and 27 specialization
calls), 264 runtime cases, five compiled programs, the compiler self-build
and M0 through M6 passed. The compiler run took 619 seconds and full
replay took another 765.

## Signed table searches

At `1c3cc22`, full `-O2` replay verified **350 of 2,803**
compiler functions (12.49%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 177 have one.
**2,453 remain unverified**. The extractor and independent projection
agreed on 351 declarations. The one remaining projection at that
revision was `parse_find_ns_alias`. Of the original M8 candidates,
470 still lack a proof.

The [lifetime search](../examples/lifetimes/for-path/LAWS.bend)
and [reachability query](../examples/lifetimes/reached/LAWS.bend)
follow signed links. The [wide-cast law](../examples/tables/wide-cast/LAWS.bend)
checks each conversion against the referenced type. The
[zero-layout law](../examples/tables/zero-layout/LAWS.bend) covers
zero-length arrays and variants with no storage-bearing fields.
The [function cutoff](../examples/tables/function-cutoff/LAWS.bend)
stops on the first matching owner. Its entry condition only requires
the symbol and node reads that the search reaches. The
[register proof](../src/Backedge.bend) preserves every local lookup
when the loop resumes with a saved stack pointer and alias flag.

The full run retained all 345 earlier proofs and all 306 captured calls
(181 unconditional, 99 matching entry conditions and 26 specialization
calls). All 264 runtime cases, five compiled programs, the compiler
self-build and M0 through M6 passed. The compiler run took 661
seconds and full replay took another 771.

## Branch-local exits and parameter types

At `a489fd0`, full `-O2` replay verified **345 of 2,803**
compiler functions (12.31%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 172 have one.
**2,458 remain unverified**. The source projection accepted 351
declarations. The six projections without proofs at this revision
are excluded from the total. The original M8 set has 475 outstanding
declarations.

The [storage path](../examples/lifetimes/storage-path/LAWS.bend)
and [frame search](../examples/lifetimes/frame-for/LAWS.bend)
keep the order of local reads, early returns, loop exits and updates.
The [scalar import proof](../examples/codegen/scalar-import/LAWS.bend)
covers the parameter type and the element of an unsized reference.
The [source agreement proof](../src/VisitAgreement.bend) follows the
captured statements on both continuations. The [runtime checks](../tests/branch_walks.mjs)
exercise signed cursors and invalid reads. The [mutation checks](../tests/branch_walks.py)
reject changed loop destinations, field selections and type tests.

A register change initially broke four width proofs. The
[width induction](../src/WidthMachine.bend) now preserves the saved
stack pointer across the refreshed local registers. The full run
retained every previous proof and checked all 306 captured calls
(181 unconditional, 99 matching entry conditions and 26 specialization
calls). All 264 runtime cases, five compiled programs, the compiler
self-build and M0 through M6 passed. The compiler run took 735
seconds and full replay took another 694.

## Signed cursors and recursive image callers

At `e904faa`, full `-O2` replay verified **342 of 2,803**
compiler functions (12.20%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 169 have one.
**2,461 remain unverified**. This replay covers all 342 declarations
accepted by that revision's source projection. The original M8
set has 478 outstanding declarations.

The [type query](../examples/memo/image_type/LAWS.bend) and
[variable enum query](../examples/memo/variable_enum_image/LAWS.bend)
brought full replay to 339 at `3de4484`. The two proofs use the
[image search](#recursive-image-search) on fields and array
elements. The compiler run took 540 seconds and replay took 660.

Three more searches check [namespace declarations](../examples/tables/namespace-in/LAWS.bend),
[self references](../examples/codegen/has-self/LAWS.bend) and
[slice parameters](../examples/lifetimes/slice-params/LAWS.bend).
Their [tests](../tests/narrow_walks.mjs) include signed sentinels,
early exits that skip invalid reads and out-of-bounds inputs.
The [mutation tests](../tests/narrow_walks.py) rejected 21 changed
IR inputs, six changed contracts and ten type-correct changes to Wasm.

Both runs checked all 305 captured caller–callee pairs (180
unconditional, 99 matching preconditions and 26 specialization calls).
The 264 runtime cases, five compiled programs, compiler self-build and
M0 through M6 passed in both. The 342-function compiler run took
516 seconds and replay took 700.

## Recursive image search

At `7ae37b4`, the full `-O2` replay verified **337 of 2,803**
compiler functions (12.02%) at `goose-to-wasm` commit `2ac9298`.
Of these, 173 have no source entry condition and 164 have one.
**2,466 remain unverified**. The source projection accepted 339
functions. The two outstanding projections in this run were
`cc_image_type` and `cc_variable_enum_image`. The original M8
set still has 481 outstanding declarations.

The [image laws](../examples/memo/image_fields/LAWS.bend)
cover the array element and the first matching non-padding field.
The [execution theorem](../src/ImageWasm.bend) includes failed
accesses. The [ranked image condition](contracts.md#ranked-image-searches)
is sufficient to rule them out. The
[tests](../tests/image_fields.py) exercise invalid keys, shared children,
early exits and incorrect instructions.

All 290 captured caller–callee pairs passed (178 unconditional,
86 matching preconditions and 26 specialization calls). The 264
runtime cases, five compiled programs, compiler self-build and gates
M0 through M6 passed. The compiler run took 684 seconds. Replay took
782 seconds. These timings include other tests running on the same host.

## Recursive size classification

At `4f7d02b`, Gooxedo replayed **336 of 2,803** functions (11.99%)
on `goose-to-wasm` commit `2ac9298` at `-O2`. Of these, 173 have
no source entry condition and 163 have one. **2,467 remain unverified**.
All 336 accepted projections had source and optimized Wasm proofs.
The original M8 set has 481 outstanding declarations.

The [size class laws](../examples/memo/size_class/LAWS.bend)
relate `cc_size_class` to an independent [three-class decision](../src/SizeClass.bend)
with a cache. The [ranked layout condition](contracts.md#ranked-layouts)
guarantees success. The [execution proof](../src/SizeWasm.bend)
also covers faults. Writes preserve table length and cells outside
the two memo columns. A hit can return stale data if its tag matches.
The [fresh-result proof](contracts.md#when-a-size-cache-can-be-trusted)
was added later. The body of `cc_frame_size` remains open in [M7](https://github.com/mewhhaha/goose-formal/issues/22).

All 290 captured caller–callee pairs passed (178 unconditional, 86
matching preconditions and 26 specialization calls). The 264 runtime
cases, five compiled programs, compiler self-build and gates M0 through
M6 passed. The compiler run took 587 seconds and replay took 729 seconds.
The [layout tests](implementation-plan.md#checking-the-layout-equations-on-a-compiler-build)
also exercised 30,774 queries on the compiler tables and 216 on
constructed types. Observations of frame size earn no additional body proof.

## Cache round and input updates

At `9702d1c`, Gooxedo replayed **335 of 2,803** functions (11.95%)
on `goose-to-wasm` commit `2ac9298` at `-O2`. Of these, 173 have
no source entry condition and 162 have one. **2,468 remain unverified**.
All 335 accepted projections in this run had replayed proofs.
The original M8 set has 481 outstanding declarations.

The [round](../examples/cache/round) law computes every word of the
updated state. The [word](../examples/cache/word) and
[byte](../examples/cache/byte) proofs check its inlined arithmetic and
the receiver updates around it. The byte proof requires input below 256
and checks the addition of 256 before the round.

All 286 captured call pairs passed (178 unconditional, 82 matching
preconditions and 26 specialization calls). The 264 runtime cases,
five compiled programs, compiler self-build and gates M0 through M6 passed.

## Signed walks and prescan patch writes

At `a4e7d17`, Gooxedo replayed **332 of 2,803** functions (11.84%)
on `goose-to-wasm` commit `2ac9298` at `-O2`. Of these, 171 have
no source entry condition and 161 have one. **2,471 remain unverified**.
All 332 declarations accepted by the projector had replayed proofs.
The original M8 set has 482 outstanding declarations.

* `life_has_class_root` follows a signed chain and checks each referenced
  root in a second table. `cg_decl_diverges` checks two inlined tests
  while traversing the declaration's result list.
* `cg_scan_patch` and `cg_scan_print_root` check a store through a
  borrowed slice and changes to the enclosing record. The laws distinguish
  writes, exhaustion, and the nonworker path. Active writes
  require a valid slice index and a safe increment. Separate runtime
  checks exercised invalid indices.
* `cg_scan_edge` and `cg_scan_capture_edge` joined later. A worker records
  a patch and the main thread appends one edge to a growing array. The
  group of four passed with its three captured call pairs. The numbers
  below predate them.

All 280 captured call pairs passed (172 unconditional, 82 matching
preconditions and 26 specialization calls). The 264 runtime cases,
five compiled programs, compiler self-build and gates M0 through M6 passed.

## Signed cursors and array queries

At `2e2cc91` the full compiler replay checked **328 of 2,803**
functions (11.70%) at `-O2` on `goose-to-wasm` commit `2ac9298`.
**2,475 remain unverified**. The extractor accepted 330 declarations.
Two projections still lacked replayed body proofs at this revision.
Of the 328, 171 required no source entry condition and 157 required one.

The seven new proofs since 321 cover two comparisons, an array
alias query and four loops.

* `life_alt_same` and `life_root_class` compare lifetime alternatives,
  including Boolean fields. The latter uses a named result expression
  for the shared decision.
* [`cg_hoist_array_types_disjoint`](../examples/codegen/array-disjoint)
  checks the compiler's array type predicate, including its non-inlined
  calls. Establishing that the predicate justifies a particular code
  motion still needs a separate aliasing argument.
* [`life_has_bytes`](../examples/lifetimes/has-bytes) and
  [`life_set_has_nonstatic`](../examples/lifetimes/nonstatic) follow
  signed 32-bit cursors. The negative sentinel ends a traversal.
* [`check_init_binding`](../examples/tables/init-binding) and
  [`cg_record_initializer`](../examples/codegen/initializer) select
  the first matching field, returning its row index or right child.

The 278 captured call pairs include 172 unconditional callees,
80 matched entry conditions and 26 specialization calls. All 264 runtime
cases, five compiled programs, the self-build and gates M0 through M6 passed.
The original M8 set has 485 outstanding declarations.

## Five linked traversal proofs

At `c3d3600` Gooxedo replayed **321 of 2,803** functions (11.45%) at
`-O2` on `goose-to-wasm` commit `2ac9298`. **2,482 remain unverified**.
There were 169 proofs without an entry condition and 152 with one.
Every source projection at this revision replayed. A new projection
must still be checked against its own source and instruction bytes.

* [`lin_var_named`](../examples/tables/var_named) and
  [`lin_is_storage_place`](../examples/tables/storage_place) follow guarded
  links in the node table. The result law uses the endpoint of the
  walk, with a bound derived from the table length.
* [`operation_field_operand`](../examples/row_push/field_operand) and
  [`operation_array_operand`](../examples/row_push/array_operand)
  delegate to verified node constructors. The proof checks how many
  rows were actually published and preserves existing rows.
* [`cg_byte_record`](#a-cached-predicate-in-the-wasm-backend) verifies
  a loop that may terminate on the first unsuitable field. Its
  memoization contract covers the effect of writing the decision.

The 271 captured call pairs include 166 unconditional callees,
79 matching conditions and 26 specializations. The 264 runtime cases,
five program comparisons, self-build, M0–M6 gates and both mutation
suites passed.

## A cached predicate in the Wasm backend

[`cg_byte_record`](../examples/memo/byte_record) tests whether the
compiler can represent a struct as a byte image. The proof follows the
optimized Wasm through the private calls to `root_struct_type`,
`cg_encoded_scalar` and `cg_memo_set`. It covers the returned flag, the
node table and the revised type table, including the frozen-cache path.

* `classifies` proves the decision for any request below 13 in signed
  order. For larger IDs the [entry condition](../examples/memo/byte_record/conditions.json)
  requires an in-range type, a safe tag increment, a negative or valid
  declaration and an acyclic chain from the first field. The chain can
  be empty. Only non-padding fields qualify.
* `cached` proves a matching, present slot returns the stored bit with
  both tables unchanged, even if a field traversal would fail. To use
  that bit as the answer to a fresh scan, the caller must establish that
  it still describes the current type. The implementation uses the
  type ID as a key and does not hash the field contents.

The [tests](../tests/byte_record.mjs) exercise the real Wasm on chains
of up to 512 fields. A deliberately stale answer, a cyclic chain behind
a hit and a skipped invalid declaration exercise the cache boundary.
The [type graph check](implementation-plan.md#checking-the-layout-equations-on-a-compiler-build)
compares fresh decisions and live memo slots on every compiler type.
Run the whole nine-function group from the repository root with the
compiler in the adjacent `goose-to-wasm` checkout.

```sh
./gooxedo batch ../goose-to-wasm/selfhost/main.goose examples/compiler.json \
  --coverage ../goose-to-wasm/selfhost --wasm -O2 --check-group \
  --only cg_byte_record --only cg_encoded_scalar --only cg_relative_type \
  --only cg_type_kind --only cg_memo_set --only cg_memo_write \
  --only cg_memo_get --only cg_memo_bits --only root_struct_type
```

## Expansion queries and pool paths

At `45474da`, Gooxedo replayed **316 of 2,803** functions (11.27%) at
`-O2` on `goose-to-wasm` commit `2ac9298`. **2,487 remain unverified**.
All earlier proofs passed. The two additions have entry conditions.
Totals are 169 without a condition and 147 with one. Of 251 captured
call pairs, 161 are unconditional, 64 have matching conditions and 26
refer to specializations.

* [`expansion_query`](../examples/static_views/query) classifies a
  copied node with three inlined token comparisons. The proof checks
  the literal bytes and the integer result. Focused checks covered
  349 returns and ten traps.
* [`opt_pool_path`](../examples/records/pool_path) reads the program
  table and revises a different record. The proof follows the chosen
  receiver across additional arguments. Focused checks covered
  128 whole-memory results, four traps and three rejected overlaps.

Both checks rejected changes in the original IR and Wasm, as well as
recompiled source changes. The compiler build took 672 seconds with
five workers and replay took 651. Replay checked 264 runtime cases,
five compiled programs and the compiler self-build. M0 through M6,
the compiler mutation checks and specialization checks passed.

At that revision five of the 321 source projections decoded and still needed proofs. These
were `cg_byte_record`, `lin_var_named`, `lin_is_storage_place`,
`operation_field_operand` and `operation_array_operand`. The [guarded floating division](passes.md#floating-division-in-the-optimizer)
and the checks on default arguments are separate from body counts.

## Signed lookups and conditional decisions

At `4609993`, Gooxedo replayed **314 of 2,803** functions (11.20%) at
`-O2` on `goose-to-wasm` commit `2ac9298`. **2,489 remain unverified**.
All 305 previous proofs passed. The nine additions have source entry
conditions, bringing the totals to 169 without a condition and 145 with
one. Of 248 captured call pairs, 161 are unconditional, 63 have matching
conditions and 24 refer to specializations.

The new proofs check how signed table indices, byte loads and guards
affect the returned result. The plan includes the following groups.

| Area | Functions |
|---|---|
| Lifetime analysis | `life_value_roots`, `life_root_is_slot_container`, `life_kill_matches_root` |
| Optimizer | `opt_key_unsigned_raw` |
| Code generation | `cg_borrowed_sequence`, `cg_fresh_aggregate_expr`, `cg_call_sroa_return`, `cg_temp_node_pins`, `cg_terminal` |

Focused checks exercised 56,276 returns and 1,907 expected traps in the
original compiler module. They rejected 74 changed IRs and 39 changed
Wasm bodies. [Named result expressions](contracts.md#naming-a-repeated-result-expression)
allow repeated parts of a law to share a definition in the plan. The
checked receipts contain the expanded expressions.

The clean build took 563 seconds and full replay took another 713 with
five workers. Replay included 264 runtime cases, five compiled programs
and a compiler self-build. M0 through M6 passed, as did the report,
emission and specialization mutation suites. Of 320 projections, six
await body proofs. Five of those decode in this snapshot. The remaining
one, `expansion_query`, returns an integer after checking static text.
The [queue](coverage-plan.md) includes all six among the remaining bodies.

## Packed values and signed table arguments

At `9245d67`, Gooxedo replayed **305 of 2,803** functions (10.88%) on
`goose-to-wasm` commit `2ac9298`. **2,498 remain unverified**. All 299
previous proofs passed. The run covered 169 bodies without source entry
conditions and 136 with them. Of 238 captured pairs, 155 are unconditional,
59 have matching conditions and 24 refer to specializations.

| Proofs since 299 | Behavior checked |
|---|---|
| `life_assume_meta` | Pack the lifetime flags and identifier into a signed i32 result. |
| `cg_memo_write`, `cg_memo_set` | Check the frozen path, tag selection and packed row update, including the returned flag. |
| `check_constant_wrap` | Apply the correct signed or unsigned narrowing for integer type IDs and preserve the other values. |
| `wchk_op_bucket_key` | Check both u64 results of the operator key, including their order. |
| `cc_function_result` | Widen a signed node field before the type lookup and return the element only for a function type. |

Full replay passed 264 runtime cases, five compiled programs, a compiler
self-build and M0 through M6. The compiler report, emission and specialization
mutation suites passed. Source projection reached 320 declarations.
Of the 15 projected bodies outside replay, 14 decode successfully and
[`expansion_query`](https://github.com/mewhhaha/goose-formal/issues/82)
needs a static read that returns a scalar.

## Parser and guarded table lookups

At `c467524`, Gooxedo replayed **299 of 2,803** functions (10.67%) on
`goose-to-wasm` commit `2ac9298`. **2,504 remain unverified**. All 295
prior proofs passed. Of the 299, 167 have no source entry condition and
132 have one. Of 234 captured call pairs, 152 are unconditional, 58
have matching entry conditions and 24 refer to specialized bodies.

| Proofs since 292 | Behavior checked |
|---|---|
| `source_blessed`, `parse_at_const_assert`, `parse_trusted` | Check token text, lookahead and short-circuiting through inlined Wasm comparisons and linked helpers. |
| `check_index_value`, `opt_branch_cold` | Follow the shared fallback after a conditional return. |
| `opt_print_arg_pure`, `wchk_type_is_unlaid` | Check signed lower and upper bounds. Require valid declaration indices only on the paths that read them. |

The full run passed M0 through M6, 264 runtime cases and five compiled
programs. The hosted compiler reproduced the checked IR, function
bindings and Wasm. Of 300 source projections, the remaining one is
[`wchk_op_bucket_key`](https://github.com/mewhhaha/goose-formal/issues/64).
The Wasm signature check stops at its pair of u64 results.

## Token lookups and byte dispatch

At `865ed6e`, a full replay on `goose-to-wasm` commit `2ac9298` covered
**292 of 2,803** compiler functions (10.42%). **2,511 remain unverified**.
All 284 previous proofs passed. Projection accepted 296 declarations.
Of the 292 proofs, 166 have no source entry condition and 126 have one.
The 220 captured call pairs include 150 unconditional pairs, 52 with
matching entry conditions and 18 specializations.

| New proof | Behavior checked |
|---|---|
| `check_reference_kind` | Follow the linked nodes and classify the reference. |
| `cc_physical_load_name`, `opt_array_element` | Choose exact load-name bytes and resolve a guarded array lookup. |
| `life_paged_get`, `life_par_sr_get`, `life_par_ss_get` | Resolve a signed index against page and pool slices. Check which record fields each wrapper forwards. |
| `source_shader_stage`, `cc_parallel_range_name` | Check all three stage literals, nine dispatch names, returned views and defaults. |

The compiler run checked 264 runtime cases and five compiled programs.
The hosted self-build reproduced the checked IR, bindings and Wasm.
M0 through M6 passed. The [layout equations](implementation-plan.md#checking-the-layout-equations-on-a-compiler-build)
are checked separately and add no compiler body credit.

## Type layout cache writes

At `cfc6bf7`, Gooxedo replayed **284 of 2,803** functions (10.13%) on
`goose-to-wasm` commit `2ac9298`. **2,519 remain unverified**. Source
projection accepted 294. All prior proofs survived. Of the 284, 163
require no source entry condition and 121 require one. The 214 captured
call pairs include 148 unconditional pairs, 50 with matching entry
conditions and 16 specializations.

The new proofs cover `cc_memo_prepare`, `cc_memo_set2` and
`cc_memo_set_bool`. They specify the [complete revised table](trust.md#editing-a-column-without-appending).
The numeric and Boolean setters passed 9,324 and 2,664 focused writes,
respectively. Nine altered IR projections and eight type-correct edits of
the optimized setters failed. Recompiling with a one-bit mask or reversed
Boolean encoding failed the source law in each case.

The build took 459 seconds and full replay took 509 seconds with six
workers alongside other jobs. Both checked 264 runtime cases, five
compiled programs and a hosted self-build. M0 through M6 passed.
[Separate layout checks](implementation-plan.md#checking-the-layout-equations-on-a-compiler-build)
cover the ranked equations and exercise the two M7 routines on the
compiler's type graph. Neither recursive routine counts toward the 284.

## Saturating flag fields and the minimum specialization

At `adb697d`, full replay checked **281 of 2,803** functions (10.02%)
on `goose-to-wasm` commit `2ac9298`. **2,522 remain unverified**. The
projection accepted 289. All previous proofs survived and all four
[M6 requirements](implementation-plan.md#milestones-and-acceptance-criteria)
passed. Of these 281 proofs, 163 have no source entry condition and 118
have one. The 211 captured call pairs include 148 unconditional pairs,
47 with matching preconditions and 16 specializations.

The [flag law](../examples/packing/hflags/LAWS.bend) requires nonnegative
signed i64 counts of raw appends, owner indexes and owner mutations.
It proves that each pair of bits at offsets 4, 6 and 8 encodes zero,
one or at least two. The other ten low bits carry independent flags
and the two format bits. Bits 16 through 31 are zero. The execution
proof compares the actual optimized body to the wrapping semantics.

The generic `min<i64>` instance also has a [separate proof](../trusted/min_i64.bend).
It compares signed arguments for all values of the hidden i32 argument.
The replay checks the template, instance and 36 instruction bytes at
function 2930. This instance adds a call pair without changing the
declaration count. A reversed comparison, a different template and a
missing proof failed the specialization checks.

The compiler check took 400 seconds and full replay took 792 seconds
with eight workers alongside other jobs. Both checked 264 runtime
cases, the hosted self-build and five program builds. The compiler IR
and Wasm hashes were unchanged. The focused flag test compared 128,000
executions and checked unchanged memory and stack state. Moving a field
by one bit or raising the saturation threshold to three failed the
source law. Five type-correct edits of the emitted instructions also
failed the execution proof.

## Node traversal and mutation

At `28852e7`, Gooxedo replayed **280 of 2,803** functions (9.99%) on
`goose-to-wasm` commit `2ac9298`. **2,523 remain unverified**. Source
projection accepted 288. All earlier proofs were retained. Of the 280,
163 require no source entry condition and 117 require one. The 210
captured direct call pairs retain the same breakdown as at 278. The
[Wasm storage assumptions](trust.md) apply throughout.

- [`check_place_root`](../examples/tables/place) follows the left
  operand of members, indexing, slicing and unary expressions. It
  returns the symbol of a name or −2 at any other terminal. The
  condition requires a valid, terminating path only along the links read.
- [`append_child`](../examples/links/child) leaves the table unchanged
  for a negative child. Otherwise it writes the first link or updates
  the previous tail, follows the child's chain and publishes the new
  last index. The law specifies the entire table. Its condition checks
  the path **after** the initial store, because writing the link can
  introduce a cycle. The proof covers aliases that satisfy this condition.

The [M5 checks](implementation-plan.md#milestones-and-acceptance-criteria)
passed with the same checked IR and optimized compiler bytes as at 278.
The build took 511 seconds and full replay took 887 seconds with eight
workers while other jobs were running. The check included 264 runtime
cases, five compiled programs and a hosted self-build matching checked
IR, bindings and Wasm. The focused append test compared 633 memory states
and rejected twelve modified IR projections and six type-correct edits
of the emitted instructions. Replacing the parent's last link with its
first link in the compiler source failed the agreement proof.

## Address opcodes and control words

The [compiler plan](../examples/compiler.json) at `142bc3c` proved
**278 of 2,803** functions (9.92%) on `goose-to-wasm` commit `2ac9298`.
**2,525 remain unverified**. The source projection accepted 285
functions. Full replay retained all 275 previous proofs and passed the
[acceptance checks](implementation-plan.md) through M4. Of the 278
proofs, 163 have no source entry condition and 115 have one. The Wasm
storage assumptions still apply.
The [compiler check](../GUIDE.md#verify-parts-of-the-compiler) accounted
for 210 captured caller–callee pairs. Of these, 148 directly use
unconditional proofs, 47 match entry conditions and 15 use two checked
specializations of `same_bytes`.

[`wa_op`](wasm.md#choosing-address-instructions) maps every signed opcode
input to the correct byte in narrow and wide modes.
[`wc_load` and `wc_store`](wasm.md#writing-instructions-with-immediates)
prove the opcode, alignment, scaled offset encoding and preserved buffer
prefix. The word index must be nonnegative and below 2³⁰ in narrow mode
or 2⁶⁰ in wide mode. The three writers have 133 distinct direct callers
in the compiler tree. All 133 still need body proofs.

The [writer](../tests/control_words.py), [list](../tests/list_links.py)
and [event](../tests/events.py) tests checked 5,016 runtime cases in
this build and rejected 58 changes to checked IR and 52 type-correct
edits to Wasm instructions. [Compiler regressions](../tests/compiler.py)
include swapping `local.get` for `local.set` and ending the wide arithmetic
range at 0x77. The latter fails the Bend emission law because 0x78 should
map to 0x8a for a wide rotate-right.

The verified compiler bodies, startup check, self-build and program
comparisons used one optimized Wasm library. Self-compilation reproduced
the checked IR, 3,161 ordered function bindings and all 12,213,657 bytes
of Wasm (SHA-256 `573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7`).
The following run includes the default arithmetic example and four extra
libraries. The standard library import exercises source-path agreement.
With eight workers, this run took 447 seconds. Full replay and coverage
measurement took another 469 seconds. Keep the generated source for
replay. From the repository root, run

```sh
mkdir -p build
work=$(mktemp -d build/programs-XXXXXXXX)
{ printf 'import std;\n'; cat examples/gate/gate.goose; } > "$work/stdlib.goose"
GOOXEDO_JOBS=8 ./gooxedo compiler ../goose-to-wasm --all-planned --self-compile \
  --program examples/gate/gate.goose examples/gate/plan.json \
  --program examples/linked/lookup.goose examples/linked/plan.json \
  --program "$work/stdlib.goose" examples/gate/plan.json \
  --program examples/links/list.goose examples/links/plan.json
```

Use the final report path for the full replay command at the top of
this page. Program checks cover all 12 entry-file functions across
the five libraries. Imported standard library bodies are outside that
count. Agreement on these programs cannot rule out a compiler bug shared
by the native and Wasm builds. To repeat the regression tests against
that build, set `report` to the same `compiler-check.json` path and run

```sh
module=$(jq -r '.compiler' "$report")
python3 tests/compiler.py "$report"
python3 tests/control_words.py "$module"
python3 tests/list_links.py "$module"
python3 tests/events.py "$module"
```

## Linked list writes

Full replay at `fe4c143` checked **275 of 2,803** functions (9.81%).
At this checkpoint 2,528 remained unverified. The projection accepted 282 functions.
Of the 275 proved bodies, 162 have no source entry condition and 113 have
one. All 273 earlier proofs were retained. All gates through M4 passed.

The [two new proofs](../examples/links) check the existing tail and
the list endpoints. `parse_link` leaves the whole state unchanged for
a negative node. `check_list_push` preserves the old rows except for
the previous tail's link and appends a row whose link is −1.
[Tests](../tests/list_links.py) checked 64 executions and rejected
18 changes to checked IR and 12 changes to Wasm instructions.

The [compiler check](../GUIDE.md#verify-parts-of-the-compiler) used the
same optimized library for all 275 proofs, the 264 emission cases,
and self-compilation. It matched 47 conditional and 139 unconditional
direct pairs, plus 15 via verified specializations. The Wasm build
reproduced the native build's checked IR, 3,161 ordered function
bindings and all 12,213,657 bytes of the compiler library.

`type_link` joined later. It inserts a row into the ordered chain of its
hash bucket and is the first proof that stores to two tables in one run. The
numbers above predate it.

`type_index_sync` calls it to rebuild and extend a hash index. This is the
first proof of a loop that calls a function with stores to several tables,
and the first in which one table is cleared, enlarged and assigned in the
same run.

`type_find` calls `type_index_sync`. It is the first proof of a caller of a
rebuild, and reuses the proof of the callee.

## Compiler events and node links

Full replay at `c2c4e89` checked **273 of 2,803** functions (9.74%).
**2,530 remain unverified**. The projection accepted 280 functions. Of
the 273 proved bodies, 162 have no source entry condition and 111 have
one. The replay retained all 271 earlier proofs and passed M0–M3.

The [six event proofs](../examples/events) cover `cg_record`,
`cg_control`, `cg_get`, `cg_set`, `cg_save` and `cg_tee`. They check
the enabled and disabled paths, including the offset recorded before
emission, opcode and operand. The last two also prove the allocated
slot, the new local type and the returned index. The [runtime
checks](../tests/events.mjs) exercise 264 cases per optimization level.
The [mutation tests](../tests/events.py) change captured IR and re-encode
edited Wasm instructions to check the execution theorems.

The two later [M1 caller proofs](implementation-plan.md#m1-callers)
use a read-only table while appending nodes. `coro_frame_field` gets
the identifier token from a symbol and links a member to that identifier.
`operation_leaf_binary` conditionally reads a type, substitutes the
reference equality operator, and chooses unary or binary construction.
The [runtime oracle](../tests/row_push.mjs) checks 54 cases across the
two callers. The scratch check now follows frameless wrappers through
branches and linked calls. Both use a shared 64-byte frame reservation.

The manifest reports 139 unconditional pairs, 47 matched requirements
and 15 calls outside the top-level plan. The
[compiler command](../GUIDE.md#verify-parts-of-the-compiler) also checks
the two generated `same_bytes` variants used by those 15 calls. That
accounts for all 201 captured pairs. It does not cover callers outside
the plan. Both edited length comparisons failed the specialization check.

## Packed record growth

Full replay of the `2376655` batch at `668a728` checked **265 of 2,803**
implemented functions (9.45%). **2,538 remain unverified**. Source projection accepted 274
functions, leaving nine without proofs. Of the 265 proofs, 162 have no
source entry condition and 103 have one. All 251 earlier proofs retained
identical laws, entry conditions, models, targets, captures and checked
rows. The checked IR and optimized Wasm were byte-identical to the
previous build. Each new proof is unconditional at source entry. The
captured call counts also stayed the same, with 122 unconditional pairs,
36 matching conditional pairs and 15 outside the plan. The specialization
audit rejected both changed `same_bytes` comparisons.

All 14 [record helpers](../examples/grow_record.json) passed at `-O0` and
`-O2`. Together with the [seven scalar helpers](#scalar-array-growth), this
covers all [21 constant-fill loops](#reserved-growth). The [execution
proof](../examples/grow_record/BACKEND.bend) checks the source row against
a fresh scratch frame on each push and uses the same [induction](../src/Shortfall.bend)
as the scalar proof. Rows range from 8 to 122 bytes. The [storage and
frame assumptions](trust.md#growing-a-record-array) apply even to helpers
without source entry conditions.

The [runtime comparison](../tests/wasm.mjs) passed 27 cases per helper
at each level, **756 calls** in total. These include negative and
already-satisfied requests, exact and extra capacity and 8,192 pushes.
At `-O2`, the [mutation checks](../tests/grow32.py) rejected 68 changes
to the source projection and 14 altered reservation strides. Bend
rejected all 112 type-correct changes to the loop bodies after the
changed instructions were quoted again. The [capacity proof](../tests/grow_record.bend)
excluded successful execution with a positive shortage of whole rows
for each optimized helper.

## Scalar array growth

Full replay at `abee991` checked **251 of 2,803** implemented functions
(8.95%). At this checkpoint 2,552 remained unverified. Source projection
accepted 260 functions, leaving nine without proofs. Of the 251 proofs,
148 had no source entry condition and 103 had one. All 246 earlier proofs retained
identical laws, contracts and checked rows. Only the two i32 growth
helpers changed their generated models, captures and targets. They use
the new scalar expression name and declare a four-byte stride. The
checked module and compiled Wasm were byte-identical to the previous run.

All seven scalar helpers passed focused full replay at both `-O0` and
`-O2`. The [batch](../examples/grow32.json) uses the same
[induction](../examples/grow32/BACKEND.bend) for every width. The
five new helpers have no source entry conditions. The [reserved
pool assumptions](trust.md#growing-a-scalar-array) apply to all seven.

| Element | Helpers | Store | Cursor advance |
|---|---|---|---:|
| u8 | `gp_grow_u8`, `gp_grow_opt_u8` | `i32.store8` | 1 byte |
| i32 | `gp_grow_opt_i32`, `gp_grow_cc_names` | `i32.store` | 4 bytes |
| i64 | `gp_grow_check_scope_column`, `gp_grow_opt_proofs`, `gp_grow_cg_symbol_ids` | `i64.store` | 8 bytes |

The [runtime checks](../tests/wasm.mjs) passed 378 cases across both
builds, including negative requests and 8,192 pushes. At `-O2`, the
[mutation checks](../tests/grow32.py) rejected 28 altered source
projections and seven changed reservation strides. Bend rejected 58
type-correct changes to the loop instructions, including both directions
of the swap between `i32.store8` and `i32.store`. The [capacity proof](../tests/grow32.bend)
ruled out success for any positive shortage of whole elements in each
of the seven optimized bodies.

## i32 array growth

Full replay at `4d44124` checked **246 of 2,803** implemented functions
(8.78%). At this checkpoint 2,557 remained unverified. Source projection
accepted 255 functions, leaving nine without proofs. Of the 246 proofs,
143 had no
source entry condition and 103 had one. All 244 earlier proofs retained
identical laws, contracts, models, checked rows, captured expressions
and Wasm targets. The two new functions also passed a focused full
replay at `-O0`.

The [shared execution proof](../examples/grow32/BACKEND.bend) covers
`gp_grow_opt_i32` and `gp_grow_cc_names`. Both 253-byte optimized
instruction sequences have their own encoding, linkage, translation,
execution and compiled agreement checks. The `one` lemma executes the
decoded loop body at any length and signed request. The `all` lemma
uses the number of missing elements as its decreasing measure and
requires a final guard check even when that number is zero.

The [tests](../tests/grow32.py) exercised 27 runtime cases per helper
at each optimization level, including the minimum signed request and
8,192 pushes in a single call. At `-O2` they also changed the guard,
parameter and fill value in the captured IR and the stride in each
receipt. Bend rejected eight type-correct instruction mutations per
function after the mutated bytes and instruction trees were updated
together. The [capacity proof](../tests/grow32.bend) checks arbitrary
shortages under the [execution model](trust.md#growing-a-scalar-array).

## Records passed by value

Full replay at `1a17744` checked **244 of 2,803** implemented functions
(8.70%). At this checkpoint 2,559 remained unverified. Source projection
accepted 253 functions, leaving nine projected bodies without proofs.
Of the 244 proofs, 141 had no source entry condition and 103 had one.

The [two new proofs](../examples/row_push/arguments) check the returned
index and the entire updated table. `parse_append_node` copies all 14
fields of a Node and `add_type` copies all 28 fields of a Type. Both
require a [valid, disjoint argument and reserved row](trust.md#saved-indices-and-table-updates).
See [the focused checks and caller results](coverage-plan.md#turn-two-examples-into-a-family).

All 242 earlier proofs retained identical laws, models, checked IR rows,
captured expressions and Wasm targets. All 103 contract files also
matched. The two new bodies add no captured calls. The inventory still
has 122 unconditional pairs, 36 matching conditional pairs and 15 pairs
outside the plan involving two `same_bytes` specializations.

## Static byte views

Full replay with the proof plan at `b1db6e9` checked **242 of 2,803**
implemented functions (8.63%). At that point 2,561 remained unverified.
Of the 242 proofs, 139 had no source entry condition and 103 had one.
Source projection accepted 251 functions. Nine still needed proofs.

The three [exact text laws](../examples/static_views) cover
`check_const_what`, `check_const_kind_name` and `cg_host_name`. They
check the sequence of returned bytes for every input, including unknown
integer IDs. See the [limits on returned views](trust.md#parser-lookahead-and-keyword-bytes).
The new functions introduce no calls. All 229 members from M1 retain
their law files, contracts, models, captured expressions and Wasm targets.

## M2 and M3 coverage

The [first ten proofs](coverage-plan.md#results-from-the-first-ten)
passed full replay at `0073025`. The two
[signed slice readers](../examples/integer_slices) cover i32 sign
extension and i64 root decoding. The eight
[lookahead proofs](../examples/lookahead/plan.json) cover explicit
offsets, omitted offsets, EOF, identifier matching and five keyword
predicates. The 239 proofs include 136 without entry conditions and
103 with entry conditions. The number of bodies blocked in a callee
fell from 373 at M1 to 350.

The 239-body manifest records 122 unconditional call pairs, 36 matching
conditional pairs and 15 pairs reaching two generated byte-slice
specializations. [A separate check](../tools/specializations.py)
matches both specializations to `same_bytes`. These generated bodies
do not increase the number of verified top-level functions.

## M1 coverage

Full replay at `6b583b4` checked **229 of 2,803 bodies**, leaving
**2,574**. Of the 229, 135 have no source entry condition and 94 have
one. Twenty conditional call pairs have matching rules.

The [M1 proofs](implementation-plan.md#m1--first-delivery) cover
`new_node`, `parse_node`, `life_new_set` and `cg_local`. The
[caller proofs](implementation-plan.md#m1-callers) add nine wrappers
around `new_node` and one around `parse_node`. The M1 replay retains
all 228 previous proofs and adds
[`parse_coro_state_field`](../examples/row_push/state_field). Its proof
checks the conditions of all three inlined calls, the complete table
and the returned index of the last member.

The source projection accepts 231 functions, including 12 of the original
29 callers. Of those 12, only `coro_frame_field` and
`operation_leaf_binary` still lack full proofs. Failures inside a callee
fell from 395 at M0 to 373.

The [storage assumptions](trust.md#saved-indices-and-table-updates)
apply separately. The backlog below retains the original M0 categories
so the milestone checker can detect regressions.

## Unverified functions by category

[Download the per-function backlog](backlog.csv) for the
[clean replay](#reproduction-from-a-clean-checkout) of compiler revision
[`2ac9298`](https://github.com/mewhhaha/goose-to-wasm/tree/2ac92981326333b71a1e6b3c911c69171c149cca).
Of 2,803 declarations, 215 replayed and 2,588 stopped during source
projection. Each missing function appears once, grouped by the first
operation the verifier could not handle. These diagnostics describe
coverage gaps. They do not establish a compiler defect.

See the [implementation plan](implementation-plan.md) for milestones,
acceptance tests and commands to measure progress against this snapshot.

| First failure | Local | In a callee | Total | Share of missing |
|---|---:|---:|---:|---:|
| Writable records and field updates | 582 | 20 | 602 | 23.3% |
| Unsupported types | 398 | 13 | 411 | 15.9% |
| Statements and void actions | 269 | 118 | 387 | 15.0% |
| Other record and reference constraints | 320 | 38 | 358 | 13.8% |
| Loops, tables and indexing | 232 | 72 | 304 | 11.7% |
| Expressions, conversions and arithmetic | 140 | 67 | 207 | 8.0% |
| Calls, recursion, branches and returns | 156 | 49 | 205 | 7.9% |
| Buffers, byte literals and writers | 94 | 18 | 112 | 4.3% |
| Source syntax | 2 | 0 | 2 | 0.1% |
| **Total** | **2,193** | **395** | **2,588** | **100%** |

The three largest files are `codegen.goose` (575), `checker_lifetimes.goose`
(568) and `checker.goose` (502). Together they account for 63.6% of the gap.

In the CSV, `root_id` identifies the function being verified.
`blocker_id` and `first_blocker` identify where projection stopped, possibly
several calls deeper. Sort by `other_functions_blocked_here` to find
shared failures. The two direct call counts use distinct named edges
from the manifest. Filtering for zero `unverified_direct_callees` yields
563 candidates, which can still require builtins and new proof rules.
`detail` gives the type, statement token or action kind for three broad
diagnostics. IDs refer to checked IR SHA-256
`41579d02ed974abde17a8efe17ef100798a313d655e15e0449c7d651a7562c3e`.

### Priorities for increasing replay coverage

The following estimates refer to M0. For the order after M1, see the
[current coverage plan](coverage-plan.md) and its reproducible queue.

1. **Prove append and return the old index** (medium effort estimate).
   `new_node` and `parse_node` save the length, push a constructed node
   and return the saved length. They have 72 and 36 unverified direct
   callers respectively. Only 17 and 4 other functions currently stop
   inside them. Retest those 21 plus the two helpers first. Extend the
   same rule to `life_new_set` and the offset index in `cg_local` to
   reach 33 of the 38 first failures at `push`. Prove initialization,
   preservation of earlier elements, growth behavior and the returned
   index in both source and Wasm. This narrow rule excludes conditional
   appends such as `cg_record`, where 15 other functions stop.
2. **Support typed read-only slices** (medium effort estimate).
   The 411 type failures comprise 194 references, 148 slices and 69
   records passed by value. Start with `const i32[:]` and `const i64[:]`,
   each responsible for 34 failures. Of these 68, 22 have no unverified
   named direct callee. Prove load width, signedness, stride and bounds.
   Functions using unsupported loops may still fail after that change.
3. **Track each borrowed object across calls and updates** (high effort
   estimate). The two record and reference categories cover 960 first
   failures. Start with the [450 writable-record cases](#writable-records).
   Trying each possible destination got zero through projection.
   With the first destination, 317 next hit a void action and 63 a table
   access. Include local bindings and table reads in the first experiment.
   Across the whole backlog, 133 of 199 failures expecting a void action
   are local bindings. Extending this to multiple simultaneous writes
   requires proving which objects can alias and which remain unchanged
   across branches and calls.

`cc_size_class` is the largest individual blocker by this measure
(25 other functions). Its recursion, field traversal and memo table
writes make it a useful integration case once those capabilities exist.
All target counts above are sets to retest. Only a new full replay
can establish a coverage gain.

## Source and checked IR

`./gooxedo frontend --source "$src/main.goose" --tree "$src" --json`
checked all 2,803 selfhost signatures across 27 loaded files. The saved
module from the 213-function replay gave an identical report, including
input hashes. This is a separate measurement from body verification.

| What the checker compared | Count |
|---|---:|
| Parameters and results | 10,090 and 1,603 |
| Selfhost records, including 15 root records | 340 |
| Fields, including seven in two imported records | 3,491 |
| Uses bound to a parameter of the enclosing function | 92,735 |
| Record member references checked against their receiver and field type | 75,185 |
| Array and slice indices with integer index and matching element type | 20,587 |
| Named calls to ordinary declarations and specializations | 33,255 and 574 |
| Arguments compared with the selected signatures | 92,961 |
| Calls to functions with default parameters | 1,999 |
| Calls where the compiler filled in missing arguments | 1,212 |
| Inserted arguments and their implicit record fields | 1,452 and 60 |

The [default-argument check](../trusted/arguments.py) counts supplied
arguments in the source, ignoring delimiters inside expressions. Each
supplied argument must have its root token in the corresponding span.
Each inserted argument must match the declared initializer, including
the type, token, unary operand and any fields added for an empty record
constructor. The pinned compiler uses 767 Boolean, 656 integer, 21 string,
six record and two null defaults. The audit checks the copies and positions.
Proving evaluation of a supplied expression still requires the body check.

These are IR occurrences, so copies of a source expression can count
more than once. These checks start from the nodes present in the dump,
so an expression that the compiler dropped would not be counted. The
[body comparison](#body-expressions) covers that case. The older
checks cover the shape of admitted conversions, including 11 optional
parameter reference narrowings. The separate [non-null path
check](#non-null-paths) tests the conditions for these uses. Bounds,
argument values and overload selection remain separate work.
Six result types acquired a read-only qualifier.

The checker reports 10,867 builtin names, 441 external calls and 113
untyped calls separately. It also distinguishes 6,140 array methods
and 941 untyped accesses from typed field references and indices.
No execution claim follows from these counts.

### Body expressions

`--bodies` parses every function body from the source bytes with a
[separate parser](../trusted/bodies.py) and walks the result together
with the checked tree. It does the same with global variables. All 2,803
bodies, 47 specialized copies and 868 variables match:

| Compared | Count |
|---|---:|
| Expressions and statements | 577,323 |
| Written types | 14,327 |
| Added dereferences and references | 64,223 and 5,762 |
| Added record fields and default arguments | 9,755 and 1,452 |
| Added returns at the end of procedures | 596 |
| Records with fields out of declaration order | 12 |
| Dropped statements after an endless loop | 8 |
| Folded complements of a literal | 4 |
| Comparisons of byte views through a generated loop | 17 |
| Calls of `embed_file` that became a string | 19 |

Apart from the dropped statements, each source expression needs exactly
one node at its position, with the same operator, literal, number of
operands and order. Jumps must name the loop that they leave and returns
the enclosing function. A template that was not copied has no such
targets yet, and its nodes must say so. Nodes that the checker adds are accepted only in the
forms in the table. A specialized copy must keep the parameters, defaults,
written result types and flags of its template. A node may not be used
twice or keep an extra child.

[The test](../tests/bodies.py) changes the kind, token, payload and links
of each node in a small program one at a time, with a selection of its
flags and the target of each jump. This includes copies and the generated
comparison. It also changes the source under an
unchanged tree, the types of nodes and several nodes together. For
[small functions](../tests/widths.goose) it tries every choice among three integer
types for the operators and variables. All of these are rejected
apart from changes without an effect and one flag. The flag that marks a proven bound is a claim of the
checker. An added return at the end of a procedure has no effect. Some
nodes have several valid types, and the test accepts these: a constant
before or after its conversion, a value converted inside or outside its
block, a borrow that is const where only a read follows, and a new
reference marked as optional.

The same flag [checks the type](../trusted/typed.py) of each of the
662,025 nodes in these bodies, variables and the generated comparison,
without the four templates that have no
types before they are copied. A type must follow from the operands, the
declarations and the place where the value goes:

| Checked | Count |
|---|---:|
| Integers widened without loss | 7,224 |
| Constants that fit a narrower type | 2,738 |
| Integers converted to floating point | 4 |
| Arrays and slices borrowed as slices | 1,360 |
| References borrowed as const or optional | 644 |
| Optional references narrowed after a test | 94 |
| Builtin calls with a rule for their arguments and result | 10,870 |
| Parameters that a copy takes as const | 40 |

No other conversion of a value to its destination is accepted. The type
of an operator is computed from its operands, as the wider of their two
types. A conditional without a wanted type has the widest type of its
branches, and an array the type of its first element. Literals, and
shifts, complements and conditionals of literals, take the type of the
other operand or of the destination. Without either, they are `i64`.
These rules cover the selfhost and not the whole language. The check
refuses the [forms](../tests/unsupported.goose) where the compiler's
choice depends on more, such as an array literal inside another
expression, a shifted literal in only one branch, a narrow operand
beside a global constant without a written type, a division of
literals, or a call where several overloads fit the arguments. It also
refuses a floating-point value times a literal.
Written types are resolved by name, and the type arguments of a copy must
agree everywhere in its signature and body and follow from the arguments
that the source of the call has. A call must name its declaration. If several declarations
share that name, as `read_file` in the library, the chosen one must take
each argument with its exact type, and no other one may. An inferred variable holds a copy of
what a reference points to, except for growing arrays, which stay
borrowed. It may hold an optional reference only from a call, a field or
a name that is not compared with null anywhere. Labels must name the
fields that they fill, a record must have the type that it names, and
global variables must keep their order. A reference that may be null cannot be read through. A function
with a result cannot reach its end without one.
Assignments need a variable declared with `var`, a field or an
element, and no const borrow on the way. The compiler accepts more: it
lets a function change a scalar `let` through a reference, which the
selfhost never does.

The parser, the list of accepted additions, the type rules and the
meaning of each node kind are trusted. The [binding check](#lexical-variable-lookup)
covers which declaration a name stands for, and the [path check](#non-null-paths)
covers whether each narrowed reference was tested. Lifetimes are not
covered. The content of an embedded file is not compared, because the
dump does not name the file. Nor are the types of default values and of
functions in the library. The dump keeps only the
digits in front of the point of a floating literal, so its bits are not
compared. The checker's flags for checked nodes, reference context,
tail position, reachability and divergence are trusted as well, as are
`coerced_type`, `captures`, `aux`, `scope` and `origin`. Dropped statements are parsed but not compared with anything.
Syntax that the selfhost does not use is refused, for example `match`,
`defer`, a loop with a value, statements after `return`, `!=` on byte
views and a final expression that returns a value from a function.

### Lexer and parser

The [integer check](../GUIDE.md#integer-literals-in-the-lexer)
matched 36,281 decimal, 3,700 hexadecimal and 614 byte spellings to
49,152 integer nodes in the 27 selfhost files, including 2,365 untyped
nodes. The four arithmetic proofs replayed at each optimization level.
The runtime test passed all 40,595 spellings and 27 boundary cases,
including six overflow diagnostics, in each Wasm build. It exposes
`lex_tokens` and runs the global initializers with the final driver
call replaced by no-ops. It supplies disjoint preallocated storage.
These checks do not increase the count of verified function bodies.

All 27 selfhost token streams matched through EOF, including 1,129,745
rows, with 31 generated rows separately identified. The keyword filter
has 46 checked entries. The [operator check](../GUIDE.md#binary-operator-precedence)
matched 57,919 binary nodes at 57,342 source positions. It checked
15,239 left and 13,055 right children against 30 precedence rules.
4,751 direct edges across different enclosing delimiters were excluded
from that comparison.

Both levels passed 11,960 keyword comparisons, 921,102 punctuation
comparisons and 261 precedence lookups. The [Wasm harness](../tests/keywords.mjs)
runs the initializer with only the final call to the compiler driver
disabled and checks the resulting table. [Negative cases](../tests/precedence.py)
include a wrong upper guard, subtraction, branch depth, table byte and
equal-precedence right child. These checks cover separate parts of
tokenization and parsing and add no full-body receipts.

### Wasm32 signatures

The `--wasm` pass matched **2,799 ordinary declarations and 47
specializations** at both `-O0` and `-O2`. Four generic templates have
no standalone body. The initial comparison using only source arguments
missed 61 signatures. All required a trailing destination pointer for a
record result. The revised check includes that pointer in both builds.
Both modules had the same indices and signatures for all 2,846 entries.
Instruction bytes matched for 542. The remaining 2,304 require separate
behavioral evidence for each build.

Bend checked **680 distinct ABI comparisons** covering all 2,846
signatures in each build. Grouping by both Goose and Wasm type lists
allows declarations to share evidence only when both sides agree.
A test removed the destination pointer of a record-returning function.
Bend rejected the changed slot list. A second test paired source taking
an i64 with a valid module taking an i32. The signature check rejected
the pairing.

The check derives indices in the pinned compiler's collection order
from checked, reachable, non-generic, non-extern function nodes. It
does not consult `Stats.json`. It also compares the indices in a saved
module receipt when supplied. This relies on the IR flags, order and
the Wasm section reader. The [next check](#calls-between-functions)
looks for private functions in the wrong place. Captures, alternate aggregate
return conventions and Wasm64 are outside this profile. Each build
also has 44 imports, 175 ordinary bodies outside the selected tree
and 28 additional bodies outside this signature comparison.

### Calls between functions

`--wasm` and every module or coverage receipt also [compare the direct
calls](../trusted/linkage.py) of all function bodies with the checked
source, whether or not a proof covers them. The checker walks each body
with its own opcode table and rejects any encoding outside it. At `-O0` a
body must call the source functions and host imports in source order. It
matched all 34,507 calls of the 3,021 selfhost functions. At `-O1` and
`-O2` inlining moves calls to other bodies. There a body may call only
what its source can reach, and a missing call goes unnoticed. This holds
for all 25,092 remaining calls at `-O2`. Each build takes about two seconds.

Runtime helpers may not call source functions or externs. The exception is
the `_start` wrapper, which may call only the global initializers and then
`main`. Their order is not checked. Every exported source function must
have its own name and an `export` modifier. A start section, an unknown
runtime import and an extern without its import are rejected, except for
the listed externs that become instructions or helpers.

This compares the text of the bodies, not their execution. A call can sit
in code that never runs, and a changed condition goes unnoticed. Only a
body proof covers what a function does.

Each [runtime helper](../trusted/helpers.py) must have known code. The
compiler emits the same code in every module, apart from function indices
and message addresses. The checker names the callees and quotes the
messages from the initial data, then compares a digest. It knows 20
helpers, and one more shape for every way to fail. No helper may occur
twice. The lists of moved regions and mapped pages that helpers read must
start empty. The compiler has 27 helpers at both levels. This identifies a helper and does not prove what it does.
Which failure a call reports, or which helper with the same signature it
uses, is only checked where a body proof runs that call.

The 3,021 functions form 97,597 pairs with equal signatures. At `-O0` the
check notices an exchange of any pair with at least one caller, even if
all calls are updated to match and the bodies are otherwise unchanged. The other 22 pairs have no callers. At
`-O2` it misses 2,156 pairs that involve 769 functions, and another 4,876
pairs have no callers after inlining. This counts exchanges of two
functions, not longer cycles. The limit at `-O2` concerns callers without
a proof. A body proof quotes the code at the function's own index, so it
fails if another body sits there, unless both compute the same result. Of
the missed pairs 438 include a function with a proof. Four of them were
exchanged as a trial, and all four proofs failed. A test repeats this with
a small function.

[The tests](../tests/linkage.py) redirect calls, hide them in helpers and
exchange private functions in modules that still validate and keep all
signatures and exports. The check does not match calls to runtime helpers,
calls to the runtime's own imports or externs that become instructions. A module with an indirect call is rejected. So are some
valid programs. At `-O0` the compiler can repeat, move or drop a call, for
example when it converts an array argument element by element. A helper
can call a source function in programs with threads or function values. Of
the 1,507 compiler fixtures and examples that build as libraries, 142 are
rejected at `-O0` and 112 at `-O2`. Of these 63 and 104 have an unknown
helper. The compiler made it for that program, for example to convert an
array for a function value, or it belongs to a rare feature such as a
slice pool.

### Integer conversions

All 5,762 source cast positions in the optimized compiler have a checked
row. The [integer model](../GUIDE.md#integer-conversions) covers 5,729
positions in 829 functions. With specialized copies there are 5,081
ordinary and 656 wrapping integer operations. The checker excludes 33
floating conversions and 82 untyped duplicate rows. Direct calls add
5,776 integer widenings and 11 negative literal conversions.

The 42 distinct width, sign and policy proofs passed full projection
replay. [Generated Goose probes](../tests/casts.mjs) exercised each
pattern at both optimization levels. Per level, both release and debug
passed 243 result checks against BigInt arithmetic. Debug also passed
66 expected aborts. A signed widening implemented by zero extension
failed proof checking. The comparisons use separate functions compiled
for these tests. They do not execute all cast sites in the compiler.

### Floating conversions

The [rounding projection](../GUIDE.md#rounding-casts-to-floating-point)
covers the 33 explicit conversions excluded by the integer checker
and four implicit signed integer arguments. The explicit sites include
13 integer conversions, nine demotions and eleven promotions. Across
the ten containing functions both optimization levels matched all 37
sites by instruction order. The optimized compiler had two extra
conversions in function 1760, which were left unmatched.

All seven type and policy patterns also occurred as direct exported
test functions. Each of four builds (release and debug, each at both
optimization levels) passed 15,115 checks. Probes include integers
one unit either side of a rounding midpoint, all normal binary32
exponents, subnormals and overflow. A signed opcode substituted for
an unsigned conversion, ambiguous matches and two altered rounding
laws were rejected. These checks do not transfer the probe bodies'
results to the enclosing compiler functions.

### Lexical variable lookup

The optimized compiler's [binding projection](../GUIDE.md#lexical-variable-lookup)
covered 205,600 references in 2,781 source functions. These include
93,083 parameter, 90,865 local, 4,718 iterator and 16,934 global uses.
The counts include specialized copies and 49 global references copied
from field defaults. Twelve generated result temporaries are excluded.

The checker found 16,945 uses with multiple same-named candidates.
At 102 uses more than one declaration was visible. The 208 distinct
interval proofs passed replay. Assigning a use to a future binding,
a shadowed global or a sibling block failed checking. Bend also rejected
direct selection of the shadowed global. These checks cover lookup
independently of the 213 full function proofs.

### Non-null paths

The [optional reference projection](../GUIDE.md#non-null-reference-paths)
checked all 94 narrowed uses in the lexical inventory. There were 11
uses of four parameters and 83 uses of 24 immutable locals across
23 functions. The null comparison was required to be false at 29
uses and the non-null comparison true at 65. All six proofs for
the observed combinations of polarity and connective depth replayed.
A swapped arm, three altered guards, an incorrect return destination
and a reversed null test were rejected. These counts exclude other
kinds of reference access and do not establish pointer validity.

### Statement control flow

The optimized compiler's [control projection](../GUIDE.md#statement-control-flow)
covered 98,085 statement sites across 2,803 declarations. The graph
contains 20,433 statement conditionals, 1,966 while loops, 1,864 for
loops, 103 unconditional loops, 802 breaks, 967 continues and 7,978
explicit returns. The 19,764 linked standalone call sites induce 76
recursive components covering 212 functions. Sixteen components include
multiple procedures. This is a partial call graph, with 6,548 opaque
call statements and all calls inside expressions excluded.

Lowering the 920-site driver routine as a single equality exhausted
the kernel's reduction budget. Splitting at statement entries gave
40,817 fragments and 1,611 distinct kernel proofs, including all
implicit exit sites. Reassembly and replay passed on the complete tree.
The parser, checker and code generator examples also passed as whole
graphs without cuts. The tests reject a redirected break, merged
continuations, a stale slot and a recursive run short by one step.
The new graph counts are independent of the full body plan.

### Typed read projections

`make interfaces` includes `--prove-reads` at -O2. The [read proof](../src/Access.bend)
applies to 25,025 parameter-rooted scalar locations across 2,097
declarations. Of these declarations, 1,997 fall outside the 213-member
body plan. The other 23,307 scalar member or index nodes have no directly
projected parameter path in scope. This measure includes locations used
for writes and omits locals and computed receivers.

| Family along path | Locations | Typed paths | Distinct byte-read proofs | Enclosing declarations |
|---|---:|---:|---:|---:|
| Program | 10,101 | 330 | 192 | 1,317 |
| Checker | 1,860 | 220 | 202 | 227 |
| CgModule | 915 | 195 | 127 | 167 |
| All families | 25,025 | 2,707 | 1,810 | 2,097 |

Rows can overlap. These are new expression projections and model proofs.
The full-function projection and replay counts each increased by zero.
Examples include `p.nodes[i].kind` in `diagnose_at`, `c.variables[i].lin_state`
in `check_narrow_condition` and `m.batch.ext_line_toks[i]` in `cg_line`.
The [Goose probes](../tests/reads.goose) import the compiler's declarations.
[Runtime checks](../tests/reads.mjs) passed 352 calls at each optimization
level, including a double index and a comparison across two borrows.
Receipt replay rejected a substituted field identity, an equal-width type
change and a shifted offset. The independent kernel audit rejected a
changed stride. See the [representation assumptions](../GUIDE.md#nested-field-and-array-reads).

### Scalar assignment targets

At `-O2`, `--prove-writes` projects 5,156 of 15,591 assignments
through typed paths rooted at parameters. These include 4,316 simple
assignments and 840 compound updates or increments. The 1,466 typed
paths share 1,257 [store proofs](../src/Update.bend). Of 849 enclosing
functions, 844 are outside the 213 fully replayed bodies. The other
10,435 assignments include locals, aggregates and computed receivers.
These totals exclude mutation inside builtins and callees.

All seven scalar writes in `intern_ident` are represented. The two
bucket writes use a four-byte stride. The count occupies eight bytes
at offset 240 in the program frame. The two hash stores and two ID
stores use offsets 0 and 16 in a 32-byte token. Resizing the table
and proving the computed values are separate obligations.

[Runtime probes](../tests/reads.mjs) checked the whole 64 KiB test
page after each of 136 stores per optimization level. Cases included
unaligned fields, nested indexing, self-copy, disjoint rows, and an
increment. Bend rejected a one-byte field displacement, an off-by-one
index, reuse of the old address across a dereference and a purported
postcondition that retained the old payload. The [store contract](../GUIDE.md#scalar-stores-through-parameters)
states the representation and ownership assumptions.

### Reserved growth

At `d935f4e` the [row proof](../src/ArrayGrow.bend) and [instruction
encoding proof](../src/GrowCode.bend) passed at both `-O0` and `-O2`
for all **21** growth helpers. The [existing model](../src/Resize.bend)
proved the normalized loop. The new row proof connects repeated single
pushes to that result for both successful and exhausted allocations.
The source and machine payloads are independently projected.

| Element | Functions |
|---|---|
| u8 | `gp_grow_u8`, `gp_grow_opt_u8` |
| i32 | `gp_grow_opt_i32`, `gp_grow_cc_names` |
| i64 | `gp_grow_check_scope_column`, `gp_grow_opt_proofs`, `gp_grow_cg_symbol_ids` |
| Records with all-zero bytes | `gp_grow_parse_idents`, `gp_grow_parse_imports`, `gp_grow_cc_results`, `gp_grow_cg_scan_patches`, `gp_grow_cg_reqs`, `gp_grow_cg_fixups` |
| Records with nonzero bytes | `gp_grow_tokens`, `gp_grow_nodes`, `gp_grow_opt_fact_deltas`, `gp_grow_opt_body_results`, `gp_grow_cg_scan_results`, `gp_grow_cg_body_results`, `gp_grow_cg_calls`, `gp_grow_cc_edges` |

Bend reconstructed all 8,767 instruction bytes in each build. The loop
encoding covers 6,537 bytes, including the signed guard, pool checks,
frame setup, stores, cursor and length updates, back edge and frame
restoration. The [initializer proof](../src/GrowCode.bend) covers the other
2,230 bytes. It links the resolver at each call, checks the encoded
instructions and resolver body, and runs the constructor from an empty
scratch frame. The resulting bytes must match the source, including
nested defaults and fixed arrays. The [Python projector](../trusted/resize.py)
also checks these bytes. For the eight-byte scan patch, Bend checks a bulk
copy at `-O0` and an unaligned load/store pair at `-O2`.

Reproduce the checks using a compiler coverage receipt. Use
`--source ../goose-to-wasm/selfhost/main.goose --tree ../goose-to-wasm/selfhost -O0`
in place of `--receipt "$receipt"` for a fresh unoptimized build.

```sh
growth=$(./gooxedo frontend --receipt "$receipt" --prove-growth | grep '/growth.json$')
python3 tests/resize.py "$growth"
```

The [runtime comparison](../tests/resize.mjs) passed 336 successful
calls and 80 pool exhaustion checks per build.
It checks all bytes of a fresh page outside the allowed scratch frame,
with exact and excess room, unaligned addresses, negative requests,
already-long arrays and up to 257 pushes. The expected bytes come from
the source projection. Failure checks stop at the host abort with zero
or three completed pushes and up to one byte less than a full extra
slot. Four valid loop mutations and a redirected host import per build
failed the projection or statement audit. Bend separately rejected guaranteeing
success with one fewer slot than required.

These results depend on the [reserved pool contract](../GUIDE.md#constant-fill-loops).
The [mutation tests](../tests/resize.py) also bypass the Python matcher
and quote type-correct altered bytes directly. Bend rejected a nonzero
fill, unsigned guard, short copy, stale cursor, short frame, early loop
exit, wrong field value, field gap and short literal copy in each build.
The normalized exhaustion model still relies on Python, the helper
contracts and the concrete pool assumptions. The [seven scalar](#scalar-array-growth)
and [14 record](#packed-record-growth) helpers have separate execution
proofs for successful calls.
The 14 record prologues also have [page reservation proofs](../src/Pages.bend).
Each level passed 84 additional transition checks including denied growth,
pointer wrap and stack overflow. See the [stack assumptions](../GUIDE.md#constant-fill-loops).
They are tracked separately from full replay.

## Reproduction from a clean checkout

With the [pinned compiler and its standard library](platform.md) in
the sibling checkout, run these commands from a fresh Gooxedo clone
after installing the [toolchain](../GUIDE.md#prove-a-standard-library-function).

```sh
set -e
export GOOXEDO_JOBS=8
make compiler > compiler.log
receipt=$(tail -n 1 compiler.log)
python3 tools/manifest.py "$receipt" --replay full > report.json
jq .totals report.json
```

A clean clone at `a4a1494` produced and replayed all 215 members.
With the original compiler checkout at the same path, the raw
`Checked.json`, `Module.wasm`, all 215 member `Proof.bendtt` files
and the full JSON manifest were byte-identical to the earlier run
at `f346359`. The Wasm SHA-256 was
`a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74`.
The manifest includes source paths. Compiler timings and receipt
directories may vary.

This measures reproduction of the existing Wasm32 compiler plan
under the [documented assumptions](trust.md). Requiring `--complete`
still rejects 2,588 missing declarations. The [platform comparison](platform.md)
and [pass checks](passes.md) have separate commands and limitations.

## Full replay at f346359

The [compiler plan](../examples/compiler.json) passed full replay for
215 of 2,803 implemented top-level declarations. The runtime checks
also passed on all 215 Wasm bodies. These include 207 compiler routines
and eight Wasm platform fallbacks. There are 134 functions without
source entry requirements and 81 with them. Memory assumptions still
apply. The [pass map](passes.md) explains the remaining compiler
preservation obligations.

| Gooxedo revision | Projected | Source proofs | Wasm proofs | Full replays | Missing |
|---|---:|---:|---:|---:|---:|
| b0de783 | 202 | 202 | 202 | 202 | 2,601 |
| d5e4f1d | 203 | 203 | 203 | 203 | 2,600 |
| 0bc5563 | 204 | 204 | 204 | 204 | 2,599 |
| 57f76b5 | 209 | 207 | 207 | 207 | 2,596 |
| 7a0b6b4 | 211 | 211 | 211 | 211 | 2,592 |
| 8214b8e | 213 | 213 | 213 | 213 | 2,590 |
| f346359 | 215 | 215 | 215 | 215 | 2,588 |
| e97e40a | 219 | 219 | 219 | 219 | 2,584 |
| 3c10715 | 231 | 220 | 220 | 220 | 2,583 |
| 0bee6df | 231 | 225 | 225 | 225 | 2,578 |
| 6e01366 | 231 | 226 | 226 | 226 | 2,577 |
| a959d1f | 231 | 228 | 228 | 228 | 2,575 |
| 6b583b4 | 231 | 229 | 229 | 229 | 2,574 |
| 4659134 | 234 | 231 | 231 | 231 | 2,572 |
| 5d31f05 | 237 | 234 | 234 | 234 | 2,569 |
| 4efa40c | 251 | 236 | 236 | 236 | 2,567 |
| 4128b06 | 251 | 238 | 238 | 238 | 2,565 |
| 0073025 | 251 | 239 | 239 | 239 | 2,564 |
| b1db6e9 | 251 | 242 | 242 | 242 | 2,561 |
| 1a17744 | 253 | 244 | 244 | 244 | 2,559 |
| 4d44124 | 255 | 246 | 246 | 246 | 2,557 |
| abee991 | 260 | 251 | 251 | 251 | 2,552 |
| 668a728 | 274 | 265 | 265 | 265 | 2,538 |
| dc0f4a6 | 280 | 271 | 271 | 271 | 2,532 |
| c2c4e89 | 280 | 273 | 273 | 273 | 2,530 |
| fe4c143 | 282 | 275 | 275 | 275 | 2,528 |
| 142bc3c | 285 | 278 | 278 | 278 | 2,525 |
| 28852e7 | 288 | 280 | 280 | 280 | 2,523 |
| adb697d | 289 | 281 | 281 | 281 | 2,522 |
| cfc6bf7 | 294 | 284 | 284 | 284 | 2,519 |
| 865ed6e | 296 | 292 | 292 | 292 | 2,511 |
| c1695b9 | 296 | 295 | 295 | 295 | 2,508 |
| c467524 | 300 | 299 | 299 | 299 | 2,504 |
| 9245d67 | 320 | 305 | 305 | 305 | 2,498 |

At the 215-body checkpoint the captured direct calls included 116 unconditional pairs, seven
conditional pairs with matching rules and three pairs reaching a
specialization outside the plan. A failure in a callee blocked 395
declarations. See the [source predicate proofs](predicates.md) and
[resize and publication laws](../examples/tokens/same/LAWS.bend).

Wrapped unsigned subtraction and masked variable shifts admitted the
two [cache rotations](wasm.md#unsigned-rotations). Independent runtime
checks passed for 2,412 right and 8,908 left rotations at each of
`-O0` and `-O2`. Changing the complementary shift width in either
encoded body caused replay to fail. The completeness gate rejected
the plan with 2,588 declarations still missing.

### Returning branches

Among 179 declarations with the diagnostic `expected final local return`,
a probe accepting nested returning blocks reached two successful
projections. Both now have proofs. [ci_prefix](../examples/tables/image_prefix)
handles the inner return for a limited array. [gp_effective_jobs](../examples/platform/jobs)
checks the serial fallback. In the probe, 66 branches fell through,
39 encountered another unsupported statement and 16 reached recursion.
The final manifest contains 74 fall-through failures across the entire
compiler, including callers outside that sample.

### Writable records

The largest group of first failures was `expected one writable record`.
Of 450 declarations, 246 had two writable leading references, 190 had
three, four had four and ten had none. This includes `lex_separator`,
`parse_error`, `check_flow_delta` and `cg_finish_body`.

A diagnostic experiment tried each possible writable destination in
turn. **Zero of the 450 passed projection.** With the first destination,
317 reached an unsupported void action and 63 reached a table access
during an update. This experiment did not change the verifier. Allowing
more destinations alone would leave the update language as a blocker.

The next incremental experiment is to track local bindings and reads
of table rows across a scalar write to a disjoint field. That can reuse
the existing record proofs but still excludes writes through rows.
The larger change is to represent each borrowed object's identity,
live ranges and current contents throughout branches and calls.
It requires new source and Wasm semantics and frame proofs. It could
also cover the interner and multiple writable records. Neither has a
measured coverage gain yet.

## Full replay at 57f76b5

The three [memo readers](../examples/memo) from the experiment below
passed full replay together with the previous 204 functions. Of the 207
members, 129 have no source entry requirement and 78 have one. Seven
conditional pairs matched, 113 pairs reached unconditional members and
three reached a specialization outside the plan. There were 372
declarations blocked in a callee.

The source projection accepted two more functions, `life_mask_has` and
`cache_put_i32`. Neither had a proof in that build. The checked cast,
variable shift and doubling rules therefore moved five declarations
through projection, including two outside the 61 in the experiment.

## Full replay at 0bc5563

The pinned compiler and library flags below produced the same checked
IR as the 202-function plan. All 204 members passed full replay and
independent runtime checks. They comprise 197 compiler functions and
seven Wasm platform fallbacks. Of these, 129 have no source entry
condition and 75 have one. Wasm layout assumptions still apply.

Only three first diagnostics changed across the 2,803 declarations.
Gooxedo now proves the signed field increment in
[`life_reset_validation`](../examples/records/reset) under an overflow
condition and an indexed byte store in
[`life_mark_set`](../examples/lifetimes/mark) without array growth.
Both functions passed at `-O0` and `-O2`. The remaining change, `cache_sip_round`, reached the more
specific rejection for a field addition outside the signed i64 rule.
The number blocked in a callee stayed at 382. All six conditional call
pairs within the plan have matching rules. Three pairs still reach
a specialization outside it.

## Memoization experiment at 7bb18e2

Two helpers accounted for 61 first failures including their own.
`cc_memo_get2` blocked 41 at a checked i64 to i32 cast.
`cg_memo_bits` blocked 20 at a variable right shift. An isolated
diagnostic run reproduced all 61 errors, then traversed the operands
of selected expressions using temporary placeholders. The counts
below include only declarations reaching the end of projection and
source syntax checking. No placeholder reached the verifier.

| Expressions traversed | First errors changed | Reached the end |
|---|---:|---:|
| Checked i64 to i32 cast | 41 | 0 |
| Variable right shift | 20 | 0 |
| Both | 61 | 1 |
| Both and signed i64 multiplication | 61 | 3 |
| All three and unsigned u32 subtraction | 61 | 3 |

The three candidates were `cc_memo_get2`, `cg_memo_bits` and
`cg_memo_get`. The last trial exposed 33 unsupported statements and
19 reference mismatches. The placeholders were discarded.
The [implemented rules](../src/Narrowing.bend) cover a checked i32
cast, shifts by a word with checked range, and doubling by an i64
constant of two. Further coverage in this group needs
branch and reference handling across calls.

## Baseline at 65dad4e

On goose-to-wasm `2ac92981326333b71a1e6b3c911c69171c149cca`, library
`-O2`, there were 2,803 implemented top-level declarations in 27 modules.
The first diagnostic for every declaration matched `gooxedo survey --json`.
A clean compiler batch produced 198 source and 198 Wasm proofs. The
`--complete --coverage` run rejected the plan with 2,605 missing members.
The earlier 198-member archive from `c9bc9fe` passed standalone kernel
replay with the same checked IR and Wasm.

| Parameter family | Declarations | Projected | Source proofs | Wasm proofs | Blocked in a callee | Conditional |
|---|---:|---:|---:|---:|---:|---:|
| All | 2803 | 198 | 198 | 198 | 379 | 72 |
| Program | 1876 | 76 | 76 | 76 | 306 | 48 |
| Checker | 336 | 9 | 9 | 9 | 45 | 4 |
| CgModule | 323 | 4 | 4 | 4 | 19 | 3 |

Families overlap. They count direct record and record-reference parameters.
The tool traces a rejected projection to the innermost active declaration
that raised the error. This gives one blocker per declaration. Other
operations may still fail after that blocker is removed. For example,
`cc_memo_get2` first blocks 41 declarations including itself.
`cg_function` first blocks 16.

* `Program` has direct failures such as `driver_emit_diag_json` at
  driver.goose line 373 (type 379, an array reference). `warn_at`
  is blocked in `record_diagnostic`.
* `Checker` has a direct failure in `check_list_push` at checker.goose
  line 268 (type 1653, CheckList reference). `check_lookup_scope` is
  blocked in `check_lookup_scope_hashed`.
* `CgModule` has a direct failure in `cg_signature_slot` at codegen.goose
  line 440 (type 420, a slice). `cg_call_sroa_return` is blocked in
  `cg_function`.

The largest direct type failures included 210 mutable CgModule and
124 mutable Checker references. An isolated experiment allowed multiple
leading record references for void functions. **None of those 334
functions passed projection.** The next failures included 217 unsupported
void actions and 45 table accesses during an update. The experiment
was discarded. Multi-record writes need explicit state for each modified
record, field-level frame conditions and a rule for aliasing.

## Calls

`callees` and `callers` are distinct direct edges found by walking checked
body links and resolving function symbols. `external` lists destinations
outside the selected declarations. The walk skips nested declarations and
function values. It includes dead branches and does not resolve indirect
calls. Builtins, dispatch and unresolved sites have separate counts.
There were four unresolved call nodes across three functions.

The 72 conditional declarations had 580 direct incoming pairs from 452
callers in scope. None of the 72 had the Goose export flag. This flag
alone cannot rule out external use. Within the 198 proved declarations,
the separately captured transitive trees contained 121 caller-callee pairs.
112 targeted unconditional members, three reached `same_bytes` outside
the plan and one matched the rule for `opt_local_array_sym`. Five lacked
an explicit rule for a conditional member.

| Caller | Required member rule missing from caller |
|---|---|
| same_name | token_text_ro |
| cg_fixed_result_channel | cg_result_channels |
| cg_emit_type | cg_diverges |
| cg_value_array_receiver | cg_result_type and cg_nonlocal_target |

A missing explicit rule does not establish a bad execution. The caller
already proves its captured body. See [the module check](../examples/gate)
for enforcing matching conditions on complete plans.

## Operators and conversions

The tool records counts per declaration by node kind, opcode and result
type, plus cast pairs and nonempty `coerced_type` rows. The
[pinned node definitions](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/model.goose)
distinguish unary operations, binary expressions, assignments and casts.
Unary `*` includes implicit dereference. The
[Goose specification, sections 6.1 through 6.3](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#6-expressions-and-arithmetic)
also distinguishes value-preserving conversion, checked narrowing and
wrapping conversion. The following counts are static occurrences in
bodies, independent of how often the functions run.

| Operation | All bodies | Bodies with proofs |
|---|---:|---:|
| Binary left shift | 231 | 0 |
| Binary right shift | 257 | 35 |
| Bitwise complement | 135 | 0 |
| Division | 125 | 0 |
| Remainder | 15 | 0 |
| Compound addition | 1102 | 0 |
| Cast nodes | 5762 | 84 |
| i64 as i32 | 2257 | 0 |
| i32 as i64 | 2235 | 0 |

No nonempty `coerced_type` rows appeared in the traversed bodies.
Implicit conversions can still be present in operand promotion or
checked nodes. Individual projection probes rejected signed i64 division
and remainder, u32 left shift and complement, i64 to i32 narrowing and
f64 addition. A nonzero count in the proof column establishes coverage
only for the particular types, bounds, policies and paths in those proofs.

## Changes since the baseline

At `28b3895`, explicit signed i32 to i64 widening brought the compiler plan
to 202 functions. Four new functions passed source and Wasm checks at
both optimization levels. They are `cg_function`, `cg_elements_function`,
`cg_binding_head` and `check_spec_hash_head`. The latter checks the
masked index against the table length, including zero and positive
non-power-of-two lengths.

The four callers in the table above now supply all five missing rules.
The generated proofs compare the instrumented calls against the original
evaluation under the caller's entry condition. The
[`same_name` proof](../examples/tokens/same/CALLS.bend) handles the
fast path separately. Only the branch comparing spellings must establish
both text ranges. Including `opt_local_array_sym`, this accounts for six
conditional pairs within the plan. Three captured pairs reach a
specialization of `same_bytes` outside the plan. The proof still uses
captured bodies, so the inventory does not establish a reusable summary
or cover callers elsewhere in the compiler.

## Mutation experiment at b0de783

Of the 2,601 declarations outside the 202-member plan, 138 failed
directly with `expected a void action`. In an isolated Python projection
experiment, accepting local bindings before a record update moved 95
past that diagnostic. **Zero of the 138 passed projection.** Among
the next diagnostics were 25 table accesses during updates and 24
invalid row bindings. Both `intern_ident` and `intern_ident_token` reached
the row-binding failure. The experiment was discarded.

Supporting these functions requires tracking which record and array a
row refers to and when that row ceases to be valid. In `intern_ident`
the token metadata, table entries and count change, while the text
providing the identifier bytes must remain stable. The
[metadata proof](../src/Intern.bend) establishes the spelling property
for the modeled row update. The [producer projection](../src/Producer.bend)
now checks the pinned source path under explicit storage and allocation
contracts, including both abort points. General reference tracking and
machine execution of the producer remain outside this projection.

## Lifetime metadata packing

The compiler plan checks `life_assume_meta` on all four source arguments and
its optimized i32 result. Its law uses the bitwise union of the frame shifted
six places, the query shifted three places, a flag bit, and the raw state.
Overlaps and high bits are allowed. The sole source condition says the
combined 64-bit word must fit a signed 32-bit value. Wasm execution returns
the low 32 bits for every input, including those outside this condition.
The runtime oracle reports these two groups separately.

The source semantics, Wasm interpreter and packing law use `Bits.word_or`
for 64-bit OR. The theorem `word_or_bits` shows equality with pointwise
Boolean union at every width. Delaying expansion until the left word is
known lets the checker compare a shared expression before enumerating its
bits. The rotation proof uses the theorem to keep its original specification.

## Packed type memos

The `cg_memo_write` and `cg_memo_set` proofs cover an early void return,
local assignments, and an update to an existing type row. The library's
freeze flag is an explicit input. If set, it protects even an invalid row
index. Otherwise the index must select an existing type, the increment and
doubling must fit signed arithmetic, and the doubled predicate must be in
the range 0 through 63. The setter returns its original boolean.

The key is the signed upper 48 bits of the old word compared with the
incremented row index. A mismatch initializes a clean word with that key.
The raw writer permits any payload, which can affect more than two bits.
For a boolean the payload is 1 or 3. The setter's `isolated` law describes
the exact post-state as a low slice, two payload bits and a high slice.
With a matching key the untouched bits come from the old word. With a
stale key they come from the clean word. The eight slots in the low 16
bits leave the key intact. The proof does not assume that writing a
higher slot preserves the key.

`Target.word_inputs` lets the proofs execute the optimized instructions
on arbitrary machine words. The final execution theorem still uses the
audited `Target.inputs` with the original 64-bit ABI conversions. This
keeps rejected instruction edits small enough to diagnose. The executable
test compares both the result and memory for all 32 shift positions,
including payloads wider than the slot.

## Constant wrapping

`check_constant_wrap` takes a 64-bit value and a type ID. The unconditional
law uses the primitive type table to choose a signed or unsigned width.
For widths of 8, 16 and 32 bits it keeps the low bits and fills all higher
bits with the selected sign bit or zero. Both 64-bit types and every other
ID return the input word. The proof covers signed subtraction and both
variable shift counts, including the sign test at width minus one.

The optimized Wasm inlines both type queries. The proof splits the body
immediately before forming the low-bit mask. It checks reconstruction of
the original instructions, proves the width selection for an arbitrary
continuation, then executes the captured continuation on a symbolic width.
The final theorem binds both arguments through the generated ABI. This
keeps the all-ones operand and large powers of two compact.
