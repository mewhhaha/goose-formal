# Fastest route to more verified compiler functions

The first ten proofs passed full replay. **Two signed slice readers**
and **eight lexer and parser functions** raised coverage from
[229 of 2,803](manifest.md#m1-coverage) to **239**. The 239-function
build took 636 seconds and full replay took another 832 seconds with
12 workers. The ten proofs took about 62 minutes from the plan commit
to the start of that build, including work on shared rules and earlier
checks. Builds overlapped implementation. This single batch does not
establish a steady proof rate.

**Full replay reached 242** with three additional proofs
outside the original 40. [Static byte views](manifest.md#static-byte-views)
let five more functions decode. Three now prove the exact bytes they
return. The other two, `cc_physical_load_name` and
`cc_parallel_range_name`, still failed the Wasm execution proof in
focused trials. [Adding the three functions](performance.md#add-a-batch-to-an-existing-compiler-replay)
took 107 seconds before a 758-second full replay. The 13 new proofs
took about 92 minutes elapsed from the plan commit through replay,
including overlapping experiments and tests.

The [two record-copy proofs](#turn-two-examples-into-a-family) bring
the total to **244**. That completes 12 of the original 40 targets.
Four more callers have no missing in-tree direct callees, but
each still fails source projection.

**All 21 array growth helpers** now have execution proofs. The
[seven scalar](manifest.md#scalar-array-growth) and [14 record](manifest.md#packed-record-growth)
proofs share an induction on the number of missing elements. The record
proof models the scratch frame once for all layouts. It covers three
additional helpers outside the original target list. The [reserved growth
model](manifest.md#reserved-growth) also checks the encodings of all 21
bodies, including every initializer instruction.

[Full replay reached 278](manifest.md#address-opcodes-and-control-words).
The seven batches cover **all 40 original targets**. Three static view
proofs, three extra record helpers and three instruction writers bring
the total gain to 49 bodies since 229. All gates through M4 passed.

[Both node walks](manifest.md#node-traversal-and-mutation) raised full
replay to **280** and passed M5. They account for two of the original M8
candidates, leaving 520. The [flag packer](manifest.md#saturating-flag-fields-and-the-minimum-specialization)
raised replay to **281** and passed M6. It falls outside the original
M8 set. The [layout cache updates](manifest.md#type-layout-cache-writes)
raised replay to **284**, leaving 519 original M8 candidates. Eight
[lookup and dispatch proofs](manifest.md#token-lookups-and-byte-dispatch)
raised replay to **292**, leaving 515 original M8 candidates. Seven
[parser and table proofs](manifest.md#parser-and-guarded-table-lookups)
raised replay to **299**, leaving 510 original M8 candidates. Six
[packed value and lookup proofs](manifest.md#packed-values-and-signed-table-arguments)
raised replay to **305**, leaving 505 original M8 candidates. Nine
[signed lookups and decisions](manifest.md#signed-lookups-and-conditional-decisions)
raised replay to **314**, leaving 496 original M8 candidates.
[Expansion queries and pool paths](manifest.md#expansion-queries-and-pool-paths)
raised replay to **316**, leaving 494 original M8 candidates.
[Five linked traversal proofs](manifest.md#five-linked-traversal-proofs)
raised replay to **321**, leaving 492 original M8 candidates.
[Signed cursors and array queries](manifest.md#signed-cursors-and-array-queries)
raised replay to **328**, leaving 485 original M8 candidates.
[Signed walks and prescan patch writes](manifest.md#signed-walks-and-prescan-patch-writes)
raised replay to **332**, leaving 482 original M8 candidates.
[Cache round and input updates](manifest.md#cache-round-and-input-updates)
raised replay to **335**, leaving 481 original M8 candidates.
[Recursive size classification](manifest.md#recursive-size-classification)
raised replay to **336**, leaving 481 original M8 candidates.
[Recursive image search](manifest.md#recursive-image-search)
raised replay to **337**, leaving 481 original M8 candidates.
[Two recursive image callers and three signed searches](manifest.md#signed-cursors-and-recursive-image-callers)
raised full replay to **339** and then **342**, leaving 478 original M8 candidates.
[Branch-local exits and parameter types](manifest.md#branch-local-exits-and-parameter-types)
raised full replay to **345**, leaving 475 original M8 candidates.
[Signed table searches](manifest.md#signed-table-searches) raised
full replay to **350**, leaving 470 original M8 candidates.
[Namespace alias lookup](manifest.md#namespace-alias-lookup) raised
full replay to **351**, leaving 469 original M8 candidates.
[Signed roots and identifier keys](manifest.md#signed-roots-and-identifier-keys)
raised full replay to **353**, leaving 467 original M8 candidates.
[Ordered row searches](manifest.md#ordered-row-searches)
raised full replay to **361**, leaving 459 original M8 candidates.
[Paired slice comparisons](manifest.md#paired-slice-comparisons)
raised full replay to **364**, leaving 456 original M8 candidates.
[Optimizer and numeric searches](manifest.md#optimizer-and-numeric-searches)
raised full replay to **366**, leaving 454 original M8 candidates.
[Compiler output](manifest.md#compiler-output)
raised full replay to **379**, leaving 452 original M8 candidates.
[Nested output](manifest.md#nested-output)
raised full replay to **382**, leaving 452 original M8 candidates.
[Signed writers](manifest.md#signed-writers)
raised full replay to **385**, leaving 450 original M8 candidates.
[Signed constants](manifest.md#signed-constants)
raised full replay to **389**, leaving 450 original M8 candidates.
[Address writers](manifest.md#address-writers)
raised full replay to **393**, leaving 450 original M8 candidates.
[Signed strides and lifetime access](manifest.md#signed-strides-and-lifetime-access)
raised full replay to **398**, leaving 446 original M8 candidates.
[Alignment and multiplication](manifest.md#alignment-and-multiplication)
raised full replay to **400**, leaving 444 original M8 candidates.
[Reverse lifetime marks](manifest.md#reverse-lifetime-marks)
raised full replay to **402**, leaving 442 original M8 candidates.
M7 now covers [fresh results on valid size caches](contracts.md#when-a-size-cache-can-be-trusted).
The frame-size body remains open.

The [milestones](implementation-plan.md#milestones-and-acceptance-criteria)
define what counts. This plan orders the work across milestones. It keeps
their named requirements, including the original M8 set.

## Work in this order

These are the original targets if every named batch succeeds. Each row has
distinct functions. Effort is an estimate based on which proof rules
already exist. Medium means extending a rule across source and Wasm.
High means a new invariant, memory model or composition rule.

| Order | Batch | New | Total | Effort | Acceptance test |
|---|---|---:|---:|---|---|
| 1 | Signed slice readers (M2) | 2 | 231 | Medium | Prove both widths and reject the wrong extension, stride and guard. |
| 2 | Lookahead and keyword predicates (M3) | 8 | 239 | Medium | Prove both lookahead functions, the word test and five predicates. Change one default, keyword byte or lookahead result and require rejection. |
| 3 | Append a record passed by value | 2 | 241 | Medium | Prove the old index, preserved prefix and every field of the copied row for two layouts. Reject a wrong source, offset or stride. |
| 4 | Grow scalar arrays | 7 | 248 | High | Prove zero, one and arbitrary many iterations. Reject a wrong fill value, skipped last element and short capacity. |
| 5 | Grow record arrays | 11 | 259 | Medium after 4 | Instantiate the loop proof for each layout. Check declared defaults, explicit fields, cursor and unchanged prefix. |
| 6 | Conditional code generation events | 6 | 265 | High | Check event and byte order, enabled and disabled recording, local allocation and the returned slot where applicable. |
| 7 | Finish two projected callers and M4 | 4 | 269 | High | Check read/write separation, invalid index handling, branch selection and untouched fields. |

The full target adds **40 bodies**, or **1.55% of the gap at 229**.
It is a checkpoint for deciding which rules scale. No projection, instruction
scan or newly eligible caller earns proof credit.

### Results from the first ten

- **M2.** Of the 68 original signed-slice failures, 16 advanced past
  their first diagnostic. Three passed source projection. Two passed
  full replay. The remaining projected function, `life_paged_get`,
  stops on a Wasm i32 constant. An arbitrary second array index also
  needs an entry condition relating the directory and pool.
- **M3.** All 45 original reference mismatches moved to a new result.
  Nine passed projection and Wasm decoding, including the six verified
  functions `parse_word` and its five keyword callers. Another 17 now
  stop at the same call to `cg_memo_write` in `cg_memo_set`. That
  write needs a condition on a module flag, a packed field update and
  preservation of other fields. Address it with the shared-state work.
- **Regressions.** All 229 prior functions were retained. One new slice
  reader and all eight lookahead functions have entry conditions. The
  tests exercised 37,492 runtime cases and rejected 22 mutations,
  including a reversed borrow, an incorrect literal length and a
  changed expanded default. [The specialization audit](implementation-plan.md)
  also checks both generated `same_bytes` bodies.

The three static view functions added 48 runtime cases, 24 mutations of
initialized data and one redirected pointer. Run the focused checks
against the current full module with

```sh
python3 tests/integer_slices.py "$receipt"
python3 tests/lookahead.py "$receipt"
python3 tests/keywords.py "$receipt"
```

### Original first ten targets

1. Start with `life_fn_owned_by` and `life_par_dec_root`. They fail on
   types 816 and 621 and have 65 and 87 bytes of optimized instructions.
   Carry element width and signedness through [lowering](../src/lower.goose),
   [independent capture](../trusted/capture.py), [slice proofs](../src/Slices.bend)
   and [Wasm loads](../src/Wasm.bend). Test negative indices, empty input,
   first, last and one past the end, negative i32 data and i64 data above
   32 bits. Of 68 signed slice failures, 24 have no missing named callee
   in the inventory and six also pass the screening below. Recheck all
   68 after M2. A hash lookup such as `life_i32map_get` also needs a
   termination argument.
2. Share checked default arguments and bounded lookahead between
   `parse_ahead` and `lex_peek`. The first fails at the default argument
   in [source checking](../trusted/syntax.py), the second at indexing.
   Prove default offsets 1 and 0, explicit offsets and both EOF results.
   For `parse_word`, prove read-only reborrowing, literal length and
   contents, and short-circuit evaluation. Relaxing the borrow alone
   [previously advanced only one of 45 cases](implementation-plan.md#m2m3--read-paths-and-parser-composition).
3. `parse_word` and `parse_ahead` together cover the missing direct
   callees of eight functions. Prove `parse_coro` and `parse_from` first
   to pass M3. Reuse the predicate proof for `parse_checkfree`,
   `parse_linear_qual` and `parse_inline`. Try `parse_at_const_assert`,
   `parse_deprecated` and `parse_trusted` separately. Their bodies are
   1,160–3,604 bytes versus 222–920 for the first five. Keep their
   extra control flow out of the initial target.

### Turn two examples into a family

- **Record arguments.** Both [Bend proofs](../examples/row_push/arguments)
  passed. `parse_append_node` appends a 64-byte Node and `add_type` appends
  a 180-byte Type. Each optimized body has 309 instruction bytes. The two
  bodies differ at 22 positions. Both copy directly from a by-value
  argument. The proofs reuse [the append law](../src/RowPush.bend) and
  check the old index, preserved prefix and every field of the new row.

  Reproduce just this pair with the sibling compiler checkout.

  ```sh
  tree=../goose-to-wasm/selfhost
  receipt=$(./gooxedo batch "$tree/main.goose" examples/row_push/arguments.json \
    --coverage "$tree" --wasm -O2 | tail -n 1)
  python3 tests/record_arguments.py "$receipt"
  ```

  The [checks](../tests/record_arguments.py) include 16 runtime cases,
  every insufficient byte count and changes to the record binding,
  packed layout and reservation. For each function, Bend rejected a
  wrong source, short copy, shifted destination, wrong cursor stride
  and wrong return value.

  Four callers now have no missing direct callee in the inventory.
  None passed source projection. `check_builtin_symbol` passes a
  constructed Type to `add_type`, which the new rule supports only as
  a root. `initialize_types` discards the returned index. The counting
  loop rule cannot model the traversal in `check_tuple`. Capture of
  `life_standalone_type` stops at the local array literal `[type_id]`.
- **Array growth.** Both i32 pilots passed the shared proof, as did
  the two byte arrays, three i64 arrays and all 14 record arrays.
  The growth checker recognizes the widths and copies used by
  `gp_grow_tokens`, `gp_grow_cg_scan_patches` and `gp_grow_cg_body_results`
  that blocked the general scan. The [function list and tests](manifest.md#reserved-growth)
  distinguish these checks from full replay.

  To reproduce the execution checks using the sibling compiler checkout,
  run the following for the record batch. Replace `grow_record.json` with
  `grow32.json` to check the scalar batch. The same test driver covers both.

  ```sh
  tree=../goose-to-wasm/selfhost
  receipt=$(./gooxedo batch "$tree/main.goose" examples/grow_record.json \
    --coverage "$tree" --wasm -O2 | tail -n 1)
  ./gooxedo replay "$receipt" --require-current
  python3 tests/grow32.py "$receipt"
  ```

  At 246 replays both byte helpers failed the writer body check.
  The three i64 helpers failed earlier, at the array parameter check.
  All five reused the i32 induction once the source projection recognized
  the scalar loop and the interpreter checked the correct store and
  cursor advance for each width. Changes to temporary local indices
  in the i64 lowering required no additional proof cases.

  The record proof checks each field in a fresh frame. The 14 layouts
  include default and explicit values, nested records, fixed arrays and
  an optimized eight-byte copy. The same interpreter now checks all 2,230
  initializer bytes in `--prove-growth` as well.
- **Shared state.** The six [event proofs](../examples/events) now
  track separate lengths and effects for events, code and locals.
  `coro_frame_field` and `operation_leaf_binary` preserve a second,
  read-only table while writing nodes. The final two proofs also
  change a previous row and update separate mutable references.

## Recalculate after every accepted batch

Use the full manifest and matching optimized module from the
[acceptance run](implementation-plan.md#run-the-acceptance-checks).

```sh
python3 tools/coverage_queue.py "$report" "$receipt" > build/verification-queue.csv
```

Here `report` is the JSON file produced by `tools/manifest.py --replay full`
and `receipt` is the path to `module.json`. The [queue](../tools/coverage_queue.py)
is a planning aid. These nested counts compare successive full reports.

| Filter applied in sequence | At 229 | At 242 | At 244 | At 246 | At 251 | At 265 | At 273 | At 275 | At 278 | At 280 | At 281 | At 284 | At 292 | At 299 | At 305 | At 314 | At 316 | At 321 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Unverified | 2,574 | 2,561 | 2,559 | 2,557 | 2,552 | 2,538 | 2,530 | 2,528 | 2,525 | 2,523 | 2,522 | 2,519 | 2,511 | 2,504 | 2,498 | 2,489 | 2,487 | 2,482 |
| No unverified direct callee in the compiler inventory | 636 | 633 | 635 | 633 | 629 | 616 | 622 | 622 | 620 | 622 | 621 | 620 | 614 | 608 | 606 | 597 | 596 | 592 |
| Also no outside, unresolved or dispatch call in the manifest | 564 | 561 | 563 | 561 | 557 | 544 | 550 | 550 | 548 | 550 | 550 | 549 | 545 | 539 | 537 | 528 | 527 | 523 |
| Also has an ordinary Wasm body | 563 | 560 | 562 | 560 | 556 | 543 | 549 | 549 | 547 | 549 | 549 | 548 | 544 | 538 | 536 | 527 | 526 | 522 |
| Also passes a preliminary instruction scan | 372 | 369 | 369 | 367 | 363 | 358 | 361 | 361 | 361 | 363 | 470 | 469 | 465 | 459 | 456 | 447 | 446 | 442 |
| Also has at most 256 instruction bytes | 72 | 67 | 67 | 65 | 62 | 63 | 63 | 62 | 62 | 63 | 71 | 71 | 70 | 70 | 68 | 68 | 68 | 67 |

The 256-byte cutoff is a triage choice. The scan reads instructions
without resolving calls or annotating static images. Builtins, bounds,
termination, linking and proof obligations remain. A scan failure can
also disappear with full source context. The emitted bodies above
are a different set from the original 563 M8 candidates, of which 520
still lack proofs at 281. The instruction scan rose by 107 because
the decoder handles more instruction forms. These rows still need
source capture and proofs. Proving `gp_grow_cg_symbol_ids` removed the
last missing direct callee for `cg_index_bindings`. The two parser slab
helpers did the same for `source_spmd_grow_metadata`. Both callers
still fail the single writable record check.

The [list update rule](../src/ListLinks.bend) covered both
`parse_link` and `check_list_push`. It allows a single existing
row to change, with separate scalar references. Reusing the `wa_load`
and `wa_store` proofs for the two control-word writers worked after
adding a signed multiply by four or eight. A nested conditional update
to a local covered `wa_op`. The three writers have 133 distinct direct
callers, all of which still need proofs. Only `cg_message_bytes` lost its
last missing in-tree callee. Its source projection still fails on a type.

The link traversal rules covered `check_place_root` (23 direct callers).
`append_child` (39) also needed a table update before the walk and a
write after it. Four callers lost their last missing in-tree dependency,
leaving a net increase of two functions with no missing named callee.

A more general rule would track several writable arrays
and a shared allocator across calls. That takes more work, but would
also address the three consecutive growth calls in
`source_spmd_grow_metadata`. Each callee assumes its own array ends
at the pool cursor. A caller has to establish that condition anew or
prove the allocator's relocation path. Neither estimate counts as coverage.

For each unproved body with a successful source projection, the queue
also runs the Wasm decoder with its actual captured calls, ABI and module
data. The `backend` column records `decoded`, `blocked` (see
`backend_error`) or `untried` for a failed source projection. Run the
queue with the same checkout as the report. At 236 replays, 14 of the
15 unproved projections passed the instruction scan, but only nine
decoded. Five needed support for returning static views. At 242, 244, 246,
251 and 265, eight of nine unproved projections decode. At 273, 275 and 278,
six of seven decoded. At 284, nine of ten decoded, including
`life_paged_get`. At 299 the only projected body still awaiting proof
was `wchk_op_bucket_key`, which now replays. At 305 the 15 pending
projections include nine signed call sites, four callers of bounded walks,
`cg_byte_record` and `expansion_query`. At 314 all nine signed call sites replayed, leaving
five decoded and one projected body. At 316, both `expansion_query`
and `opt_pool_path` replay. The remaining five decoded bodies use a
bounded walk directly or via a callee. All five replayed at 321.

The CSV orders roots by missing dependencies, external calls, successful
decode, diagnostics, size band and then potential caller impact. `sole_missing_for`
counts other bodies that would have zero missing in-tree callees after
one success. `first_blocker_for` counts failures traced to this function,
including indirect calls. These counts overlap. Inspect the source before
choosing a batch. For example, `cg_scan_patch` has five
such direct callers, but it needs an early return, a packed table write
and a separate counter update.

## When to change course

- Run two representative proofs in a focused [batch](performance.md)
  before extending a family. Record hours, new replays, changed entry
  conditions, lost proofs and unresolved calls. If the second needs a
  separate interpreter rule or neither passes, sample the next three
  failures and try the next family before committing to a broad rollout.
- Keep the existing source, kernel, optimized Wasm and mutation checks.
  At each batch boundary run the [acceptance commands](implementation-plan.md#run-the-acceptance-checks)
  with the last full report as `--previous`. Advance `--through` only
  when all named gates pass. Reject any lost proof or weakened law.
  Track captured calls outside the top-level plan separately under M10.
- **Longer term**, use a common description of reads, writes and untouched
  objects across calls, branches and loops. Generate proof obligations
  from that description and keep IR capture independent. Trial it on
  `cg_scan_patch` and `cg_scan_print_root`, then the other four callers.
  `cg_scan_edge` and `cg_scan_capture_edge` now pass.
  This costs more up front because it needs alias, frame and termination
  proofs. It could address shared causes across the 450 writable-record
  failures. [Choosing a destination alone](manifest.md#writable-records)
  advanced zero of 450. Expand only if the trial increases full replays
  per hour, then resume M7–M10 with the refreshed queue.
