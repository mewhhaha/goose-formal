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

**Array growth** has [row and encoding proofs for all 21 helpers](manifest.md#reserved-growth).
Two i32 helpers now have [execution proofs](manifest.md#i32-array-growth),
bringing the full replay to **246** and completing 14 of the original
40 targets. Five more scalar helpers remain. Generalizing the store
width should cost less than verifying the scratch frame and initializer
instructions for the 14 record helpers. A larger change to track
conditional writes through calls could also address 17 callers
blocked on memo updates. It requires separate proofs of aliasing,
order and unchanged fields.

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

  [Both i32 helpers](manifest.md#i32-array-growth) now pass execution.
  They share one backend proof. To reproduce them using the sibling
  compiler checkout, run

  ```sh
  tree=../goose-to-wasm/selfhost
  receipt=$(./gooxedo batch "$tree/main.goose" examples/grow32.json \
    --coverage "$tree" --wasm -O2 | tail -n 1)
  ./gooxedo replay "$receipt" --require-current
  python3 tests/grow32.py "$receipt"
  ```

  The next trial is `gp_grow_u8` and `gp_grow_opt_proofs`. Generalize
  one pass to a byte store and an eight-byte store. Check the byte
  cursor and element count separately. The i64 lowering also moves
  the value and length to different locals. If both succeed, reuse the
  proof for `gp_grow_opt_u8`, `gp_grow_check_scope_column` and
  `gp_grow_cg_symbol_ids`. This is a moderate extension with five
  potential full replays. In the 246-function report both byte helpers
  fail the writer body check. The three i64 helpers fail earlier, at
  the array parameter check.

  For the record arrays, prove that the initializer instructions build
  the expected packed bytes in a fresh frame. Start with `gp_grow_nodes`
  and `gp_grow_cg_calls` to exercise defaults and explicit fields.
  A general proof of frame construction costs more than a scalar store
  rule but could cover the remaining 2,230 instruction bytes across
  all 14 record functions.
- **Shared state.** Prove `cg_record` first. It is the first blocker
  for 15 other functions, but only five have it as their sole missing
  direct callee. Start with `cg_control`, then pair `cg_get` with
  `cg_set` and `cg_save` with `cg_tee`. Track separate lengths and
  effects for events, code and locals. The same separation rule should
  support `coro_frame_field` and `operation_leaf_binary`, followed by
  `parse_link` and `check_list_push`. The two projected M1 callers
  alone would clear no other function's last missing direct dependency.

## Recalculate after every accepted batch

Use the full manifest and matching optimized module from the
[acceptance run](implementation-plan.md#run-the-acceptance-checks).

```sh
python3 tools/coverage_queue.py "$report" "$receipt" > build/verification-queue.csv
```

Here `report` is the JSON file produced by `tools/manifest.py --replay full`
and `receipt` is the path to `module.json`. The [queue](../tools/coverage_queue.py)
is a planning aid. These nested counts compare four full reports.

| Filter applied in sequence | At 229 | At 242 | At 244 | At 246 |
|---|---:|---:|---:|---:|
| Unverified | 2,574 | 2,561 | 2,559 | 2,557 |
| No unverified direct callee in the compiler inventory | 636 | 633 | 635 | 633 |
| Also no outside, unresolved or dispatch call in the manifest | 564 | 561 | 563 | 561 |
| Also has an ordinary Wasm body | 563 | 560 | 562 | 560 |
| Also passes a preliminary instruction scan | 372 | 369 | 369 | 367 |
| Also has at most 256 instruction bytes | 72 | 67 | 67 | 65 |

The 256-byte cutoff is a triage choice. The scan reads instructions
without resolving calls or annotating static images. Builtins, bounds,
termination, linking and proof obligations remain. A scan failure can
also disappear with full source context. The emitted bodies above
are a different set from the original 563 M8 candidates, of which 547
still lack proofs at 246.

For each unproved body with a successful source projection, the queue
also runs the Wasm decoder with its actual captured calls, ABI and module
data. The `backend` column records `decoded`, `blocked` (see
`backend_error`) or `untried` for a failed source projection. Run the
queue with the same checkout as the report. At 236 replays, 14 of the
15 unproved projections passed the instruction scan, but only nine
decoded. Five needed support for returning static views. At 242, 244 and 246,
eight of nine unproved projections decode. The remaining failure,
`life_paged_get`, also failed the preliminary scan.

The CSV orders roots by missing dependencies, external calls, successful
decode, diagnostics, size band and then potential caller impact. `sole_missing_for`
counts other bodies that would have zero missing in-tree callees after
one success. `first_blocker_for` counts failures traced to this function,
including indirect calls. These counts overlap. Inspect the source before
choosing a batch. For example, `cg_scan_patch` ranks first and has five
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
  This costs more up front because it needs alias, frame and termination
  proofs. It could address shared causes across the 450 writable-record
  failures. [Choosing a destination alone](manifest.md#writable-records)
  advanced zero of 450. Expand only if the trial increases full replays
  per hour, then resume M5–M10 with the refreshed queue.
