# Frame allocation and row operations in diag_edit_distance

[Issue #213](https://github.com/mewhhaha/goose-formal/issues/213) needs
three 520-byte rows and three equally sized initialization temporaries.
At Gooxedo `d3e942a` the compiler emitted valid optimized Wasm, but the
interpreter reserved only 48 bytes for the isolated prefix. Its ordinary
`Add32` trapped on a `Large` operand and a frame address for every budget.
The [original witness](https://github.com/mewhhaha/goose-formal/blob/e182e2e6ff76b7d3e12f39fa62e526b39230969d/docs/diagnostic-frame.md)
records the reduction.

The first eight bytes are `23 00 22 15 41 b0 18 6a`. They read global
zero, save it in local 21, push 3,120 and add. The frame view groups the
last two instructions at function entry and re-encodes both. Its second
signed LEB128 byte is between 2 and 63. The first byte contributes seven
payload bits, with the low three zero for eight-byte alignment. Here
`48 + 24 * 128 = 3120`. The interpreter requires an empty stack below
the fresh relative frame base, saved in a one-byte local. It checks the
offset against the supplied budget. The existing scratch assumptions
still require the whole disjoint region to fit in current memory and
below the applicable limit.

The peak is the largest local frame plus the largest callee peak, with
a 48-byte floor for functions using frame storage. Large receipt totals
must themselves fit the aligned two-byte positive range. The theorem
binds both digits. Existing byte-sized statements, byte and index checks,
and the first-frame execution allowance for wrappers are unchanged.

## Reproduce with the pinned tools

Run at the repository root with the compiler environment from
[CONTINUE.MD](../CONTINUE.MD) and goose-to-wasm
`2ac92981326333b71a1e6b3c911c69171c149cca`. This checks the mapping
from the checked declaration to the actual optimized body.

```sh
set -eu
mkdir -p build
d=$(mktemp -d build/frame-213-XXXXXXXX)
"$GOOSEW" --library -O2 "$SELFHOST/main.goose" --wasm-stats "$d/Stats.json" -o "$d/Module.wasm"
"$GOOSEW" --library -O2 --check --dump-ir "$SELFHOST/main.goose" > "$d/Checked.json"
node -e 'new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))' "$d/Module.wasm"
python3 - "$d" <<'PY'
import json, sys
from pathlib import Path
from trusted.layout import checked_indices, layout

d = Path(sys.argv[1])
module = layout((d / "Module.wasm").read_bytes())
stats = json.loads((d / "Stats.json").read_bytes())
ir = json.loads((d / "Checked.json").read_bytes())
root, = [f["id"] for f in stats["function_names"] if f["name"] == "diag_edit_distance"]
assert root == 89472 and checked_indices(ir, module, stats)[root] == 595
PY
python3 tests/frame_allocation.py "$d/Module.wasm"
python3 tests/wasm_immediates.py
python3 tests/wasm_control.py
```

The [frame test](../tests/frame_allocation.py) uses the compiler module
already built by the normal suite. BendTT checks the entire 1,979-byte
encoding, 45 links to the 87-byte resolver, the exact scratch peak and
global 10 limit flag. A structural equality joins the first 77 bytes to
the remaining code. The [execution proof](../tests/frame_allocation.bend)
covers that prefix through the write to global zero, including the wrap,
limit and page guards. It proves the resulting state for an arbitrary
incoming local environment and rejects a 3,119-byte budget. Separate
controls exercise 56, 256, 3,120 and 8,184 bytes in Bend and Node.

## First row displacement at instruction byte 90

The [opt-in check](../tests/diagnostic_offset.py) reuses the pinned default
`-O2` selfhost coverage archive. Set `ARCHIVE` to its directory and
`GOOSE` to the pinned goose-to-wasm checkout. Supply the independently
recorded digest of `module.json`. The archive needs the original inventory
and member files, checked IR, statistics and Wasm. It need not contain a
proof receipt for either diagnostic function.

```sh
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256"
```

The [BendTT proof](../tests/DiagnosticOffset.bend) splits the checked
quote at the first row address addition. Starting from the allocation
theorem, bytes 77 through 89 leave `Large(520)` above `Frame(0)`.
Local 21 still holds the incoming frame base. The signed LEB bytes
`88 04` encode the positive displacement 8 + 4 × 128.

The proposed `Frame(520)` passes the existing relative alignment and
extent check for a row of 65 eight-byte cells. The row would occupy
`[520, 1040)` within the live `[0, 3120)` scratch region. Absolute alignment
also requires an aligned incoming base. Under the existing reservation
condition `base + 3120 < 2^32`, ordinary unsigned i32 addition gives
`base + 520` without wrap and preserves the locals and scratch state.
The [Node control](../tests/diagnostic_offset.mjs) executes just bytes
85 through 90 with a supplied base. It performs no memory access.

The controls distinguish offset 512 (aligned but in the preceding row),
a row crossing the frame end, an unaligned offset, the wrong local or
operand origin and an unsigned carry. The encoding audit also rejects
substituting local 22 or displacement 512 in a copy of the module.

## Whole-program controls

The same command checks all three checked row declarations, the four
calls to `diag_lower_byte` and the optimized helper's standalone layout.
It runs [the optimized distance function](../tests/diagnostic_distance.mjs)
with 546 pairs of byte strings and limits. A full distance matrix predicts
both the result and all 3,120 scratch bytes. The scratch starts dirty.
Rejection before the initializers must leave it untouched. A cutoff in
the outer loop must retain the previous two rows and the current row
before rotation. The three initialization temporaries must be zero after
the initializers. On success the last copied row occupies both `prev`
and `curr`. The test checks the surrounding memory and globals as well.

Inputs exercise empty and oversized slices, 64-byte boundaries, case
folding, adjacent transpositions at both ends, both signed limit extremes, ties
and cutoffs. The test also checks all 256 standalone helper inputs,
a one-byte-short reservation and eight executable mutations to row
placement, indexing, rotation, cutoff and the final read.

## Initialized scratch regions

The regular interpreter admits a positive aligned displacement from
`Frame(0)` in a live `Copying` frame only if an entire eight-byte word
fits at that offset. A fresh frame still requires the separate allocation
rule. The first zero fill switches to a `WordFrame` containing an
aligned, disjoint region of complete words. A copy takes a snapshot of
a whole initialized region into fresh space. Each write updates just the
addressed word. Restoring the frame
forgets all these regions.

The [word checks](../tests/WordSpans.bend) cover the first and last
words, a write after copying, repeated writes and disjointness.
An index scaled by eight must start at a region base and fit within that
same region. Consequently index 65 fails even if the following word is
already initialized. Partial copies, holes, unaligned accesses and byte
loads and stores on word regions fail. The unsigned initializer loop
runs its actual body on every admitted backedge and once for the exit
test, with a bound checked against the live word capacity.

## Optimized row operations

Run the additional checks on the same archive with the pinned tools.
The mutation probes invoke BendTT directly, so give them the kernel
stack setting used for receipt checks.

```sh
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --rows
```

The [source check](../tests/diagnostic_syntax.py) follows both declarations
through the checked representation and compares each with the source
syntax. It rejects a shorter repeat, a changed range endpoint, a different
transposition index, a different array binding and a lost assignment in
the rotation. A separate reader translates individual expressions into ordinary
`Goose.Expr` terms. It represents an array as 65 rows of one integer
each. This translation is confined to the tests.

The [proofs](../tests/diagnostic_row_proofs/) select instructions from
the entire encoded body of function 595. The audit checks its 45 links
to the resolver, the 3,120-byte scratch requirement and both the source
tree and the encoded body of helper 594. The kernel checks the ordinary
generated `diag_lower_byte` execution theorem. `DiagnosticFold` starts
at the bounds check for each of the four inlined calls and compares
the loaded and folded byte with the source call for every in-bounds
position.

* `DiagnosticGuards` proves both entry guards for arbitrary byte lists
  and limits. It checks the short circuit on empty or oversized inputs,
  the signed absolute difference and the strict comparison with the
  limit. A taken exit restores the frame and reads the return local.
  The continuation into the initializers can have any result.
* `DiagnosticRows` splits the program at the actual allocation, guards,
  initializers and continuation. `DiagnosticRepeat` proves by induction
  that an initializer executes all 65 stores before leaving its loop.
  `DiagnosticInitialize` follows all three fills through their loops
  and whole-row copies. `DiagnosticZero` compares each entire row with
  its source initializer after the third copy.
* `DiagnosticLoops` checks the range endpoints, signed continuation
  test and unit increment on the actual backedge for the seed, outer,
  inner and rotation loops.
* `DiagnosticIndex` and `DiagnosticWord` cover every subscript below 65
  in each working row. Each store changes just the selected word and
  preserves all five other histories. `DiagnosticJoin` compares the
  whole resulting row with the corresponding source assignment for
  both seed stores, the first column, the current result and both
  rotation stores. It also checks the final indexed answer.
* `DiagnosticRecurrence` proves the four candidate updates for arbitrary
  valid predecessor positions. They use `prev[j]`, `curr[j-1]`,
  `prev[j-1]` and `prev2[j-2]`. The last three include the second read
  on the path that replaces the minimum. `DiagnosticAgreement` checks
  the substitution price, the row minimum and the strict cutoff.
  The compiled cutoff skips the rotation only when the minimum exceeds
  the limit.
* `DiagnosticSwap` proves the complete 34-instruction transposition
  condition for every valid predecessor position. Both dimension tests,
  the checked byte read, the inlined helper and the two comparisons
  share the same operand stack. The first row and column tests run
  without any pointer or byte locals, so an extra read would trap.

The [mutation check](../tests/diagnostic_rows.py) changes immediates or
opcodes in thirteen copies of the body and regenerates the encoding theorem
for each. The changes exercise overlapping rows, both cutoff tests, the
initializer, seed and result strides, the seed bound, a predecessor row,
the inlined case range, the transposition condition and index, rotation
and the final read. For every execution goal, the test
first replays the original terms in BendTT. A changed body must then fail
at the named execution goal.
Malformed encodings, crashes and failures in other goals fail the test.

## Fixed arrays in the two readers

The [source projection](../trusted/general_loops.py) and the
[independent extractor](../src/lower.goose) accept the three
`var row: i64[65] = [0; 65]` declarations in the general loop profile.
Each local is a table with one word per row. An indexed write rebinds
that table and a nested loop returns the changed tables to its caller.
The source initializes all 65 words directly. The Wasm quote has a
separate loop limit for each of the three optimized initializers, the
seed loop, the outer row loop and its two nested loops.

```sh
make extractor
python3 tests/fixed_rows.py
```

The [small query](../tests/fixed_rows.goose) uses two local rows of
three words. This check compares the two readings with optimized
executions, then changes the index in the copy step. It separately
requires both readings to fault on an out-of-range write and an
out-of-range read. The check also replays the projected rows, checks
the optimized layout and rejects malformed declarations and indices.

## Full quote and empty inputs

The [query check](../tests/diagnostic_query.py) uses the same archived
module and extractor as the two checks above.

```sh
make extractor
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --query
```

It projects the entire source query and its helper from the checked rows,
regenerates the independent model and audits the actual optimized quote,
including the calling convention, encoded body, links and scratch size.
For an empty first input, or a nonempty first input and empty second
input, BendTT compares the model with exact source evaluation. It also
compares the scheduled Wasm execution with modular source evaluation for
arbitrary addresses, limits and moduli. These two equalities need
no precondition and include the case where exact arithmetic faults.

The [entry condition](../examples/checker/edit-distance/conditions.json)
keeps both lengths in signed range. It requires a safe increment of the
limit when either length is zero or exceeds 64. The
[entry proofs](../tests/diagnostic_query_proofs/Entry.bend) show the
empty-input answer under that condition, accept two lengths of 64 at
every limit and reject an overflowing increment on empty or oversized
examples. The [boundary proof](../tests/diagnostic_query_proofs/DistanceLimit.bend)
instantiates this rejection at the signed 64-bit maximum for two empty
inputs and for lengths 65 and 1. The check rejects a changed final
subscript, a changed lower bound for uppercase letters and a changed
increment in the contract.

## Seed and rotation in the source model

The same `--query` check replays the
[seed and rotation proofs](../tests/diagnostic_query_proofs/DistanceSweep.bend)
against the independent model regenerated from the archive. They cover
each exclusive endpoint from 0 through 65. Both loops have fuel 66,
including the final test.

* `seed_result` invokes the actual outer loop with two copies of the
  seeded row and a zero current row. `seed_at` proves that every written
  column contains its index and the other columns remain zero.
* `rotate_result` proves which two rows the copy loop returns.
  `rotate_at` proves that columns below the endpoint contain the old
  previous and old current values, respectively. All other columns keep
  their earlier values. The proof covers arbitrary row contents.

[Two kernel controls](../tests/diagnostic_sweep.py) change the generated
model while holding the checked proofs fixed. One writes at the exclusive
endpoint during seeding. The other copies the previous row into itself.
Each control first checks the original declarations and then requires
the altered book to fail in the corresponding loop step.

## Source translation

The final stage of `--query` checks the identity

```text
M.run(xs, ys, limit) == G.eval(C.tree(), C.inputs(xs, ys, limit), S.Exact{})
```

for arbitrary inputs, including executions that fault. The
[proof generator](../tests/diagnostic_translation.py) derives one
induction for each of the four integer loops in the extracted model.
The [scope lemmas](../tests/diagnostic_query_proofs/DistanceReaders.bend)
check that each local binding preserves the three input lookups used
to size the loops. The inner loop returns the current row and minimum.
The copy loop returns both changed rows. The seed loop transfers
control to the outer loop.

The check audits the source tree, input bindings, final equation and
interpreter profile. It then repeats the kernel checks with two changes.
One sizes the outer loop from the second slice in the captured tree.
The other makes the model read the previous row twice during rotation.
The unchanged proof must check before each altered version fails.

## Source result and totality

The [source check](../tests/diagnostic_total.py) generates an ordinary
manual proof directory from the two readings of the pinned query. Use a
dedicated output directory for its `BINDINGS.bend`, `LAWS.bend` and
`PROOF.bend`. The command runs `gooxedo verify` and kernel replay and
checks the generated model and captured tree against the archive.

```sh
make extractor
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --source build/distance-source
```

The `answer` law equates `M.run(xs, ys, limit)` with a successful word
containing the [arithmetic result](../tests/diagnostic_query_proofs/DistanceSpec.bend).
The [entry condition](../examples/checker/edit-distance/conditions.json)
keeps both signed lengths nonnegative. It permits every limit when
both lengths are in 1 through 64. Empty and oversized inputs require
that adding one to the limit is safe.

The [guard proof](../tests/diagnostic_query_proofs/DistanceExact.bend)
handles both empty cases and the size tests before subtraction.
The [initial distance check](../tests/diagnostic_query_proofs/DistanceMeasured.bend)
computes the absolute difference in lengths and either returns
`limit + 1` or seeds the rows.

For row `i` and column `j`, both starting at one, the
[cell proof](../tests/diagnostic_query_proofs/DistanceCell.bend)
takes the minimum of the applicable costs.

* Deletion costs `prev[j] + 1`.
* Insertion costs `curr[j-1] + 1`.
* Substitution costs `prev[j-1]` plus zero for equal lowercase bytes
  and one for unequal bytes.
* Transposition costs `prev2[j-2] + 1` when both indices exceed one
  and the adjacent lowercase bytes match in reverse order.

The [inner induction](../tests/diagnostic_query_proofs/DistanceTrace.bend)
starts with `curr[0] = i` and folds the cells together with their
minimum. The specification rescans the written columns from zero
through `len(b)`. The [minimum proof](../tests/diagnostic_query_proofs/DistanceMinimum.bend)
establishes that every new cell preserves all earlier cells, so the
rescan and the running minimum agree. The
[outer induction](../tests/diagnostic_query_proofs/DistanceResult.bend)
returns `limit + 1` when that minimum exceeds the limit. Otherwise it
rotates the rows before the next iteration. The last read is
`prev[len(b)]`. The bounds track every cell through the row updates,
including the untouched suffix of each 65-cell array.

Four controls replay the original dependencies before changing the
uppercase bound from 90 to 91, taking the cutoff on equality,
scanning through `len(a)` instead of `len(b)`, or
feeding the previous row to the second sweep in place of the current
one. BendTT must reject each change at its corresponding proof.

## Modular source evaluation

The [modular check](../tests/diagnostic_modular.py) reuses the query
projection and runs independently of `--query`.

```sh
make extractor
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --modular
```

The execution theorem needs modular source evaluation even when the
entry condition is false. This check introduces an auxiliary model
`M` with a policy parameter `m` and proves

```text
M.run(m, xs, ys, limit) == G.eval(C.tree(), C.inputs(xs, ys, limit), S.Modulo{m})
```

for every input and modulus. BendTT checks all four loop inductions
again under this policy. The script audits the captured program, input
bindings, interpreter profile and literal statement of the conclusion.
Two controls recheck the complete dependencies of the inner-loop proof.
The first changes `prev[j] + 1` to checked arithmetic. The second uses
`lower(b[j-1])` where the transposition test needs `lower(b[j-2])`.
Each original proof must pass and the corresponding modified proof
must fail at the inner-loop induction.

## Scheduled initialization

The [initializer check](../tests/diagnostic_trip.py) takes the loop
schedule from the generated execution proposition.

```sh
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --initializers
```

The [decomposition](../tests/diagnostic_row_proofs/TripInitial.bend)
checks `W.with_trips` on the entire linked caller. It isolates the
three initializers between the length checks and the seed loop. The
[induction](../tests/diagnostic_row_proofs/TripRepeat.bend) follows
the 32-local snapshot at each backedge. Each temporary receives
65 stores and a final unsuccessful loop test. Each 520-byte copy
preserves the other word regions.

The execution theorem starts with the four frame bases in their
actual local slots and quantifies over the remaining locals, modulus
and continuation. It proves equality of the selected flows before
and after replacing the three initializer sequences with their exact
local and memory updates. The continuation may still fault.

The script audits the caller encoding, resolver links, frame extent
and interpreter profile. A control replays the loop decomposition and
then fixes only the third initializer's count to 65, omitting its
final test. BendTT must reject the changed decomposition.

## Scheduled seed and rotation

The [sweep check](../tests/diagnostic_trip_sweep.py) regenerates the
modular source translation and verifies the two optimized loops that
visit columns zero through the length of the second input.

```sh
make extractor
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --sweeps
```

The [common result](../tests/diagnostic_row_proofs/TripRelation.bend)
describes the updated rows or a fault. Its two equations relate this
same result to the source loop and the selected Wasm flow. The
[machine induction](../tests/diagnostic_row_proofs/TripClock.bend) and
[source induction](../tests/diagnostic_row_proofs/TripModelClock.bend)
each follow 66 rounds. This includes the final comparison after cell
64. The end bound is arbitrary, so an attempted access past cell 64
must fault in both executions.

The [register proof](../tests/diagnostic_row_proofs/TripRestore.bend)
tracks the machine state through each backedge. In particular, rotation
preserves the outer counter, both input lengths and both pointers.
The [third row proof](../tests/diagnostic_row_proofs/TripCurrent.bend)
shows that both loops also preserve the entire write history of
`curr` on every successful exit.
The three controls change the seed destination index to the exclusive
end, substitute the old previous row for the current row in the second
copy, or save the first pointer in place of the second.

## Scheduled inner loop

The [column check](../tests/diagnostic_trip_columns.py) relates the
optimized inner loop to the modular recurrence for arbitrary fuel,
pointers, input slices, row histories, row index and folded row bytes.
The entry hypothesis fixes the [live registers](../tests/diagnostic_row_proofs/TripBank.bend)
to their initial values at the first column. It leaves the scratch
registers free.

```sh
make extractor
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --columns
```

The [clock](../tests/diagnostic_row_proofs/TripInnerState.bend) returns a
fault or the last tested column, minimum, current row and local history.
The [source](../tests/diagnostic_row_proofs/TripInnerSource.bend) and
[machine](../tests/diagnostic_row_proofs/TripInnerMachine.bend) proofs
reach that same result. Both check the byte and cell bounds before
advancing. The [machine result](../tests/diagnostic_row_proofs/TripInnerRelation.bend)
retains both previous rows and all temporary rows while updating the
current row. The minimum starts at the outer row index and decreases
only on a strict signed improvement.

For `prev[j]`, the [address proof](../tests/diagnostic_row_proofs/TripUp.bend)
follows both reads of local 13. The first tests the unsigned bound.
The second supplies the index for the scaled address. The
[store proof](../tests/diagnostic_row_proofs/TripSave.bend) shows that
the machine saves the destination in local 30 before it reuses local
13 for the winning cost. The [transposition proof](../tests/diagnostic_row_proofs/TripSwap.bend)
accounts for the short-circuit tests before the optional read of
`prev2[j-2]`.

This stage regenerates the same modular model as `--modular` from the
checked archive. It checks the standalone capture and encoding of
`diag_lower_byte` and uses its [execution theorem](../tests/diagnostic_row_proofs/TripLower.bend)
for the ordinary and transposition reads. The kernel checks the original
equations and rejects a model reading `curr[j]` in place of `prev[j]`
and a current-row write using a four-byte stride.

## Optimized verification and replay

The [optimized check](../tests/diagnostic_trip_backend.py) builds an
ordinary proof directory from this archive. Give it a dedicated output
directory for `BINDINGS.bend`, `LAWS.bend`, `PROOF.bend` and
`BACKEND.bend`. The command runs the optimized examples, verifies the
complete function and replays its receipt in the kernel. The four source
and two column controls run against the receipt's proof.

```sh
make extractor
export LEAN_STACK_SIZE_KB=4194304
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256" --optimized build/distance-optimized
```

The generated backend combines the [whole machine
proof](../tests/diagnostic_row_proofs/TripWhole.bend) and the modular
translation into the verifier's `Target.execution` theorem. Both
equations quantify over the modulus, slices and limit. The machine
equation also quantifies over both pointers. No length or increment
assumption is needed to relate the executions, including faults. The
separate source result and totality proof uses the entry condition
described above.

The [caller proof](../tests/diagnostic_row_proofs/TripCaller.bend) binds
the initial frame, early exits and scratch operations to the quoted
body. The [outer induction](../tests/diagnostic_row_proofs/TripOuter.bend)
starts each row by storing the row index in column zero and folding the
current and preceding bytes. It runs the inner loop with a fresh budget
from the second slice. The [cutoff](../tests/diagnostic_row_proofs/TripCutoff.bend)
exits with `limit + 1` before rotation only when the minimum exceeds
the limit. Otherwise the two copies complete before the next row.
The [return proof](../tests/diagnostic_row_proofs/TripAnswer.bend)
loads the final column from the preceding row and handles frame
restoration.

The checker compares the fresh Wasm, model and capture with their
archived counterparts. It also checks the standalone helper tree and
encoding in the same proof and checks that the execution theorem
depends on the lower-byte proof and the inductions over all four
source loops. A kernel control changes the first initializer to
read the base address of the second row, which is also in bounds.
The match between the guard continuation and the first clear must fail.

On a shared four-core Linux machine the complete `--optimized` check,
including kernel replay and mutation controls, used about 36 CPU minutes
and 79 minutes of elapsed time. The verifier and its subprocesses peaked
at a combined 4.23 GB of resident memory. The resulting kernel proof
was 37 MB.

## Compiler plan

The [compiler plan](../examples/compiler.json) uses the [manual proof
directory](../examples/checker/edit-distance) generated by `--optimized`.
The archived inputs are needed to regenerate those proof scripts.
The usual batch command checks the committed scripts against a fresh
compilation without using an archive.

```sh
export LEAN_STACK_SIZE_KB=4194304
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --wasm -O2 \
  --only diag_lower_byte --only diag_edit_distance
```

Run `./gooxedo replay "$RECEIPT" --kernel-only` for each printed receipt.
The compiler tests run the full distance matrix oracle, the short-frame
check and all eight instruction mutations on the compiled module. They
compare all four uses of the helper parameter in the caller's capture
with the standalone proof after renaming slot 14 to slot zero. They
also match the embedded helper encoding to the fresh bytes of function
594 and replay the source, model, first-row and stride controls on the
receipt's own kernel declarations. Two of these checks change a seed
write to use the exclusive endpoint and make rotation read the previous
row a second time.

After regenerating the proof with the `--optimized` command above,
compare the outputs with the plan directory.

```sh
for part in BINDINGS LAWS PROOF BACKEND
do
  cmp "build/distance-optimized/$part.bend" "examples/checker/edit-distance/$part.bend"
done
```

To recompile the source and verify the checked artifacts byte for byte,
run `./gooxedo replay "$RECEIPT" --require-current` on the distance receipt.

## Standalone helper

`diag_lower_byte` has a separate whole-function proof in
[the compiler plan](../examples/compiler.json). To check and replay
its optimized proof, run these commands. The last line of successful
verification gives the path to the receipt.

```sh
set -eu
log=$(./gooxedo verify "$SELFHOST/main.goose" diag_lower_byte --module "$SELFHOST/checker.goose" \
  --auto --wasm -O2)
printf '%s\n' "$log"
./gooxedo replay "$(printf '%s\n' "$log" | tail -n 1)" --kernel-only
```

To inspect the independent model without attempting a proof, run

```sh
./gooxedo model "$SELFHOST/main.goose" diag_edit_distance --module "$SELFHOST/checker.goose" --library --general
```
