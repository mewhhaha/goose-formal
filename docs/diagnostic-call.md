# Arguments that diagnose passes on

[Issue #126](https://github.com/mewhhaha/goose-formal/issues/126) asks how
`diagnose` turns a token number into a source position. The function copies
a row of `p.tokens` in one branch and passes three of its fields, with the
program and the message, to `diagnose_at`. For a negative or too large
token number it passes three zeros.

[The proof](../tests/DiagnosticCall.bend) covers the optimized body at the
pinned compiler `2ac92981326333b71a1e6b3c911c69171c149cca`. For every contiguous
table, token number and message, execution from the first instruction reaches the
call of `diagnose_at` with

- the program pointer and the message view it was given,
- `source`, `start` and `end` of the selected row when the token exists,
  zero extended from u16 and sign extended from i32,
- three zeros otherwise.

The 32-byte frame is reserved at that point. If the callee returns with the
frame unchanged, the epilogue restores the stack pointer on all three paths.

`split` shows that the prologue, the guard, the copy, the fallback and the
epilogue make up the whole quoted body. The theorem runs these pieces in
order. Its `follow` step states that a failed guard continues with the
fallback, which is the exit of the inner block. That step is read from the
block structure, not derived by running the whole body at once.

## From either branch to recording

The standalone argument proof stops just before the call. In the
combined check [DiagnosticBridge](../tests/DiagnosticBridge.bend) binds
both call sites to the optimized `diagnose_at` body. The argument proof
keeps the text, messages, source table, instantiation depth, diagnostic
table and remaining program fields alongside the token table. `entered`
pops the five operands into the callee's locals. The program and message
are unchanged. The source position comes entirely from the checked
branch, including the three zeros for an invalid token.

For a nonpositive signed instantiation depth, `recorded` follows this
handoff through `diagnose_at` to the [recording result](record-diagnostic.md).
The recording preconditions apply to the position chosen by `diagnose`.
In particular, for a valid source the chosen start must be between that
source's text start and the end of the program text. The 32-byte frame
stays reserved alongside the frames of `diagnose_at` and the recorder.
All three fit in 232 bytes. The table must be contiguous, the resolver's
alias list empty and the input slice disjoint from the fresh channel.

At positive depth [DiagnosticPositive](../tests/DiagnosticPositive.bend)
keeps the active stack at offset 217 and the same four token columns in
both functions. The location call reads a projection of that table with
the same address, stride and rows. The theorem `quiet` runs through
recording when every active site is skipped. The theorem `recorded`
covers a final active site emitting one note, with the conditions
on the declaration index and location result described below. Both
theorems compare sites against the position selected by the caller,
including the zero position when either token bound fails.

## From either code generator

[DiagnosticFailure](../tests/DiagnosticFailure.bend) starts at two more
callers of `diagnose`, the code generators’ `cg_fail` and `cc_fail`.
Both functions receive a program, a signed node number and a message.
They select a token number from `p.nodes` at offset 16 when the node is
in bounds. It is the signed i32 column at offset 20 in a 64-byte row.
Both failed tests supply the literal −1. The token can itself be
negative or too large.

The two captured source bodies must give the same projection, down
to their environment bindings. The proof checks their exact evaluation
and the three operands left on the Wasm stack. Theorem `entered` uses
this equality to run the selected branch of `diagnose`, with the node
table preserved alongside the token table and stack. Theorems
`recorded`, `quiet` and `formatted` follow the same three paths through
`diagnose_at` and recording. They require the same position, message
and table conditions as those paths. The node table must be contiguous.
The two segmented lookups in each quoted body trap in the interpreter.
Neither is reached on the paths proved here.

Each whole optimized caller is checked against its bytes. The two
branches of the proof retain different site numbers in the unreachable
lookups. Both final calls must have three arguments, name the original
`diagnose` index and contain that exact linked body. As in the argument
proof, the segments are connected according to their block structure.
These results describe the handoff and recording, under the stated
memory assumptions. They do not prove physical allocation or prove
all paths through `diagnose_at`.

## From the body emitter

[DiagnosticBody](../tests/DiagnosticBody.bend) covers both branches of
`cg_body_fail`. Only the body record `f` may change before the call. Its
two byte flags are `parallel` at offset 97 and `failed` at offset 98.

On the parallel path the write sets `failed` to true and exits without
reporting. The proof preserves every other field and compares the
projected return with exact evaluation of the captured source. This
ordinary capture ends with `Abort` in the serial branch. To check the
latter branch, [the caller test](../tests/diagnostic_body.py) separately
checks the branch, both field bindings, the return, the direct callee
and its three arguments in the live checked IR.

The serial branch forwards the program, node number and message
unchanged to the same linked `cg_fail`. The two body flags do not
travel with the call. This extra caller has no local frame. The body
record must be separate from the program, the message and any storage
used for reporting. Under that condition the three recording results
above also start from the serial arm of `cg_body_fail`.

### Reach of the handoff

The 66 roots in [issue #126](https://github.com/mewhhaha/goose-formal/issues/126)
are a historical projection count. To reconstruct them, use the pinned
`Checked.json` and the unplanned declarations at
[40943df](https://github.com/mewhhaha/goose-formal/commit/40943df8757559fa2ad1d7da4e7aa8f051708ebb).
Keep the 314 roots whose earlier `Projection.function` in its first
parent failed with `expected a void action`. Of these, the reader at
40943df reports `diagnose` as its innermost blocker for 66 roots.
Following direct call edges in the checked IR gives the following shortest
distances to `diagnose`.

| Calls | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Roots | 1 | 29 | 10 | 18 | 8 |

The first root is `diagnose` itself. The 29 direct callers are among
147 in the pinned program. Of the 36 indirect callers, 28
have a shortest path through `cg_fail`. All 26 roots at distances
three and four have a shortest path through `cg_body_fail`. The
standalone tests here start from twenty-one of the original 66 roots under
the stated assumptions, namely `diagnose`, `check_complete_pending`,
`check_named_writable`, `check_nonnegative_rely`, `check_require_referenceable`,
`check_slot_value`, `coro_validate_header_type`, `lex_separator`,
`cg_fail`, `cc_fail`, `cg_body_fail`, `cg_branch`, `cg_break`, `cg_address`,
`cg_coro_yield`, `cg_print`, `cg_set_values`, `parse_error`,
`validation_thread_call_target`, `parse_ns_error` and `parse_angle_end`.
The last two are among four roots with a shortest path through
`parse_error`. The other two surrounding callers remain open.
The additional caller `parse_expect` is outside that historical cohort.

The two incomplete plans cover
six distinct roots in this cohort. [Reported calls](../examples/reported.json)
lists `cg_branch`, `parse_angle_end`, `parse_error` and
`validation_thread_call_target`. [Open calls](../examples/open_calls.json)
also lists that last function and adds `cg_fail` and `cc_fail`.
These proofs stop at a reporting call. None of the 66 is included as
a complete proof in the compiler plan.

The five recording paths below use the theorems `recorded`, `quiet`,
`formatted`, `repeated` and `interleaved`. Each has its own conditions
on depth, available space and the token rows it visits.

## An explicit-copy report for a value slot

The [slot caller](../tests/DiagnosticSlot.bend) starts at
`check_slot_value` for a non-aggregate slot, with a reachable checker
outside a return. A negative value or negative expected type returns
before reading the types table. When both are nonnegative, the first
read traps for an out-of-range expected type. If the expected array
type satisfies the cache conditions below, an out-of-range value
traps in the address test before the second cache query. These proofs
execute the whole caller.

For an in-range expected array type (kind 5), the
[size checks](../tests/DiagnosticSlotSize.bend) call
`check_type_property` once for the expected type and again for the
signed type id loaded from the indexed value. Both ids must be at
least 13. Both queries must hit cache byte 3 under the bounds
conditions of the reference proof below. The [address
check](../tests/DiagnosticReferenceAddress.bend) requires an in-range
`N_INDEX` node. The same row supplies the report token. Both
inlinings use the same program and preserve the caller's globals,
including the alias save and restore in the second inlining.

The [owner proof](../tests/DiagnosticSlotOwner.bend) checks that
`root_struct_type` returns false for the expected array row. The
[handoff](../tests/DiagnosticSlotLink.bend) sends the 71-byte
explicit-copy message to the five recording cases. It stops at
`diagnose`, before any later read-only check. Aggregate, root-owner,
cache-miss and returning cases remain open.

## An indexed reference with a cached size class

The [reference proof](../tests/DiagnosticReference.bend) starts at
`check_require_referenceable`. A negative node returns before any table
read. For a nonnegative node outside the table, `check_addressable`
traps even when `render_reference` is set. In range, an indexed place
of kind `N_INDEX` passes the address check. Rendering then returns
early. These three conclusions cover the complete caller body.

With rendering off, the [type check](../tests/DiagnosticReferenceType.bend)
uses a nonnegative row type whose sign extension is at least 13.
The inlined `check_size_class` reaches the real `check_type_property`
function. The [cache proof](../tests/DiagnosticReferenceCache.bend)
computes the key `type_id * 8 + 2` and requires both the signed length
test and the unsigned bounds check to pass. It assumes row byte 3.
It checks both signed loads, the nonzero test, subtraction of 1,
the resulting size class 2 and restoration of the eight-byte frame.

The indexed place is neither a name nor a member. The member loop
returns false on its first turn. This resumes the caller, which reads
the token at offset 20 from the same 64-byte node row. The
[handoff](../tests/DiagnosticReferenceLink.bend) supplies that signed
token and the 124-byte message to all five recording paths.
Cache construction and misses, other node kinds and further member
turns remain open. The reporting path stops at the diagnostic call.

## A comparison after a writable reference

The [comparison proof](../tests/DiagnosticRely.bend) starts at
`check_nonnegative_rely`. The first symbol comes from the proof
argument. The caller reserves 136 bytes and tests the symbol before
reading the signed length of `variable_lookup`. The
[early exits](../tests/DiagnosticRelyExit.bend) check the complete
caller with a budget of one iteration. A negative symbol, a symbol at
or above the signed length, or a negative index from a valid lookup
returns after restoring the frame. A nonnegative index outside the
variable table traps before the row copy. None needs a second turn.

On a hit the caller copies the selected 131-byte variable to the
start of the frame. The proof follows all six arguments of
`wchk_note_glob_use`, including mode 2. It assumes a negative
`watch_inplace_target`, an inactive recording flag and a private
16-byte child area disjoint from the caller's 136 bytes. The parent
snapshot is suspended across the checked helper call. Only a normal
return with an empty operand stack and a restored frame can resume
the parent. The combined reservation through this call is 152 bytes.

The caller then reads `writable_use` from byte 36 of the snapshot.
On a nonnegative value the [handoff](../tests/DiagnosticRelyLink.bend)
carries the program, original token and exact 88-byte message into
all five recording paths. The proof ends at the first report.
The runtime checks also inspect the full copy and the optional update
to `nonnegative_use` at byte 52 of the original row. That write, active
watchers and further turns remain open.

## A named write after a comparison

The [named write proof](../tests/DiagnosticWritable.bend) starts at
`check_named_writable`. It follows the inlined lookup of a root symbol
in the checker's `variable_lookup` slice. A negative symbol skips the
length read. A symbol at or above the signed length takes the same
missing-index exit. Both paths restore the saved alias count before
testing the result. A negative index read from a valid slot also
returns. All three are complete caller executions.

For a nonnegative index the next call is `wchk_note_glob_use`. The
proof checks all six arguments, including the use mode 3, and follows
the helper through a 16-byte frame and back. It assumes a negative
`watch_inplace_target` and an inactive `watch_chk_rec_active` flag. The
test checks the flag address against the module variable layout. The
flag's current value is a premise. The proof uses the inline headers
of `variable_lookup` and `variables`, with 8-byte and 131-byte rows
respectively. It assumes the lookup slot is in bounds for the unsigned
read as well as the signed comparison.

An out-of-range variable index now traps in the complete caller. In
range, a nonnegative `nonnegative_use` field at offset 52 supplies
the first report. The [handoff](../tests/DiagnosticWritableLink.bend)
carries the actual program, token and 84-byte message into `diagnose`
and the recording cases above. The proof stops at that call. The
second diagnostic, later writes and active watchers remain open.

## Missing digits after a numeric separator

The [separator proof](../tests/DiagnosticSeparator.bend) starts at
`lex_separator` with a program, lexer cursor, token and signed radix.
It checks both calls to `lex_hex` against the same function body.
The first byte comes from `p.text[l.at - 1]` with the actual 64-bit
subtraction and unsigned slice bound. If the read is out of range,
`trapped` covers the complete caller, before any report.

For the report, require a preceding byte in `0`–`9`, `a`–`f` or
`A`–`F` and a signed `l.at + 1 >= l.end`. The exhausted inline
`lex_peek` returns zero without loading another byte. The second
`lex_hex` returns −1. The guard therefore reports either because
the preceding digit is outside the radix or because the next digit
is missing. In particular a valid preceding digit with radix 2, 8,
10 or 16 still reaches the call. The proof does not need to assume
anything about the separator byte itself.

The [link](../tests/DiagnosticSeparatorLink.bend) hands the original
program, token and static message `invalid numeric separator` to
`diagnose`. Recording retains the same conditions on tokens, sites,
storage and spelling as the other callers. The guard and operand
checks on the captured source are structural. The positive proof
stops on the call, leaving the following `lex_take`, a successful
lookahead and other preceding bytes outside its scope. The Wasm tests
also check the cursor advance, a repeated report, and a valid digit
following the same separator when the cursor limit moves one byte.

## Pending array elements

The first guard in `check_complete_pending` has five reasons to
report. An element index can be negative, or its row can describe
a void type, a function, an array with a negative element or a
reference to void. The [path](../tests/DiagnosticPending.bend)
computes that choice from the signed index and the two 64-bit
fields of the actual 180-byte type row. The [execution
proof](../tests/DiagnosticPendingPath.bend) preserves each
short circuit and records the local updates on both secondary
loads. A negative index skips the table completely. For every
nonnegative index a missing row traps on the first read, before
the destination array is examined.

For an index that is negative or names a readable row, the
[handoff](../tests/DiagnosticPendingLink.bend) requires the guard
to evaluate to true. It carries the same program, token and
59-byte message into `diagnose` and the five conditional recording
proofs. The caller proof stops at the first call and leaves its
return open. For a false guard on a readable row, the
whole body reduces to the quoted continuation starting with the
locals left by the guard. The [destination
proof](../tests/DiagnosticDestination.bend) checks the unsigned
array bound on that path. An invalid destination traps in the
whole caller before the assignment. If it is valid, the proof
obtains the exact stack for `Store64`, with the original element
index and the address at offset 8 of the selected destination row.
The read-only row view stops before this store.

For the [assignment proof](../tests/DiagnosticPendingStore.bend)
the same guard runs from the beginning with a writable type table.
If the guard is false and the destination is in bounds, the
`Store64` changes the destination row's element column to the
supplied index. This update agrees with `Semantics.set_row` and
keeps the original array index and program on the stack for
`type_reindex`.

The [reindex proof](../tests/DiagnosticReindex.bend) runs that
call when the signed index is negative or at least
`p.type_indexed`. The negative arm skips the limit load. The other
arm reads the signed 64-bit limit at offset 76. Both return with
the changed type table intact. For a valid destination satisfying
this guard, `continued` reduces the whole pending check to the
instructions after `type_reindex`, with the caller's locals restored
and its stack empty. Hashing and relinking for an in-range index,
the later checker calls and the pool diagnostic remain open.

The two messages occupy adjacent data ranges. The tests bind
both ranges and calls to their live bytes, check the first guard,
report and assignment operands and the reindex guard in the
checked IR, and use an invalid destination to distinguish the
later store from a first-read trap at runtime. The source checks
cover the inspected operands only. Four Wasm controls run through
the write and return on scalar element rows, comparing the entire
data page. A separate empty slice distinguishes a signed early
return from a trap on the first type read for an in-range index.

## A missing control result

The [result proof](../tests/DiagnosticValues.bend) starts at entry to
`cg_set_values`. Assume a negative first node, a serial body and a
valid index into a contiguous type table. The selected kind must be
neither `TY_VOID` nor `TY_TUPLE`.
The caller reserves 456 bytes and passes the program and the type
index to `cg_result_count`. After the signed check for an explicit list,
the helper reads the kind twice from the same 180-byte row. Both
inlined lookups check the index. The helper returns one and the
caller resumes with its original locals.

The last temporary address in the caller is 268 bytes into the frame.
Those four address instructions use the interpreter's byte-offset rule.
The proof checks that the frame survives and that no pending write
or borrowed row crosses this step.

With a nonzero result count and no first node, the caller skips the
discard and follows the first report. The [handoff](../tests/DiagnosticValuesLink.bend)
checks the program, the original reporting node and the 28 bytes at
address 83653. It follows `cg_fail` through node and token resolution to
each of the five recording paths under that path's conditions on source
positions, frames and free space. The complete caller and helper are
quoted, including the later report for a result count mismatch. The
source checks cover the inspected guards and operands.

The engine tests contrast a missing scalar with an empty void result,
use both type rows, and check the failure flag on a parallel body.
The proof leaves the void and parallel exits, lists, tuple walks, value
transfers, the later report and the return from the first report open.

## Printing an optional reference

The [print proof](../tests/DiagnosticPrint.bend) starts at entry to
`cg_print`, before a recursive call could read the element or the
value. The inlined `cg_type_kind` compares the signed type index with
zero and the length of `p.types`. For an index in range, the kind is
at byte zero of a 180-byte row. If it is `TY_REF`, the caller checks
the index again before loading the flags at byte 40 in the same row.
Only bit 1 decides whether the reference is optional.

With that bit set and a serial body, the caller keeps its 40-byte
frame and passes the program, the original node and the 55 bytes at address 84178
to `cg_fail`. The [handoff](../tests/DiagnosticPrintLink.bend) checks
the live frame and the three stack arguments. It follows node and token
resolution into each of the five recording paths.

The runtime checks use both rows, flags with and without the high bit,
missing nodes and both initial values of the failure flag. An invalid
type index reaches the later message about a value that cannot be
rendered. A parallel body sets the failure flag instead of recording a
message. Those two cases have runtime coverage. The proof stops at the
first report and leaves recursion, successful printing and the return
from the report open.

## A void type in a coroutine signature

The [signature proof](../tests/DiagnosticSignature.bend) checks the first
guard in `coro_validate_header_type`. A negative type index bypasses
the lookup and returns with the original frame and channels restored.
For a nonnegative index, the caller uses the parameter token when that
token is nonnegative. Otherwise it uses the function token. The check
preserves the full 64-bit value in either case.

The array header comes from byte 20 of the program. A missing row
traps in the complete optimized body. A valid row is 180 bytes wide,
with the kind in the first word. For `TY_VOID` the arguments to
`diagnose` are the program, the selected token and the 39 bytes of
`coroutine signature type cannot be void` at address 67270. The
[handoff](../tests/DiagnosticSignatureLink.bend) checks the stack and
saved frame before following those arguments to all five recording paths.

The runtime cases put the void type in each of two neighboring rows,
give the unused description different bytes and check both signed
token extremes. Negative indices run with an invalid header pointer.
The other four diagnostic sites and the return after reporting remain
open.

## A yield outside a coroutine

The [yield proof](../tests/DiagnosticYield.bend) starts at the entry
of `cg_coro_yield`. The caller reserves 96 bytes and takes a reference
to `p.nodes[node]` before testing the instance. An unsigned index at
or above the node count traps in the complete optimized body, even
with a negative instance.

For an in-range node the caller reads the signed 64-bit instance
at byte 65 of the body. A negative value skips both auxiliary tests,
including the read of the yield table. When `f.parallel` is clear,
the inlined handler skips the store to `f.failed` and passes the
original program and node to `cg_fail`. The message is the 45 bytes
of `wasm: yield outside coroutine resume function` at address 86291.
The [link](../tests/DiagnosticYieldLink.bend) carries these operands
into all five recording paths under their entry conditions.

The runtime tests place the yield table pointer one byte before the
end of memory. A table lookup would trap. They also check parallel
reports with both initial values of the failure flag. The parallel
store, nonnegative instances, the second diagnostic and the return
from the serial reporter remain outside this proof.

## Missing assignment locations

The [address proof](../tests/DiagnosticAddress.bend) starts with
the 48-byte frame in `cg_address`. A negative signed node index
reaches the inlined `cg_body_fail` without reading a node or looking
up the assignment destination. The proof splits the complete
instruction stream at this test. It retains the nonnegative branch
and the frame restoration in the byte encoding.

When `f.parallel` is clear, the code reads the byte at offset 97
and jumps over the write to `f.failed`. The operand stack at the
call to `cg_fail` holds the program, the original negative node
and the 33 bytes of `wasm: missing assignment location` from the
active data segment. The [link](../tests/DiagnosticAddressLink.bend)
uses those operands in all five recording paths under their
existing entry conditions.

The runtime tests also set `f.parallel` and check that only
`f.failed` can change, including when it was already set. The
parallel write, nonnegative branch and return after recording
remain outside this proof.

## Missing exit targets

The optimized `cg_break` takes a reference to the break or continue
node before it checks whether there are any exits. The
[caller proof](../tests/DiagnosticBreak.bend) shows the whole
original body trapping on a failed unsigned node bound. On a
successful read, the node's signed symbol comes from column 11
at offset 52 of the same 64-byte row as the token at offset 20.

The search starts at the real length of `f.exits` at offset 25. For
each positive signed cursor the [loop proof](../tests/DiagnosticBreakWalk.bend)
checks the unsigned index and the physical row bounds on its
wrapping predecessor. It copies that 80-byte exit to offset zero
in the caller's 96-byte frame, replacing any previous snapshot.
Only the copied `again` and `node` fields at offsets 8 and 16 are
read on the paths proved here.

[Two continue edges](../tests/DiagnosticBreakGuard.bend) can lead
back to the loop header. A nonnegative symbol whose signed extension
differs from the exit's 64-bit node skips that row immediately.
An anonymous or matching exit also gets skipped for a continue
with a negative `again`. A finite witness chooses one of these
paths for each visit and must discharge its predicates on the
actual row. The final cursor must be zero. The machine uses
`W.budgeted` with that many backedges plus the exit visit and the
original body's scratch allowance, preserving the nested branch
depths, caller arguments and static message view.

At a serial miss, [the handoff](../tests/DiagnosticBreakLink.bend)
takes the program, original break node and the 45 bytes at address
84038 from the `cg_fail` call stack. It follows them through the
same five recording paths and their entry conditions, leaving
restoration of the caller's frame open. The checked-IR tests inspect
the setup, both skip guards and the reporting call. These are
operand checks only. The Wasm proof includes the unentered hit
paths in its byte quotation. It does not derive successful break
or continue emission. Runtime controls check the parallel flag
store separately and compare caller memory outside the frame.

## Missing branch labels

The optimized `cg_branch` searches a stack of labels and, on a miss,
inlines `cg_body_fail`. The [operand proof](../tests/DiagnosticBranch.bend)
checks the split and encoding of the whole body, including both
arms of that conditional and the code that emits branch opcodes.
The execution theorem follows a serial miss to the call operands.

For an empty label stack, the first signed comparison succeeds and
the backedge is never taken. The empty-stack proof gives that loop
one visit under `W.budgeted`. The body is a contiguous 361-byte
record with the label table at offset 21 and `parallel` false. It
keeps the existing value of `failed`. The reporting block takes
`f.function` at offset 99, independently of the label and of the
conditional opcode flag. Its literal is the 44 bytes at address
82130 in the active data segments.

[The source projection](../tests/DiagnosticBranchSource.bend)
selects the stop at `cg_fail`. With `parallel` true the same empty
lookup instead sets `failed`. The ordinary capture includes the
inlined reporter and the opcode writer. Its stopped expression
has no model of the recording operation. The caller test checks
the reporting arguments in the checked IR and separately checks
the forwarding in the inlined reporter.

[The serial handoff](../tests/DiagnosticBranchLink.bend) pops the
three machine operands at `cg_fail` with the 24-byte scratch frame
still on the caller's side. It carries the selected node, signed
token or fallback, and unchanged program fields through the five
recording paths. Their usual entry conditions apply. It leaves
restoration of the caller's frame after the reporting call open.
The parallel Wasm branch in this caller is a runtime control. The
standalone `cg_body_fail` proof checks that branch separately.

[The scan](../tests/DiagnosticBranchWalk.bend) also covers a finite
reverse traversal with no equal label. The witness counts successful
backedges, plus one final visit for the exit test. Each step requires
a positive signed cursor, the unsigned upper check and physical
address check on its wrapping predecessor, and inequality to the
requested 64-bit label at that index. The final cursor must be zero.
The loop starts at the real table length. The proof derives the new
locals and keeps the program, body, label and static image through
every visit. The handoff uses either the original empty-stack proof
or the general scan with these entry conditions.

The selected source execution through the stop is checked for an
empty label stack. For nonempty stacks the general proof starts
from the machine quotation. The Wasm controls exercise one, four
and seventeen misses, labels differing only in the upper 32 bits,
and the nearest match among duplicate labels. On a hit the test checks
the bytes emitted with event recording disabled. There is no
proof of code emission on a hit.

## Rejecting direct calls to a thread function

[The validation proof](../tests/DiagnosticThread.bend) starts with
the reporting branch of `validation_thread_call_target`. Its three
inputs are a program, the call node number and the symbol number.
The `sends` precondition specifies exactly which tests select the
report and which indices have to be in bounds.

- The signed symbol number is nonnegative and selects a symbol
  with `S_FUNCTION` set. The optimized code reads the symbol row
  twice, once for its flags at offset 40 and once for its node
  number at offset 16.
- That signed node number is nonnegative and selects a node with
  `F_THREAD` set. The node flags are at offset 8.
- The **call** node is in bounds. Its token at offset 20 supplies
  the diagnostic position. The load sign extends a 32-bit value.
  A negative or out-of-range token reaches the usual fallback
  location in `diagnose`.

Both tables must have the ordinary contiguous representation.
The proof checks their physical bounds at each read, including the
second symbol lookup. The captured source produces the signed token
and literal text. The 50 bytes at address 74860 in the active data
segments must match that literal. The proof checks the selected
execution of the linked instructions through the three arguments
at the call to `diagnose`.

[The handoff](../tests/DiagnosticThreadLink.bend) preserves both
tables and the other program fields. It follows the same recording
paths as the other callers, with the corresponding entry conditions
on positions, depth, frames and space. This is a proof of the
reporting path through recording. It leaves the return from
`diagnose` in shared linear memory open. The ordinary partial plan
and its treatment of an unproved reporting call stay unchanged.

[The other exits](../tests/DiagnosticThreadExit.bend) check the
entire linked body without entering `diagnose`. A negative symbol
skips both tables. A symbol without the function bit skips the node
table. A negative definition also skips the node table. A definition
without the thread bit skips the call node. Each proof pairs the
captured bare return (`true`) with the exact normal flow, an empty
operand stack and no pending write. An out-of-range unsigned index
at a required read of the symbol, definition or call instead pairs
a source fault with a trap. The signed guard, when present, runs
before that index test.

The runtime controls vary both flag words, use different nodes for
the definition and call, and check signed token loads, duplicate
reports, skips and eight emitted notes. They also verify that
an earlier return bypasses a bad call node, and that each required
read of a missing row traps. The negative controls change 15 source
operands and 29 instruction bytes. Twenty-four kernel checks reject
changed proof inputs, including independent changes to the node used
in the bound and the address calculation.

## Reporting parser errors

[The parser proof](../tests/DiagnosticParser.bend) starts with the
optimized `parse_error`. The 86-byte cursor has its current position
and end at offsets 8 and 16, a packed token slice at 24, and the
`tentative` and `failed` bytes at 72 and 73. The first store sets
`failed` even if an earlier error already did so. No other field
changes. A tentative parse returns immediately.

Otherwise the code runs the inlined `parse_at_fatal_eof`. It reads a
token only if the signed position is less than the signed end. In
that case the position must lie in the cursor slice as an unsigned
index. This is the only extra condition on the cursor read. The
first load checks the token kind at offset 30 for zero. Only then
can the second load test the low bit of the flag byte at 31. A
fatal end token also returns without calling `diagnose`. The
`denied` theorem checks that violating the token bound during a
required read reaches the explicit trap in the interpreter.
The trap carries no final record. The runtime control checks
that the abort import is called and that the write to `failed`
has already happened on those paths.

The ordinary source projection records the call as a stop. The
`projected` theorem checks both the exact result on an early return
and that stop against the captured tree, including its helper. Its
cursor input has exactly the five projected fields. The stronger
`agreed` theorem allows arbitrary remaining fields in the cursor
slot. Under the cursor condition it distinguishes a stop at the
exact call from a trap and preserves those remaining fields.
[The source check](../tests/diagnostic_parser.py) reads the stopped
call's three arguments separately from the checked IR.

[The handoff](../tests/DiagnosticParserLink.bend) runs the linked
`diagnose` on those operands. The token index comes from the cursor
but the source position comes from the program's token table. The
two lengths need not agree. For example, a token in the cursor slice
may reach the zero-position fallback. The four recording proofs
use the same conditions on messages, positions and active frames
as the corresponding paths below.

The slot model assumes a well-formed cursor, with a readable packed
token slice and a writable failure flag. The store must not change
the arguments, backing slice or program data it reads later. The
cursor must remain disjoint from the program's writes, the scratch
frames and the fresh text channel. The handoff pops only the three
arguments, so the callee does not own the writable cursor. These
are layout assumptions. The proof does not establish physical
separation in arbitrary linear memory.

Runtime controls exercise both initial flag values, signed limits,
a tentative parse with an empty slice and distinct cursor and program
tables. They check all memory on each early return and the cursor
and diagnostic buffers when reporting. The negative controls change
the failed store, the tentative and fatal tests, the cursor reads,
the helper's comparison, and the forwarded position and message.

## Expected tokens

[The expectation proof](../tests/DiagnosticExpect.bend) covers the branch
of `parse_expect` where `parse_accept` returns false. The caller saves
`c.at` before testing the requested 64-bit kind. A pending half of
`>>` supplies `T_GT` (40) in place of the cached byte. The check uses
the captured `parse_kind` for both cases and includes the unselected
consume loop in the encoding of the original caller.

[The source check](../tests/diagnostic_expect.py) verifies the snapshot,
negation, bindings and return against the checked IR. The selected Wasm
path supplies the same program, cursor and dynamic message to the
`parse_error` proof. Its cursor conditions and layout assumptions apply.

- When reporting is suppressed, `suppressed` resumes the caller with
  the failure flag set and proves that the final instructions return the
  saved index. On a tentative parse, `early` proves this result directly
  for the entire optimized body, including the real `parse_error` call
  and return. A required read of a missing row gives `trapped`.
- When reporting is required, [the handoff](../tests/DiagnosticExpectLink.bend)
  reaches the same recorder under the message, position, frame and
  capacity conditions below. At nonpositive depth the
  [return proof](../tests/DiagnosticReturn.bend) also follows the
  report back to the saved index. Positive-depth paths still end at
  the recording result.

[The non-tentative stops](../tests/DiagnosticExpectStop.bend) also run
the whole caller when the signed index is below the logical end. They
check the parameter slots that `W.enter` writes in reverse order,
the store to `failed` and the token check in the callee.

- A physical EOF row with the low bit of its flags set prevents a
  report. The whole execution then returns the old index. The proof
  checks that the result agrees with the resumed caller above.
- An absent row traps on the first unsigned check after the store.
  The proof links that trap to the invalid outcome at the call boundary.

### Returning from a report

For a mismatch that forwards a report at signed depth at most zero,
`DiagnosticReturn.complete` composes the checked fragments of
`parse_expect → parse_error → diagnose → diagnose_at → record_diagnostic`.
The parser's edited cursor stays suspended. Both recorder exits require
an empty operand stack and restoration of the 128-byte frame in
`Record.quit` or `Write.ended`. A broken recording has no continuation.
The result keeps the complete recorder output beside the caller flow.

`resumed` derives a normal return from input conditions. In addition
to the existing position, table and capacity conditions, `ranges`
checks that every old message interval is ordered, ends inside the
buffer and fits when added without wraparound. This is sufficient
even when an earlier match would skip a bad row. The theorem checks
both saved channel writes and the 72-byte frame release, then uses
the actual suspended locals to close the 32-byte frame on both token
branches. The remaining parser instructions return the original index
with the failure flag set, for both duplicate and fresh diagnostics.

The Bend proof uses disjoint slots and relative frame bases. It still
assumes the physical separation and space described above. Its local
channel exit rule accepts the 72-byte frame and delegates the frame
write to the interpreter. The existing text exit uses a 24-byte frame.
The trusted kernel and compiler plan are unchanged.

[The independent path check](../tests/diagnostic_memory.py) executes
the linked instructions, including runtime helpers, in one byte-addressed
memory. It checks an in-range token, both failed bounds and message
lengths 0, 1, 5 and 17 at zero or negative depth. For each layout it
leaves the message bytes and unspecified storage symbolic, appends,
then calls again with a full destination.
It checks each call's operands, globals and suspended frame bytes on
return, the final cursor, row, message, headers and unchanged storage.
An undecidable branch fails the check. Controls overlap the message
output with a live frame and mutate five return operands. Separate
native Wasm cases exercise bad old message ranges and a short physical
row after the parser store.

This bounded check is outside BendTT. A general linear-memory theorem
would need a checked relation between slots and byte ranges, including
non-wrapping address arithmetic, live frame separation, channel ownership
and capacity. Calls would have to thread that memory through both writes
and every return, preserving trap state. The current proof does not
establish those conditions for arbitrary pointers.

### Matching tokens

[The matching branch](../tests/DiagnosticMatch.bend) executes the entire
optimized `parse_expect` when the expected kind matches and the next
row satisfies the [fast-path conditions](../tests/DiagnosticAccept.bend).
The incremented 64-bit index must be below `c.end` in signed order,
within the physical slice in unsigned order and point to a kind other
than `T_INVALID` (255). The proof checks that the cursor advances,
clears the pending half, caches that byte and preserves `failed`.
The guard skips the diagnostic call and the caller returns the index it
saved before the match.

[The other successor cases](../tests/DiagnosticExpectEdges.bend) keep
the caller's snapshot in local 7 and the inlined `parse_next` snapshot
in local 5. A successor below the signed limit but outside the physical
slice traps in the complete optimized body. A separate lemma stops at
the last successful store. The index has advanced, the half-angle flag
is clear and the cached kind is unchanged.

[The refresh proof](../tests/DiagnosticExpectRefresh.bend) covers a
successor at or beyond the signed limit. The old index remains in the
cursor and must be tested separately.

- If the old index also reaches the limit, the code stores EOF without
  reading any token. If it is below the limit but the row is absent,
  the read traps. Both proofs run the original body without a loop budget.
- For a present last row the proof runs `W.budgeted` on the complete
  caller with one loop visit. It checks both exit branches and publishes
  the byte read from the old row, including a final 255. No backedge
  is taken.

Both returning paths check the return from `parse_next` and the final
return of the caller's saved index.

[A scan](../tests/DiagnosticExpectRetry.bend) starts when the successor
is readable and has kind 255. This is the other inlined copy of
`parse_refresh`. It reuses the [angle proof's scan](../tests/DiagnosticRetry.bend)
but checks the local slots, both saved indices and the two final stores
against this caller. The result publishes either the first non-invalid
kind or the last invalid kind allowed by the signed end. If another
read is allowed but the next physical row is missing,
[the failing iteration](../tests/DiagnosticExpectShort.bend) traps
before publication. The runtime tests check that the first invalid index
and byte are still in the cursor on that failure.

These two theorems use `W.budgeted` on the complete caller. For any
finite number of successful backedges they provide one additional visit
for the exit test or failed bounds check. They require a witness of the
corresponding row conditions for that scan. They do not prove termination
of an arbitrary unbudgeted loop.

The tests reject 20 edits of the checked source, 76 edits to the
encoded instructions and 64 changed proof inputs. The controls include
returning the incremented index instead of the snapshot, clearing the
wrong field and writing to `tentative` in place of the callee's write
to `failed`. Runtime matches include advancing from −1 to 0 without
reading the old row, a wrapping successor and empty or short slices.
Mismatches vary the high bits of the physical EOF flags independently
of the low bit and the cached kind.

## Namespace errors

When a namespace check fails, `parse_ns_error` builds a local
message from two byte slices and the spelling of a name. The name
token is an explicit argument. The cursor may refer to a different
token. The [source checks](../tests/diagnostic_ns.py) read the
declaration, empty initialization, three appends, call arguments and
destinations from the pinned checked IR. The general reader does
not capture this entire function. Its separate capture of
`token_text` supplies the source meaning of the inlined lookup.

The entry condition is [`Token.valid`](../src/Token.bend) on the name
token, program text and token table. It covers both signed misses and
valid in-range names.

- A negative index skips the table length read. An index at or above
  the signed length skips the row load after checking the length.
  [The missing-name proof](../tests/DiagnosticMissing.bend) follows
  both paths to the empty view at address 28160. The zero-length
  copy must start within or at the end of initial memory. That append
  preserves the first slice's bytes and advances the text revision.
  The final message is the prefix followed immediately by the suffix.
- [An in-range name](../tests/DiagnosticNamespace.bend) needs an
  unsigned row bound. Its signed 32-bit start and end, widened to
  words, must satisfy `start <= end <= text length` as unsigned values.
  The name can be empty. The proof follows the inline comparisons and
  the two field loads, checks the view against the captured spelling
  and appends its bytes between the original prefix and suffix.
  For a present row with invalid bounds, the same span hypothesis
  proves a fault in the captured `token_text` and an optimized trap
  before the second append.

[The handoff](../tests/DiagnosticNamespaceLink.bend) reads the third
revision of the local text and passes that slice to the same checked
`parse_error`, together with the original program and cursor. It
checks both saved channel counts and the 24-byte frame around the
call. The ordinary cursor and recording conditions still apply.
The scratch frame and the additional fresh channel are disjoint from
the inputs and the nested diagnostic's own frame and channel. Each
append must fit that channel and its unsigned 32-bit length. These
are allocation assumptions.

Runtime controls compare both live channels with the expected bytes.
They include empty and binary arguments, empty and whole-file name
spans, signed index extremes, skipped reports, duplicate notes and
cursor positions beyond the token table. Separate instances exercise
the real abort on reversed, out-of-range and negative byte offsets.
The negative controls change a source argument, a name bound, the
empty view, its exit depth, an append, the cursor argument and the
text revision.

## Closing a type argument list

[The checked source](../tests/diagnostic_angle.py) of `parse_angle_end`
first asks `parse_accept` for `T_GT` (40). When there is no pending
half-angle and the cursor's cached byte `kind` differs from 40, the
captured `parse_kind` returns the cached byte and `parse_accept` takes
its early false return. The source checks inspect these operands,
the early return and the two remaining statements in the checked IR.
Only `parse_kind` has a general source capture in this check.

[The proof](../tests/DiagnosticAngle.bend) quotes the entire optimized
caller, including the unused loop. It follows the branch that bypasses
`parse_next`, then reads both cursor fields again. For `T_SHR` (44)
it proves the write to `half_angle` at offset 37 and the return with
all other cursor fields intact. This path does not use a token row.
For every other byte in the domain [the handoff](../tests/DiagnosticAngleLink.bend)
passes the program, unchanged cursor and the 38-byte literal
`expected > to close type argument list` to `parse_error`. The literal
must match the active data at address 36680. The ordinary cursor,
diagnostic and recording conditions still apply. The parser's fatal
end check reads the current token row independently of the cached byte.

[The acceptance proof](../tests/DiagnosticAccept.bend) starts on the
same complete body. A cached `T_GT` or a pending half-angle, regardless
of the cached kind, makes `parse_kind` return 40. Let `next` be the
wrapping i64 sum of the old index and one. The proof requires `next`
strictly below the signed cursor limit, inside the token slice under
the unsigned bounds checks, and a kind other than `T_INVALID` (255)
in that row. It follows the inlined `parse_next` through the old-index
return, proves that `parse_accept` succeeds and that the caller returns
without reporting. Only the index, cached kind and half-angle flag can
change. The cursor now points to `next`, the cache holds its byte at
row offset 30, and the flag is clear.

[The EOF refresh proof](../tests/DiagnosticRefresh.bend) starts on that
same quotation and accepts either form of `T_GT`. Here `next` is at or
past the signed cursor limit, so `parse_next` calls `parse_refresh` with
the old index. The old index must also be at or past the limit. The
proof follows the refresh through both final stores, preserving the
index and setting the cache to `T_EOF` (0). The half-angle flag stays
clear. There is no token read, even when the slice is empty. The proof
then follows the old-index return, acceptance and exit past `parse_error`.

[The bad-successor proof](../tests/DiagnosticAdvanceTrap.bend) covers
`next` below the signed limit but outside the token slice under the
unsigned row guard. It proves that the same complete body traps before
reading the token or calling the reporter. A trap has no state in this
interpreter. The separate `moved` lemma checks the state just after
the cursor write. The half-angle flag is clear, the index is `next`
and the cache still holds the old byte. Runtime controls check the
entire memory and the stack and channel globals after the abort.

Both comparisons matter. On the last in-range token, `next` reaches
the limit but refresh still reads the old row. At the maximum signed
index, `next` wraps negative and can pass the signed test before
trapping at the unsigned row guard. The controls exercise these cases,
empty and short slices, and a negative signed limit. The checked-source
guards verify the `parse_accept` and `parse_next` operands, stores,
refresh calls and returns, plus the refresh bindings, entry guard,
EOF cast and final stores. Kernel controls change the byte offsets,
comparisons, branch depths and return values. Substituting the
successor for the old index in the refresh claim must also fail.

[The last-token proof](../tests/DiagnosticLast.bend) covers a readable
old row below the signed limit when the successor reaches the limit.
The refresh reads that row's kind at offset 30, keeping the index.
For any kind except `T_INVALID`, the first loop test exits. For
`T_INVALID`, the second test recomputes the signed successor bound
and exits. The stored byte in this second case is still 255. Both paths
clear the half-angle flag and accept without reporting.

This proof uses `W.exec` on a second quotation of the entire function.
The ordinary loop handler cannot repeat the emitted byte guard. Here the
existing `Unentered` rule executes the loop guard once and traps if it
reaches the quoted suffix. In the active refresh this suffix begins
after **both** exit branches. The other refresh, reached only after
advancing the cursor, stays behind the signed limit test and has a raw
suffix after its first exit test. The two encoding proofs cover exactly
the same optimized bytes. The audit checks both instruction spans,
callee bindings and all raw instruction lists, including their block
boundaries. Altering a byte after the active guard still invalidates
the encoding and changing its local in the quoted piece breaks the
split against the full body.

[The missing-current-row proof](../tests/DiagnosticLastTrap.bend) uses
that same whole-body quotation when the successor reaches the signed
limit and the old index still compares below it. If the unsigned check
rejects that old index, refresh traps before entering the loop. The
half-angle flag has been cleared but the index and cache have not been
updated. The runtime controls check these bytes, all other memory and
the globals on abort.

[The invalid-run proof](../tests/DiagnosticRetry.bend) covers a readable
`next` below the signed limit when its kind is 255. This time the caller
advances the index and stores that byte **before** entering refresh.
The loop starts by rereading this row. For any finite number of taken
backedges, each step requires the current kind to be 255, its wrapping
successor to be below the signed limit, and that successor to pass both
unsigned slice checks. The final row must have a different kind or no
signed successor below the limit. The latter exit can leave 255 in the
cache even if another row is physically present.

The theorem runs `W.exec` on `W.budgeted` applied to the complete original
quotation. For `n` taken backedges, the budget allows `n + 1` loop visits,
including the exit tests. Callees keep their original code. The ordinary
budgeter checks the single terminal backedge and keeps both outward
branch depths intact. A backedge with a nonempty stack or a visit past
the budget traps. The induction follows the real increment, slice guard
and row load. During this walk the cursor still holds the first invalid
index and byte. The two final stores publish the stopping row and byte,
the half-angle stays clear, and `parse_next` returns the original index.
Acceptance skips the reporter. This result is specific to the budgeted
execution.

[The short-slice proof](../tests/DiagnosticReloadTrap.bend) follows the
same retry loop through any finite number of successful backedges.
If the current kind is still 255 and the signed limit permits another
step, the next unsigned slice check can fail. The proof follows this
check to a trap in the complete budgeted caller. The trap carries no
state. Runtime controls check the remaining memory and globals, including
the stored first invalid index and byte and the cleared half-angle flag.

## Recording a message without notes

[DiagnosticMessage](../tests/DiagnosticMessage.bend) starts at the entry of
`diagnose_at`. At any signed instantiation depth it reserves a 72-byte frame,
opens the local array `full` and copies the input slice into a fresh channel.
The proof uses the local array and byte append operations of the interpreter.
The header occupies the first 24 bytes of this frame.

At depth zero or below, the optimized signed branch skips note construction.
The proof follows this branch and binds all seven operands of the linked
`record_diagnostic` call. They include the diagnostic table at offset 52 of
the same program, a view of the current revision of the local array, and
severity 1. The theorem `entered` identifies the resulting locals with
the entry of the [recording proof](record-diagnostic.md). Theorem
`recorded` then runs that body. It gives the same duplicate check, line,
column, appended message and row as its source rule.

[DiagnosticSites](../tests/DiagnosticSites.bend) covers a second path.
At positive depth, `Quiet` requires each active frame to exist and each
countdown value before the decrement to be positive as a signed word.
Every call token in that prefix must either be skipped by the signed
bounds or previous-token test, or refer to a token with the diagnostic's
source and start. The initial previous token is −1. There is no bound of
eight on the number of skipped sites. Only emitted notes count toward
that limit.

The induction in `looped` follows both continues in the optimized body.
It reads the stack in reverse, copies 16 bytes at offset 24 and, for an
in-range token, copies 32 bytes at offset 40. The second test reads the
u16 source and sign extends the i32 start. Each continue discards the
old row projections and preserves the message and saved channels.
`entered` and `recorded` then give the same call and recording result
as for nonpositive depth.

The bounds and memory assumptions of the recording proof still apply.
The 72-byte frame must fit alongside the callee's 128 bytes. The local
channel must be free, disjoint from all inputs and outputs, and large
enough for the message. Its length must fit in a u32. The alias list must
be empty and tables contiguous, with fields fitting their declared widths.
The result describes the message and table changes. The test checks the
epilogue instructions and their saved values separately.

## The location call inside a note

[DiagnosticLocation](../tests/DiagnosticLocation.bend) covers the location part of
the emitting path. It starts at the three loads that pass
the program, the call token and the local header to `format_token_location`.
It assumes the live locals have those values and the open text already
contains the preceding bytes of the note. The frame pointer and the
token come from the operands on the actual stack. The callee reads only
the text, source table and token table of this program.

`called` applies [the location proof](../src/LocationCases.bend) to the
linked body, including its decimal append helper. For every token and
incoming buffer this gives `LocationCases.answer`, including possible
faults. The proof checks the bytes for `<source>` and `<unknown>` from the
active data segments. On a successful buffer result, `continued` combines
the original bytes with the suffix, advances the local text revision and
follows the loop backedge with the shown count incremented by one.

This step needs space for the callee's 64-byte frame and a disjoint
output reservation of at least 130 bytes plus the program text length.
The updated local length must fit in a u32.

## One emitted note

[DiagnosticFirstNote](../tests/DiagnosticFirstNote.bend) connects the
entry of `diagnose_at` to recording with one note. Site zero emits
the note. Any higher active sites must pass the same skip checks
as on the quiet path. The theorem `skipped` applies the actual
countdown and continue steps in reverse stack order. It hands over
the resulting live locals at a count of one. No upper bound of
eight applies to this prefix. The theorem `single` gives the
one-frame case with an empty prefix.

Site zero's token must be in bounds and differ from the main diagnostic in source
or start. A negative signed `decl_node` skips the length read entirely. Otherwise
[DiagnosticAvailable](../tests/DiagnosticAvailable.bend) runs the signed
upper test on the node table of the same program, including when it
was used to select the original error token. A value equal to or above
the table length exits without reading a row. Local 23 now holds the
header. The proof carries the other live locals and the saved frames
forward through the three appends.
The source check matches the guards, flag initialization and three
literal appends on this path.

The second copy preserves the two words of the first row at offsets
24 and 32. Its 32 bytes start at 40 and end at 72. This allows
[DiagnosticNote](../tests/DiagnosticNote.bend) to read the declaration
word after checking the token. It checks the short circuit and both
flags against the optimized code and appends the heading, `declaration`
and ` called from ` using the active data segments.

When both bounds pass, [DiagnosticValue](../tests/DiagnosticValue.bend)
reads the node kind and token at offsets 16 and 20 in the same
64-byte row. A kind of 43
means that neither the struct nor enum branch is taken. It sets
`named` and appends the active image of `function value` in place of
`declaration`. No test of the declaration token runs, even if its value
is negative or beyond the token table. The choice of label comes from
the signed bounds on the declaration index and the checked kind.
For every other kind with a valid identifier, the label
uses the spelling of the declaration token between two backticks.
The location still belongs to the call site, independently of that
declaration token.

`Success` says the location specification returns a buffer with that
prefix and a suffix `ys`. For any such result, `recorded` derives the
machine's result, follows the backedge, checks the countdown exit and
passes the fifth or seventh text revision to `record_diagnostic`.
It covers both duplicate and new-row results, with space for the
complete message.

The stronger theorem `DiagnosticPositive.formatted` computes `ys` from
the text and both tables. It needs the formatter's
[ordinary entry condition](../examples/driver/location/conditions.json).
For a known file its path must lie in the text, and its nonnegative
text start must be at or before the call token's signed start, itself
at or before the end of the text. An unknown source number from the
token's u16 field selects `<source>` without requiring a source row.

[DiagnosticSpelling](../tests/DiagnosticSpelling.bend) applies
`LocationEntry.exact` to the captured formatter with the incoming note
prefix. On a known file [the result](../src/LocationText.bend) comes
from the path and the bytes between the file start and the token start.
`Refine.returned` preserves this successful value under wrapping
arithmetic. `LocationTree.source` identifies that value with the
answer of the linked location proof, discharging `Success` before the
recording step. The spelling theorem uses the same program, token and
prefix throughout.

The whole caller is re-encoded against the module. The single-note
theorems here leave the additional declaration cases and multiple
emissions to the extensions below. Invalid identifier spans and the
physical placement of the fresh channel remain outside the recording
proofs. No compiler proof count changes.

## Checking declaration tokens

[DiagnosticNames](../tests/DiagnosticNames.bend) starts with the declaration
kind and token in the locals read by the naming block. The test verifies
the whole block split against the optimized code. Kinds 5 and 7 set
`is_type` for structs and enums. Kind 43 takes the function-value
path. For all other i32 kinds, `begins` uses the sign-extended field
in the three comparisons with 5, 7 and 43. It proves that the
type flag stays clear and the function-value literal is skipped.

The first guard compares the token as a signed i32 with zero. Only
then may the code read the token header and compare the widened
number with the length. On either failure it branches past both byte
pushes. On success `choose` reads the `kind` byte at offset 30 of this
32-byte token and selects the identifier path exactly for `T_IDENT`
(value 1). The address calculation requires the unsigned row index to
be in bounds too. The linked argument proof preserves this fourth
column alongside `start`, `end` and `source`.

A negative declaration token, a token at or past the upper bound or
an in-range token of another kind gives the fallback label
`declaration`. The proof checks each early exit and the corresponding
live locals. None of these paths needs to compute a name slice.
The struct or enum flag still selects ` referenced at `. The other
declarations take ` called from `. The backedge and recording follow
with the fifth text revision.

## Backticks around identifiers

For declarations whose name is a token, [DiagnosticQuote](../tests/DiagnosticQuote.bend)
checks the two optimized single-byte pushes on either side of the
inlined `token_text` body. The two pushes use different locals. For
each, the proof starts with an open text channel, its 24-byte header at
frame offset zero and room for one more byte. It checks the header
address and runs the push with the interpreter's output model, carrying
the entire byte prefix. The length and cursor must both advance by one
before the text path resumes. The byte is 96 and the revision advances
once. The previous frame state stays live across each segment.

[DiagnosticToken](../tests/DiagnosticToken.bend) runs the inlined
`token_text` on the same program and declaration token. Both signed
and unsigned bounds checks must pass. The signed `start` and `end`
words in the row at offsets 8 and 12 must satisfy
`0 <= start <= end <= len(text)`. Empty identifiers are allowed.
[DiagnosticSplice](../tests/DiagnosticSplice.bend) proves that the
packed view equals the result of the separately captured and evaluated
`token_text`. Subtraction and addition on these bounds give its exact
byte length and end. The append preserves all prior bytes and joins the
slice of program text at those offsets.

[DiagnosticIdentifier](../tests/DiagnosticIdentifier.bend) carries
the live locals through both pushes, the splice and the `named` flag.
[DiagnosticChoice](../tests/DiagnosticChoice.bend) runs this block
after the guards and both loads. The active connector is
` referenced at ` for a struct or enum and ` called from ` otherwise.
The message revision before the location call is six for a
quoted identifier and four for the other proved paths. The recording
proof checks the corresponding revision after appending the location.

## One note among skipped and repeated sites

[DiagnosticRevisit](../tests/DiagnosticRevisit.bend) covers a single
note at any active index `i`. The proof checks that the signed depth
is positive and equals `1 + i` plus the length of the skipped prefix.
It walks the newer frames first, from `depth - 1` through `i + 1`.
Each must have a negative or out-of-range token or point to the main
diagnostic's source and start. Frame `i` meets the declaration and
token conditions above. Only this frame supplies the note prefix,
spelling and location. The proof uses the locals that the walk left
at this frame.

The loop carries the emitted token in local 7, the remaining count
in local 8 and the number shown in local 6. The proof checks that the
formatter returns with the correct revision, that the first two
locals survive and that the number shown becomes one.
[DiagnosticRepeat](../tests/DiagnosticRepeat.bend) then runs the
countdown, the 16-byte site copy and the token guards on each remaining
iteration. In addition to the skips allowed above, an older frame may
repeat the token from frame `i` even with a different declaration.
The duplicate branch continues without copying the token. For a
different in-range token, the proof checks the 32-byte copy and
compares both source and signed start with the main position. Each
continue discards the obsolete row and retains the text, revision and
previous token. The shown count stays at one however many frames
remain. All visited frames must be in bounds.

The `repeated` theorems use this induction at the `diagnose`, `cg_fail`,
`cc_fail`, serial `cg_body_fail` and reporting `parse_error`,
`parse_ns_error`, `parse_angle_end` and `parse_expect` handoffs.
They include the formatter's ordinary input requirements and the
recorder's position and capacity conditions. Multiple emissions remain
outside these theorems.

## From the eighth location call through recording

[DiagnosticBoundary](../tests/DiagnosticBoundary.bend) starts with
seven notes already shown. It assumes the live program, call token,
remaining frame index, saved channels and frame, and the current
message and revision. The bytes supplied to the theorem include the
earlier notes and the heading, label and connector of the eighth.
How those bytes were produced is outside this proof.

Given the formatter's entry condition, `finished` appends the location
computed from the program, advances the revision and takes the
backedge with eight notes shown. The guard proof checks both sides of
the cutoff. With seven shown, a positive signed frame count permits
another visit. With eight shown, `eight` exits before any further row
read even when the remaining count is positive. No condition on older
frames is needed. The handoff checks the saved channels, frame and
final revision. Under the recorder's ordinary position and space
conditions, `recorded` proves the duplicate or new-row result for
these exact bytes.

## Eight consecutive emissions from entry

[DiagnosticRun](../tests/DiagnosticRun.bend) proves a more specific
case all the way from `diagnose_at` and from `diagnose`. Here the
theorem constructs the message that reaches the eighth location call.

* Any number of newer frames may be skipped before the first note.
  The first emitting frame is at index `base + 7`. It can use any of
  the covered labels including a quoted identifier.
* Each of the next seven frames emits. Its token is in range, differs
  from the previous emitting token and points away from the main
  diagnostic in source or start. It meets the same declaration
  conditions as the first frame. Each visit checks the signed
  countdown and the bounds of its frame. Skips between these emissions
  are outside this case.
* The earlier `base` frames go unread. The theorem derives the count
  of eight from the first emission and seven i64 increments. It uses
  the cutoff and recording handoff above, without any condition on
  these earlier rows.

[DiagnosticSeries](../tests/DiagnosticSeries.bend) runs each later
visit on the text, revision, count and previous token returned by its
predecessor. The label and linked formatter together advance the
revision six times for a quoted identifier and four times otherwise.
Each formatter call has its own entry condition
on the accumulated bytes. The recorder's position, row and capacity
conditions apply to the final message. Only `diagnose` and
`diagnose_at` have this specialized theorem deriving the final count.

## Interleaved notes and skips

The `mixed` theorem in [DiagnosticRun](../tests/DiagnosticRun.bend)
starts at `diagnose_at` and allows skips before, between and after
the emissions. Every note may use any of the covered labels.
The `interleaved` theorems use this result at the same seven reporting
handoffs as the one-note case above.

The first label starts at revision one. The later labels start at the
revision of the accumulated message, even across intervening skips.
[DiagnosticValue](../tests/DiagnosticValue.bend) carries that arbitrary
starting revision through the bounds checks, declaration lookup,
token spelling and connector. It uses the same program and node table
on each visit. A quoted identifier appends the heading, opening quote,
token bytes, closing quote and connector. Function values and fallback
labels append a heading, label and connector. The formatter adds the
location in one more revision in either case.

After the first emission at index `base + n`, the proof visits
`n` frames in descending order. The first `Site` marker describes frame
`base`, the next describes `base + 1`, and `All` marks every remaining
index as emitting. [DiagnosticVisits](../tests/DiagnosticVisits.bend)
checks each prediction against the source values. Each visit needs
a positive signed countdown, room for another note and a frame in
bounds. A predicted skip must satisfy the invalid-token, duplicate
or main-position test. A predicted emission must pass all the token,
declaration and formatter tests for the current text. The prediction
determines only the expected output and its conditions. Target execution
uses the jump depth from the actual token tests to choose between
appending and continuing. The recording handoff checks the expected
revision against the one left by this execution.

The induction carries the resulting text, revision, count and last
emitted token through every step. A duplicate of that token stays
suppressed across skips, but becomes eligible after a different token
emits. If `base` is zero, the countdown exits at exhaustion. Otherwise
the entry condition requires the computed number shown to be eight,
so no row of the unused prefix is read. In both cases the ordinary
recorder conditions apply to the resulting text.

## Rechecking the recording paths and location call

Run the separate check with `FOLDER` set to the directory containing
`Module.wasm`, `Checked.json` and `Stats.json` from the pinned `-O2` build.
The caller and formatter source files listed in `Checked.json` must be available
at their recorded paths. The test checks their syntax, replays the
projection from the quoted rows, regenerates the proof and rechecks it
in BendTT. It audits both the captured tree and the entry condition.
The proof starts at `diagnose` and checks nested instruction spans
and links for both calls of `diagnose_at`. It checks the instructions of
`parse_error` against its encoding and the link to this same `diagnose`.

```sh
python3 tests/diagnose_at.py "$FOLDER"
```

[The test](../tests/diagnose_at.py) changes source operands and instruction
bytes, checks for stale evidence and rechecks the affected execution
lemmas with different instructions. Shifting the stack field or the
token end column must also fail the program equality at the handoff.
[The runtime control](../tests/diagnose_at.mjs)
calls the original optimized bodies, both directly and through `diagnose`.
It covers a repeated diagnostic with no remaining row capacity, empty
and binary messages, negative depth, skipped sites and an inactive frame
beyond the depth. The single-note cases exercise a real path with line
and column, a fallback source and a minimum signed declaration index.
The caller also takes both positive-depth paths with an out-of-range
token and with a valid token whose start and end are negative.
The last emitting site is also tested after eleven skips. Processing
that site as a further skip must fail the handoff proof. Repeated
sites after emission are tested with a different declaration on older
frames and an inactive frame after the top. A mixed case puts the
named frame at index eight, after nine skips in visit order. Invalid
tokens and main-position tokens separate the remaining duplicates.
Inverting the duplicate comparison or dropping the previous token from
the live locals must fail the proof. The test rechecks changes to the
bounds, token copy, position comparisons and continue targets in the
state after emission as well as before it. Stopping at seven, allowing
a ninth note and handing off the wrong revision each fail a kernel
check. Calls through the two code generators and the serial body
reporter use chains of 7, 8, 9 and 17 emitting sites with a distinct
label on the last allowed note. These calls are runtime controls for
the eighth-note proof's initial state. The consecutive-emission tests
from entry alternate real locations and `<source>` to check visit
order. A separate kernel control changes the source count increment.
All eight entry points also run through two to eight interleaved
notes with skipped duplicate, invalid and main-position tokens.
With eight notes the next eligible frame must go unread. A kernel
control rejects a condition allowing unread frames with only seven
notes shown. Another rejects a continue handled as a return from
the formatter. The controls also mix struct, enum, function-value,
plain identifier and fallback labels at two, seven and eight notes.
Starting a later label from the shown count instead of the incoming
message revision must break the proof.
The location cases include a second source with a nonzero text start,
an empty path at the end of the text and a token just after a newline.
Changing the formatter's token table or its signed upper bound must
break the corresponding proof. Additional controls for each code
generator check negative and very large node numbers, signed token
loads and duplicate handling. They also change the node bounds,
token load and argument selection while retaining the proof goals.
The declaration may be exactly the length of the node table or the
largest signed word. Changing the field offset or the upper comparison
must break the corresponding proof.
The body emitter tests vary both flags, compare every byte of memory
on the parallel path and check both reporting and duplicate suppression
on the serial path. Changing an offset, the store value or the forwarded
arguments must break a corresponding proof. Additional controls select
a function value at the first and last nodes and require both loads,
the exact kind comparison and the `named` flag update. The tests
change the three kind comparisons individually. They exercise the
neighboring tags, zero and both signed i32 extremes on the real body.
Identifier cases include empty slices at either boundary, the whole
text and interior spans. Controls change the byte column, the signed
guards, the view bounds and packing, the captured end field, the
append operands and both the fallback and connector addresses. A
non-identifier with unusable byte offsets exercises the early exit.

## The unsigned load

The token's `source` is a u16 at offset 28. The backend reads it with
`i32.load16_u` and alignment 2. `LoadU16` accepts only a u16 field, and the
signed `LoadS16` accepts only an i16 field, so an incorrect extension traps
in the interpreter. Row fields of type u16 can also be read in ordinary
source models. They hold their magnitude, like u8 and u32 fields.

## Check it

The full test suite runs this after it has built the compiler module.
`FOLDER` is a directory with `Module.wasm`, `Checked.json` and `Stats.json`
of an `-O2` library build.

```sh
python3 tests/diagnostic_call.py "$FOLDER"
```

[The test](../tests/diagnostic_call.py) reads the branch, the snapshot and
both argument lists from the checked IR, and compares the quoted
instructions with the bytes of the module. It rejects

- 12 source changes while reading the IR, such as another comparison, row,
  receiver or message, and 2 consistent ones in the theorem,
- 18 instruction changes, each requoted and checked against the unchanged
  theorem. They include wrong field offsets, a signed load, swapped arms, a
  nonzero fallback, another message and another callee.

[A Node control](../tests/diagnostic_call.mjs) runs the same body with a
recorder in place of `diagnose_at`, for row counts 0, 1 and 4 and tokens at
the signed 32- and 64-bit limits. It also observes a difference for each of
the 16 changed bodies that still call `diagnose_at`.

## Lines and columns

`record_diagnostic` and `format_token_location` inline the same loop, which
turns a byte offset into a line and a column. It reads `p.text` from the start
of the source and starts column one of the next line after each newline.

[The loop proof](../tests/LineCount.bend) covers this loop in both optimized
bodies, for any older locals and any starting counters:

- `enters` gives the exact locals and exit for every positive budget, cursor
  and limit, including a limit below the cursor.
  A read outside the text traps.
- `counted` states that a range inside the text leaves the line and column of
  `place`, which follows the source rule byte by byte. Counters wrap at 2^64
  like the source.

This proves neither function. The test checks which source expressions bound
the range, but not that their values and the initial counters reach the loop's
locals. The program is a read-only record, while
`record_diagnostic` also writes to it. The state is an idle one, one with a
reserved frame, or an output buffer without new bytes. After
`format_token_location` has appended the path, the interpreter does not allow
another table read, because the output might be the text itself. So the
theorem does not yet apply to its executions with a nonempty path.

```sh
python3 tests/line_count.py "$FOLDER"
```

[The test](../tests/line_count.py) compares the loop bytes with the module and
reads the update rule from the checked IR. It rejects 14 source changes in
each function and 16 instruction changes, such as another newline byte, an
inclusive limit, a wrong column reset and a wrong branch.
