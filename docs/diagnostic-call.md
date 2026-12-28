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

This path does not cover callers of `diagnose` or the handoff at positive
depth. The compiler plan covers `record_diagnostic` and
`format_token_location`. Some callers have
[incomplete proofs up to this call](wasm.md#errors-reported-to-an-unproved-function).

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
entry of `diagnose_at` to recording with one active frame. Its call
token must be in bounds and differ from the main diagnostic in source
or start. A negative signed `decl_node` skips the declaration lookup.
The source check matches the guards, flag initialization and three
literal appends on this path.

The second copy preserves the two words of the first row at offsets
24 and 32. Its 32 bytes start at 40 and end at 72. This allows
[DiagnosticNote](../tests/DiagnosticNote.bend) to read the declaration
word after checking the token. It checks the short circuit and both
flags against the optimized code and appends the heading, `declaration`
and ` called from ` using the active data segments.

`Success` requires the location specification to return a buffer with
that prefix and a suffix `ys`. The theorem derives the machine's result
from this specification. It follows the backedge, checks the countdown
exit, and passes the fifth text revision to `record_diagnostic`.
`recorded` covers the duplicate and new-row results under the same
conditions as before, with space for the entire message including `ys`.

The whole caller is re-encoded against the module. Nonnegative
declaration indices on an emitting path, multiple active frames when
a note is emitted, and the physical placement of the fresh channel
remain outside these theorems.
No compiler proof count changes.

## Rechecking the recording paths and location call

Run the separate check with `FOLDER` set to the directory containing
`Module.wasm`, `Checked.json` and `Stats.json` from the pinned `-O2` build.
It regenerates the proof and rechecks it in BendTT. The proof includes
`diagnose` as its root and checks the nested instruction spans and links
for both calls of `diagnose_at`.

```sh
python3 tests/diagnose_at.py "$FOLDER"
```

[The test](../tests/diagnose_at.py) changes source operands and instruction
bytes, checks for stale evidence and rechecks the affected execution
lemmas with different instructions. [The runtime control](../tests/diagnose_at.mjs)
calls the original optimized bodies, both directly and through `diagnose`.
It covers a repeated diagnostic with no remaining row capacity, empty
and binary messages, negative depth, skipped sites and an inactive frame
beyond the depth. The single-note cases exercise a real path with line
and column, a fallback source and a minimum signed declaration index.
Repeated sites and the eight-note limit are runtime controls.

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
