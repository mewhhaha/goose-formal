# How record_diagnostic adds a row

[Issue #126](https://github.com/mewhhaha/goose-formal/issues/126) also asks
for the callees of `diagnose`. `record_diagnostic` is the one that stores a
message. It looks for a row of `dest` with the same source, start and
message, and returns when there is one. Otherwise it turns the start into a
line and a column, appends the message to `p.messages` and pushes one
64-byte row to `dest`.

[The proof](../tests/record/Record.bend) covers the complete optimized body at
the pinned compiler `2ac92981326333b71a1e6b3c911c69171c149cca`. `split` shows
that the quoted parts, in order, are the whole body. `recorded` states that
running them gives exactly the result of `source`, for every program text,
message buffer, source table, diagnostic table and argument that meet these
conditions:

- The table has fewer than 2^63 rows.
- When the source number is valid, `start` lies between the start of that
  source and the end of the text, and is below 2^63.
- The message fits in the spare capacity of `p.messages`.

The result includes the added length in the header of `p.messages` and the
new end of its buffer, next to the message bytes and the new row.

A row whose message range is reversed or lies outside `p.messages` stops
both sides, like the bounds check in the compiler. The stack pointer has its
old value on both normal exits.

| File | Part |
| --- | --- |
| [Compare](../tests/record/Compare.bend) | the inlined `same_bytes` loop |
| [Visit](../tests/record/Visit.bend) | one row of the search |
| [Search](../tests/record/Search.bend) | the search over all rows |
| [Position](../tests/record/Position.bend) | the range test, line and column, with the [loop proof](diagnostic-call.md#lines-and-columns) |
| [Write](../tests/record/Write.bend) | the appended message and the new row |
| [Record](../tests/record/Record.bend) | the source rule and the joined statement |

## What is not proved

The function is not in `examples/compiler.json` and does not count as
proved. The statement joins the parts with rules of its own, which the
interpreter does not have yet:

- `dest` is a table apart from the fields of `p` that the body reads. In the
  compiler it is `p.diagnostics` or `p.warnings`, and the body reads neither
  through `p`.
- The message append and the row push each open their own output buffer. The
  message, the frame, `p.text`, `p.messages`, `p.sources` and `dest` do not
  overlap.
- The state during the message append has no stack frame, since those
  instructions do not use it. The row push starts with the 128-byte frame
  again, by definition.
- The search repeats with the runner `visits`, which gives the comparison inside
  each visit its own budget. A search over n rows gets n + 1 visits or more.
- After the search ends, the rest of the block runs. After a match, only
  the epilogue runs. `finish` reads this from the block structure.

The usual assumptions of the interpreter apply: tables are contiguous, the
resolver's alias list is empty, a new row fits, and the frame fits below the
stack limit. The segmented lookup and the abort calls trap.

## Check it

The full test suite runs this after it has built the compiler module.
`FOLDER` is a directory with `Module.wasm`, `Checked.json` and `Stats.json`
of an `-O2` library build.

```sh
python3 tests/record_diagnostic.py "$FOLDER"
```

[The test](../tests/record_diagnostic.py) prints the function and its
`same_bytes` from the checked IR, with field offsets, row sizes and operand
types, and compares that text with the one the source rule was written from.
The step from this text to `source` is read by a person. The test changes
literals, names, fields, operators, assignments, ranges and row sizes, and
leaves out later statements, and rejects all of these changes. It also compares the quoted
instructions with the bytes of the module, and rejects 26 instruction
changes, each requoted and checked against the unchanged theorem.

[A Node control](../tests/record_diagnostic.mjs) calls the function in the
compiler module and compares 64 KiB of memory with the source rule. The 1,560
calls include matches, different messages, invalid ranges, missing sources
and full tables. For an abort it only checks that the call stops, not why or
what it wrote before, and it does not compare the stack frame. It observes each of the 26 instruction changes.
