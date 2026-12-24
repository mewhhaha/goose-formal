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

## In the compiler plan

`examples/compiler.json` lists the function, with a generated proof. That
proof uses the general rules for statements and loops, and
[its condition](../examples/loops/record_diagnostic.json) is about the
arguments only. The proof above came first. It stays as a second statement
about the same body, written with other rules, and `tests/record_diagnostic.py`
changes the source and the instructions under it.

The plan also lists its callers `warn_at` and `warn`, whose
[conditions](../examples/loops/warn.json) include the one of `record_diagnostic`.
`warn_at` passes `p.warnings` as the table. `warn` takes the position from a
token, and its compiled code keeps a copy of that token in its frame during
the call.

The two differ in how they place memory. Above, `dest` is a table apart from
the fields of `p` that the body reads, and the message append and the row push
each open their own output buffer. In the plan, `dest` is `p.diagnostics`.

The usual assumptions of the interpreter apply to both: tables are contiguous,
the resolver's alias list is empty, a new row fits, and the frame fits below
the stack limit. The segmented lookup and the abort calls trap.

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
compiler module and compares 64 KiB of memory with the source rule. The
calls include matches, different messages, invalid ranges, missing sources
and full tables. It also calls `warn_at` and `warn`, with tokens inside and outside
of the table. For an abort it only checks that the call stops, not why or
what it wrote before, and it does not compare the stack frame. It observes each
of the 26 instruction changes, and nine changes to the two callers.
