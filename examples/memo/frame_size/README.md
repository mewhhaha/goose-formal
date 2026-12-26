# Frame size query

`cc_frame_size(p, type_id)` adds up the bytes that a value of a type takes
in a frame. It calls itself and `cc_root_component_size`, which calls it
back. The [laws](LAWS.bend) compare its answer **and the returned program**
with [the rule](../../../src/FrameRule.bend) for every table, key and cache
state.

| Type | Answer |
| --- | --- |
| Negative or out-of-range key | 0, tables unchanged |
| Matching tag and bit 21 set | the cached frame, tables unchanged |
| Image | 24 |
| Self-relative run | 32 |
| Root struct | the frames of its fields, with 10 for an encoded integer |
| Struct with a relative tail | 8 more than the frame of the tail |
| Other declared struct | its size, with each field's size replaced by its frame |
| Tuple | the frames of its fields, with 8 for a reference or a sized integer |
| Declared enum | the tag size and the largest payload, and 8 more if it has a region width |
| Anything else | its size |

Padding fields of structs do not count. A miss stores its answer as an i64
beside the memo word and sets bit 21, and the queries it makes store theirs.
The [readback proof](../../../src/FrameReadback.bend) shows that the final
write preserves every other row of the table returned by the children.

The [entry condition](conditions.json) is described under
[ranked frames](../../../docs/contracts.md#ranked-frames). The `succeeds`
law uses it to exclude failures and to bound the answer. The `retry` law
uses it on the first call only. Querying the same key on the returned
program gives the same answer and leaves the program unchanged.

A stale hit also repeats. For example, a cached 5 for an image yields 5
both times even though the image rule would give 24.

## Fresh computation for open arrays

An array is open when it has variable length or when its mode is limited
and its count is negative. The [cold proof](../../../src/FrameFresh.bend)
clears column 25 of the requested row. This forces the image test and the
frame computation to run again. Neither visits the element. Given an
in-range key that fits the signed i32 cast, `cold_array` proves that this
call returns 24 and publishes both entries. No premise about the old
cache is needed.

For a matching frame hit, `fresh_array` uses the row invariant that the
stored frame is 24. The hit and the cold call then return the same
size, with their respective tables. Clearing just bit 21 would leave a
stale false image answer in force. [The runtime cases](../../../tests/frame_size.mjs)
exercise this distinction for both array modes.

[Issue #22](https://github.com/mewhhaha/goose-formal/issues/22) remains
open for general agreement, including nested lookups and preservation
of a validity invariant across the entire table.

`cc_root_component_size` is proved here as a part of `cc_frame_size`. It also
has [a proof of its own](../root_component_size).

## Applying the Wasm theorem

The new laws are about `Model.run`. In an optimized receipt, the generated
`Target.compiled` theorem takes a successful model evaluation and yields
the same answer and returned program for the linked Wasm bodies. For
`retry`, apply it first to the original rows and then to the returned
rows. For `fresh_array`, apply it once to the original rows and once to
the rows with column 25 cleared at the queried key. The receipt checks
the general theorem and the model laws separately. These pairs of
applications are not additional checked Wasm theorems.

## Reproduce

Set `SELFHOST` to the pinned selfhost directory and run from the root

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_frame_size --wasm -O2 --coverage "$SELFHOST"
```

Then give the printed module.json to

```sh
python3 tests/frame_size.py "$receipt"
```

The [test](../../../tests/frame_size.py) rejects changed checked
IR, source text, entry conditions, links and Wasm bodies. It also runs the
original bodies of both functions on a small type graph, comparing the whole
memory after each call.
