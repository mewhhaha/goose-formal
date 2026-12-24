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
The laws make no claim that an incoming cache is fresh.

The [entry condition](conditions.json) is described under
[ranked frames](../../../docs/contracts.md#ranked-frames). The `succeeds`
law uses it to exclude failures and to bound the answer. The other laws need
no such premise.

`cc_root_component_size` is proved here as a part of `cc_frame_size`. It also
has [a proof of its own](../root_component_size).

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
