# Root component size query

`cc_root_component_size(p, type_id)` gives the bytes that a field takes in a
root struct. It is 10 for an encoded integer, which keeps the room of its
widest encoding there, and `cc_frame_size(p, type_id)` for any other type.
`cc_frame_size` calls it back for the fields of a root struct. The
[laws](LAWS.bend) compare its answer **and the returned program** with
[the rule](../../../src/FrameRule.bend) for every table, key and cache state.

The [entry condition](conditions.json) asks for a type that is negative or
has a row, and then for the [ranked frames](../../../docs/contracts.md#ranked-frames)
of `cc_frame_size`. The first part is needed because this function reads the
type before `cc_frame_size` can answer 0 for it. The `succeeds` law uses the
condition to exclude failures and to bound the answer. The other laws need no
such premise.

The proof of the query is the one of [cc_frame_size](../frame_size). Only the
names of its locals, calls and constants differ, and
[BINDINGS.bend](BINDINGS.bend) lists them.

## Reproduce

Set `SELFHOST` to the pinned selfhost directory and run from the root

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_root_component_size --wasm -O2 --coverage "$SELFHOST"
```

Then give the printed module.json to

```sh
python3 tests/root_component_size.py "$receipt"
```
