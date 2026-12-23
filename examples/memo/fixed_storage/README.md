# Fixed-storage query

`cc_fixed_storage(p, type_id)` says whether a type has the same storage in
every value. The [laws](LAWS.bend) compare its answer **and the returned
program** with [the rule](../../../src/StorageRule.bend) for every table,
key and cache state.

| Type | Answer |
| --- | --- |
| Negative or out-of-range key | true, tables unchanged |
| Matching tag and nonzero code at bit 12 | true only for code 2, tables unchanged |
| Integer | `storage` is 0 |
| Reference | `length_storage` is not 0 |
| Fixed array, or limited array with a count | that of the element |
| Any other array | false |
| Enum with a variable mode | false |
| Struct, enum or tuple | every field that is not padding has fixed storage |
| Anything else | true |

A miss stores its answer in bits 12 and 13 of the memo word. The search
stops at the first field without fixed storage, so later siblings keep
their old cache entries. A stale entry is returned as it is. The laws make
no claim that an arbitrary incoming cache is fresh.

The [entry condition](conditions.json) is described under
[ranked fixed storage](../../../docs/contracts.md#ranked-fixed-storage).
The `succeeds` law uses it to exclude failures. The other laws need no
such premise.

## Reproduce

Set `SELFHOST` to the pinned selfhost directory and run from the root

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_fixed_storage --wasm -O2 --coverage "$SELFHOST"
```

Then give the printed module.json to

```sh
python3 tests/fixed_storage.py "$receipt"
```

The [test](../../../tests/fixed_storage.py) rejects changed checked IR,
source text, entry conditions and Wasm bodies. It also runs the original
body on a small type graph, comparing the whole memory after each call.
