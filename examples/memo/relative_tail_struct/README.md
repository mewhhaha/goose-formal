# Relative tail query

`cc_relative_tail_struct(p, id)` says whether a record ends in a growing
array and holds a link relative to itself. The [laws](LAWS.bend) compare
its answer **and the returned program** with
[the rule](../../../src/TailRule.bend) for every table, key and cache state.

| Type | Answer |
| --- | --- |
| Negative or out-of-range key | false, tables unchanged |
| Matching tag and nonzero code at bit 24 | true only for code 2, tables unchanged |
| Anything but a declared struct with a tail, a root struct, or a size class other than 2 | false |
| Tail is a grow or grow-shrink array, but not a self-relative run | the prefix is plain, and the struct or the array's element holds a self-relative link |
| Tail is another type | the prefix is plain and this query is true for the tail |

The prefix is plain if every field before the tail that is not padding has
fixed storage and no region width. A miss stores its answer in bits 24 and
25 of the memo word, and the queries it makes store theirs. The laws make
no claim that an incoming cache is fresh.

The [entry condition](conditions.json) is described under
[ranked tail records](../../../docs/contracts.md#ranked-tail-records).
The `succeeds` law uses it to exclude failures. The other laws need no
such premise.

## Reproduce

Set `SELFHOST` to the pinned selfhost directory and run from the root

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_relative_tail_struct --wasm -O2 --coverage "$SELFHOST"
```

Then give the printed module.json to

```sh
python3 tests/relative_tail_struct.py "$receipt"
```

The [test](../../../tests/relative_tail_struct.py) rejects changed checked
IR, source text, entry conditions, links and Wasm bodies. It also runs the
original body on a small type graph, comparing the whole memory after each
call.
