# One root index publication and read-back

Run this [opt-in check](../tests/root_index.py) from Formal with the
[pinned tools](../GUIDE.md). Use the original default `-O2` coverage archive
including the `check_root_head` member, a separately recorded manifest digest
and the goose-to-wasm checkout at `2ac92981326333b71a1e6b3c911c69171c149cca`.

```sh
python3 tests/root_index.py "$ARCHIVE/module.json" --checkout "$GOOSE" --expect-manifest "$MANIFEST_SHA256"
```

The test reconstructs the offline inventory, verifies checkout bytes,
checked IR, statistics, optimized function indices and reader receipt,
then replays that receipt with `--kernel-only --require-current`.
No compiler rebuild or new receipt is needed.

## Concrete runtime case

[Node](../tests/root_index.mjs) calls the complete optimized writer (490)
then reader (489). A fresh page holds a Checker and three disjoint tables.
The fixture supplies an empty forwarding list and four published roots.
Row 3 has key 4 and root field 10. The writer receives the row index 3.

* Six contiguous i32 slots are reserved for `root_nodes`. The length grows
  from 2 to 5 and its pool cursor advances from 8 to 20 bytes. The result
  is `[0, 1, -1, -1, 3]`.
* Every byte outside the new slots, length and cursor must stay unchanged,
  including the prefix, spare slot, roots and opposite `root_symbols = [2]`.
  Key 4 reads back 3. Key -1 still reads back 2.
* Separate copies re-encode the fill as -2, the length as key + 2, or the
  destination index as row 3. Each must validate, run and produce its own
  specific wrong array before the corresponding assertion rejects it.

The reader has a conditional BendTT proof. Eight entry and captured-source
evaluations compare keys 0 through 5, -1 and -2 against the observed result.
They distinguish widening a stored signed -1 from returning a missing key.

## Open writer proof

Ordinary capture stops at `checker.goose` line 902, checked IR node 64948,
on `c.root_nodes.resize(value + 1, -1)`. The standalone growth projection
expects a Loop at instruction 2 where this body has a Block. Only instruction
decoding is used for the mutations. A checked resize transition for this
receiver remains open, as do allocation, alias handling, prior row publication
and whole-writer replay. No test requires capture to keep failing.
