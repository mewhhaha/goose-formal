# One root index publication and read-back

Run this [opt-in check](../tests/root_index.py) from Formal with the
[pinned tools](../GUIDE.md). Set `GOOSE` to the goose-to-wasm checkout at
`2ac92981326333b71a1e6b3c911c69171c149cca`. The default `-O2` module
contains the reader's Wasm body even when its coverage group omits the
reader proof. Keep each retained bundle intact, including its member files.

## Separate coverage and reader bundles

Set `ARCHIVE` to the coverage directory and `READER` to the independently
retained `check_root_head` **receipt.json** alongside its proof artifacts.
For the reviewed 17-member archive and reader, run

```sh
python3 tests/root_index.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest 3c94d1641716de832e11fe763f901c92a2aa7600bdbbcd3680d0f9dcf830f69f \
  --reader-receipt "$READER" \
  --expect-reader f0788138588144a26d1570c09419d62f53bc4211ff730e9c27528ae0d562265c
```

## Coverage with the reader already included

To locate the reviewed bundles under a retained build directory, compare
the following output with the independently recorded digests here.

```sh
find "$RETAINED" -type f \( -name module.json -o -path '*/function-64866/receipt.json' \) -exec sha256sum {} +
```

The original three-member group covers `check_root_head`, `life_slice_slot_params`
and `opt_mul_safe`. Starting with its retained `function-64866/receipt.json`,
use the enclosing archive with this manifest digest. Other groups may have
the same reader digest but different manifests.

```sh
ARCHIVE=$(dirname "$(dirname "$READER")")
python3 tests/root_index.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest 7e1a28229442b643f50e3a4d8a09e2dd08a20baa79e913db9ef5a104e63f616b
```

Both modes reconstruct the coverage inventory and verify the source files,
checked IR, statistics and optimized indices. The second digest in separate
mode authenticates the reader's own artifact manifest. In combined mode
the inventory binds that digest. Before replay, the check compares build
and tool identities, verifies the reader artifacts, and reproduces root
64866's checked rows, source capture and Wasm projection from the coverage
inputs. It runs `--kernel-only --require-current` on the unchanged receipt.
Neither mode rebuilds the compiler or adds a member to the archive.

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

## Writer proof

[The writer proof](../examples/checker/root-index/LAWS.bend) covers every
admitted key, root and pair of tables, and the complete optimized body.
A nonnegative key updates `root_nodes` and a negative key updates
`root_symbols` at `-key - 1`. The other table is returned unchanged.
[RootTables](../src/RootTables.bend) proves that each older row except the
key's keeps its value, that every new row in front of the key holds -1,
and that the key's row holds the low 32 bits of the root. The result law
also applies the `check_root_head` formula to the new tables and obtains
the root that was stored.

The [entry condition](../examples/checker/root-index/conditions.json)
requires a root that fits i32, a selected table whose length is not
negative as an i64 and a new length of at most 2^32 - 1. The
[trust notes](trust.md#enlarging-arrays-inside-a-record) state the memory
assumptions. The [rejection test](../tests/root_writer.py) changes the
key's sign test, the lengths, the fill values, the published counts and
cursors, the element scale and the selected table. Verify the member and
its rejection paths with

```sh
./gooxedo verify "$GOOSE/selfhost/main.goose" check_root_index examples/checker/root-index \
  --contracts examples/checker/root-index/conditions.json \
  --module "$GOOSE/selfhost/checker.goose" --wasm -O2
PYTHONPATH=.:tests python3 tests/root_writer.py "$PROOF"
```

where `PROOF` is the printed proof directory.

## Adding a root

[The proof of `check_add_root`](../examples/checker/root-add/LAWS.bend)
composes the head lookup, the search of the key's list, the append to
`roots` and this writer. [RootStore](../src/RootStore.bend) states the
result. A root and kind that the list already holds leave all three tables
unchanged. Otherwise `roots` gains one row with the key, the root, the
kind and the old head (or -1) as its link, and that row becomes the head
of the key's list. Every older row keeps its cells.

The [entry condition](../examples/checker/root-add/conditions.json)
requires a value, root and kind that fit i32, links that go to earlier
rows, and a head that is negative or names a row. The number of roots must
fit i32. The selected head table needs the same bounds as in the writer's
condition. [CALLS](../examples/checker/root-add/CALLS.bend) proves that the
conditions of `check_root_head` and `check_root_index` hold at both calls.
The tables that `check_add_root` returns are not yet shown to
satisfy the condition again, which the callers with loops need. Verify
the member and its rejection paths with

```sh
./gooxedo verify "$GOOSE/selfhost/main.goose" check_add_root examples/checker/root-add \
  --contracts examples/checker/root-add/conditions.json \
  --module "$GOOSE/selfhost/checker.goose" --wasm -O2
PYTHONPATH=.:tests python3 tests/root_append.py "$PROOF"
```
