# One live holder summary write and the key flag

This opt-in #308 check uses the pinned compiler at
`2ac92981326333b71a1e6b3c911c69171c149cca`. It needs an existing ordinary
`--library -O2` coverage archive with its members and an independently
retained 32768-page region-profile directory containing `Checked.json`,
`Stats.json` and `Module.wasm`. Both builds must have identical checked IR,
including path labels. Supply the ordinary manifest digest independently.
Use the repository's pinned Bend and BendTT on PATH.

```sh
python3 -B tests/life_key_frame.py "$ordinary/module.json" \
  --expect-manifest "$manifest_sha256" --checkout ../goose-to-wasm --hosted "$hosted"
```

For the reviewed pair the ordinary manifest digest is
`70ab9835fa7066de45a514148484a67ccbb982853b5b7bb971d9ec56f3d4ee0c`.
The test checks all source digests, the checked function index in each
profile, both module digests and the common 6,860 instruction bytes of
`life_set_live` (root 243422, function 1161). One BendTT book checks the
identical spans against each module, with the resolver at 3069 linked.
Byte offsets below are half-open and relative to the first instruction.

| Source line in checker_lifetimes.goose | Bytes | Selected operation |
|---|---|---|
| 2502 | 297–374 | Read the inline key header, check the index and bind the 21-byte row address to local 4 |
| 2503, 2528, 2545 | 376–399, 3499–3522, 6521–6544 | Resolve local 4 again and read column 5 at byte 20 |
| 2527 | 3390–3497 | Set bit zero in the existing holder summary word |
| 2544 | 6408–6518 | Clear that bit on the path where the data word became zero |

The [proof](../tests/LifeKeyFrame.bend) uses the [two table roles](trust.md)
from `VisitMachine`. It supplies one inline key and one writable summary
word, an empty forwarding chain, cell zero, and stable live allocations.
The record starts at 128. The key occupies [64,85), the flag is at 84,
and the summary occupies [88,96). These are relative fixture addresses.
The flat-memory lemma covers equal-width replacements strictly after a
live byte with an arbitrary gap. An overlapping write at 80 in a separate
flat-memory control invalidates a cached true flag.

The [harness](../tests/life_key_frame.py) checks the actual borrow and all
three symbol links, extracts scalar operands, and assembles only the
selected column and arithmetic expressions for `G.execute`. The clear
uses the existing `AndNot64` interpretation of a complemented mask
([equivalence](../src/MemoField.bend), `clear`). The test uses `S.set_word`
and `S.update` on the selected table and rereads the current key field.
It compares the resulting flag and receiver to the selected Wasm results.
The supplied word index and group mask are 0 and 1. No intervening
instructions between the borrow and either summary assignment receive
execution credit. A separate syntactic check finds no local 4 reassignment.
The bounds, changed-local, stale-flag and stale-summary controls exercise
different checks. The two stale summaries are one-word predicate cases.

## Remaining dependency

The void update prefix rejects the row reference at node 243459. The
existing `bind_row` also requires a declared result type. These fragments
give no accepted function capture, proof of table growth, proof of all
intervening aliases or proof of paired bitmap updates. The three scan
receipts are unchanged.

A compiler-side option for review is to bind
`let is_glob = l.cell_keys[cell].global;` at the current line 2502 after
the early return and guarded counter, then use that Boolean at the three
tests. Line 6749 already uses this pattern. Equivalence still requires
that all intervening stores and growth preserve the key byte and its
lifetime. Until that is established, the current borrow stays live.
