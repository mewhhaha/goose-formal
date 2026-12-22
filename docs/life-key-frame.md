# Fixed holder words and the borrowed key flag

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
| 2543 | 6212–6317 | Clear bit zero in the existing holder data word |
| 2544 | 6319–6408 | Reload that word, compare with zero and branch |
| 2544 | 6317–6519 | Execute the enclosing block when another bit survives |
| 2544 | 6408–6518 | Clear that bit on the path where the data word became zero |

## Standalone summary writes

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

## Clear one data bit and test the updated word

The second fixture uses the same key layout. Here the writable payload is
`live_holder_bits` at [88,96) and the read-only `live_holder_words` payload
at [96,104) holds 1. Locals 12 and 13 supply word 0 and mask 1 after the
gap from the borrow to line 2543. The harness checks assignment 243818,
the following condition 243824 and its link to the summary assignment.
It assembles the scalar expressions for these fragments, as above.

The store lemmas check the complete resulting Wasm state, including
shadowed locals and the old inline descriptor. The guard must use the
current writable rows. Both executions use the ordinary `W.exec` limits.

* With data 3, the store leaves 2. The full block skips the summary
  write. Local 4 still points at the key row and the reload returns its
  flag. The projected receiver agrees with the source update. The scan
  predicate holds before and after, and fails for a prematurely cleared
  summary. The flat-memory equality `bothwords` shows the exact eight-byte
  replacement preserves the flag, summary and arbitrary following bytes.
  The `framed` lemma relates that post-store image to the flag and receiver
  observed from Wasm. It reads only the low byte of each word because
  `bothwords` establishes seven high zero bytes in each.
* With data 1, the store leaves 0. The guard falls through at byte 6408.
  A stale read of 1 gives the opposite decision. This path stops before
  the summary store. Its standalone check above uses a different writable
  table.

The nine byte spans overlap. Eight controls compare changed instructions
against the original encoding theorems. Six change local operands,
including the data mask and the index used by the reread. Two redirect
the data access to the summary field or change the tested zero to one.
These are encoding checks. The stale-read and early-clear controls above
are separate BendTT propositions.

## Last-bit path up to the second store

Append `--store-operands` to the command above for the additional
[operand checks](../tests/LifeStore.bend). The original command keeps
its own proof book. Both use the same body and ordinary `W.exec` limits.

For cell zero and initial data and summary words both equal to 1, the
new check executes the borrow and derives locals 12, 13 and 14 from
bytes [1417,1424) and [2888,2911). It retains the shifted-word values
produced by the Wasm instructions. The gaps receive only a syntactic
check for assignments to those locals. The intervening allocation and
control flow remain outside the proof.

The same machine state flows through the data clear at [6212,6317).
Inside the empty-stack block at 6317 the proof splits the guard at 6366
and the summary calculation at 6455. It checks the entire state at each
split. The zero data row falls through at 6408. Immediately before the
`i64.store` at 6515, the stack contains zero above the address of the
summary row at 96. The data row is still zero and local 4 retains the
borrowed key. Two additional encoding checks change the word shift
count and the group mask.

The separate `physical` and `agrees` lemmas use those pending operands
in a flat-memory calculation. The replacements at [88,96) and [96,104)
preserve the key byte and any following bytes. The resulting flag and
projected record agree with the two selected source updates. This
calculation gives no Wasm execution credit for the second store.

## Test-only model of the paired clear

Append `--paired-model` to the original command with Node on PATH.
This includes `--store-operands` in the same book. The last production
judgment is still `LifeStore.pending`, immediately before byte 6515.
The [model](../tests/Paired.bend) takes that state and **supplies write
authority for field 89 explicitly** via `group()`. Its `apply_store`
returns a test `View`. There is no production `W.Flow` result for this
paired store.

For this fixed layout, `paired` checks the pending address, saved locals,
inline headers and current words. The data row comes from the revised
state. The summary starts at 1 because this is its first write. Both
become zero. A second read through the saved address observes zero
even though local 3 still holds the old row. The proof retains the
field-60 borrow in local 4 for both flags. It compares the projected
bytes with `LifeStore.flat` for every suffix after byte 103 and checks
agreement with the selected source expressions. The word projection
only uses 0 and 1.

Data row 1 would also start at 96. The model rejects it because field 88
has just one row. Other controls reject stale writes, mismatched handles,
overlaps with the key, receiver or other word, and a changed store.
The [Node check](../tests/life_key_pair.mjs) runs the actual three-byte
load and store in small Wasm functions for each profile. JavaScript
supplies the addresses and masks, checks the complete memory after
each write and tests the store width separately. This adds no receipt.

## Remaining dependency

The void update prefix rejects the row reference at node 243459. The
existing `bind_row` also requires a declared result type. `Revising` has
one writable row set. A paired clear would need two distinct writable
inline tables in the same state. The keyed mutable-slice representation
addresses packed record slices. Both holder arrays have inline dynamic
headers and scalar elements. Function capture, table growth, general
alias preservation and the paired update remain open. The three scan
receipts are unchanged.

More precisely, the summary address at 6515 is a read-only `Record`.
The selected `Store64` rule for a revision needs an `Existing` address.
The `unkeyed` lemma checks that making both scalar descriptors writable
would give them identical row-zero handles even at distinct bases.
What is missing is a checked transition that updates field 89 at row
zero while retaining the already revised field 88 and the key from
field 60. Replacing the single current row set at 6408 would discard
the data update.

A compiler-side option for review is to bind
`let is_glob = l.cell_keys[cell].global;` at the current line 2502 after
the early return and guarded counter, then use that Boolean at the three
tests. Line 6749 already uses this pattern. Equivalence still requires
that all intervening stores and growth preserve the key byte and its
lifetime. Until that is established, the current borrow stays live.
