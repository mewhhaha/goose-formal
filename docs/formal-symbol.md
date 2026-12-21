# Signed threshold in life_watch_decode_lsym

[Issue #212](https://github.com/mewhhaha/goose-formal/issues/212) needs a
counted node walk inside a returning guard. The optimized Wasm for checked
root 380533 has type `(i32, i64, i64, i64) -> i64`. The identifier in local
3 and both copies of the threshold are **i64**. The signed i32 fields
`first`, `next` and `symbol` are widened after loading.

At instruction offset 24 within function 1558, the compiled sequence is

```text
20 03 42 c0 fb 42 55 0d 00    local.get 3, i64.const -1000000, i64.gt_s, br_if 0
42 c0 fb 42 20 03 7d          i64.const -1000000, local.get 3, i64.sub
```

The existing decoder represents this literal as a bit pattern. On
`4c1768b6`, both arithmetic steps trapped in the reference interpreter.
Even the local case `e = -1, sbase = 0` reached that unsupported comparison.
The new steps require exactly 64 bits, preserve operand order and delegate
to the same signed comparison and modular subtraction as two ordinary i64
words. All other widths trap. The Wasm and store reference closures include
the width check. Prior fingerprints remain available for replay.

## Reproduce

With the [pinned compiler environment](../CONTINUE.MD), run

```sh
set -eu
receipt=$(./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
    --only check_root_head --only life_slice_slot_params --only opt_mul_safe \
    --wasm -O2 --check-group --coverage "$SELFHOST" | tail -n 1)
./gooxedo replay "$receipt" --require-current --check-group
python3 tests/formal_symbol.py "$(dirname "$receipt")/Module.wasm"
```

The batch replays three existing proofs. Its compiler module also contains
the decoder. The [regression](../tests/formal_symbol.py) checks all 424
instruction bytes and 21 links to resolver 3069. The three segmented
lookups remain trapping instructions. The test uses the ordinary contiguous
table with no aliases. BendTT checks the [literal](../tests/SymbolThreshold.bend)
against exact source negation, [both three-instruction slices](../tests/FormalSymbol.bend)
for arbitrary identifier words, and one direct return through the whole body.
The two modified literals and two modified opcodes must fail both the saved
encoding check and the corresponding instruction-shape lemma after re-encoding.
The Node comparison runs the full compiler body, including zero through
three links, signed boundary values and invalid indices.

## Remaining proof

`gooxedo goals` still stops at the cursor declaration on line 18384.
Independent IR capture reports `loop in returning guard`. The decoder has
no whole-function receipt. The next rule must bind the signed comparison,
branch and count stored in local 5 to the source walk. For the formal arm,
`-1000000 - e` is in `[0, 2^63 - 1000000]` even at the signed minimum.
Prove this bound, provide sufficient loop fuel and check the function row,
its first cursor, every reached next cursor and the final symbol. The last
row's own next field need not be valid. For local identifiers the offset is
in `[0, 999998]`, with an addition-safety condition on the base. Neither
arithmetic return requires a valid function index.
