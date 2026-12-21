# Counted returning guard in life_watch_decode_lsym

The focused proof for [#212](https://github.com/mewhhaha/goose-formal/issues/212)
starts from the reviewed [threshold operations](formal-symbol.md). It checks the
actual source, checked root 380533 and optimized Wasm function 1558. It leaves
the plan, interpreter, reference profiles and contract language unchanged.

## Checked obligations

* The Goose extractor and independent Python capture each require a fixed
  signed count, one mutable i64 cursor, one discarded range index and one
  plain assignment. The same immutable table supplies the initial value,
  each link and the result. The extractor emits a separate first guard and
  passes the actual literal groups into the remaining arm. Capture builds a
  private pair and an existing `G.Walk` directly from the checked nodes.
* `FormalSource.translation` relates the extracted `Model.run` to
  `G.eval(C.tree(), C.inputs(...), S.Exact{})` for every input.
* `FormalCount.simulate` relates the optimized loop to a trace by induction
  on remaining visits. `FormalAgreement.linked` relates source execution
  under modular arithmetic to the same trace. Both preserve faults.
* [FormalAgreement.bend](../tests/FormalAgreement.bend) discharges the
  generated `Target.execution` for every input. The regression uses the
  CLI's translation and preservation laws to check `Target.compiled`
  conditional on a successful model result.
* [FormalEntry.bend](../tests/FormalEntry.bend) now supplies that result
  under a private Bend premise. `exact`, `source` and the regression's
  `machine` theorem prove the same word for the emitted model, the
  independent source evaluator and the full optimized reference execution.
  No part of the premise mentions the model, its result or the symbol value.

The JSON contract interface still needs to express this premise for
`Safety.total`. The decoder has no whole-function receipt.

## Entry condition and loop invariant

Take signed i64 inputs and let `N = len(p.nodes)`. A nonnegative identifier
returns itself. For `-1000000 < e < 0` the offset `-1 - e` lies in
`[0, 999998]` and only its addition to `sbase` needs a safety condition.
Neither branch reads any row.

For `e <= -1000000`, the mathematical count `n = -1000000 - e` is in
`[0, 2^63 - 1000000]`, including at signed minimum. The following facts
must hold for a successful traversal.

1. Require `n <= N` and the full-width `fn_node` in `[0, N)`.
   Start at `c_0 = sext32(nodes[fn_node].first)`.
2. At test `i`, source slot 4 and Wasm local 5 both contain `n`. Source
   slot 7 holds the pair `(i, c_i)`. Wasm local 7 holds `i` and local 6
   holds `c_i`. The table is unchanged and `0 <= i <= n`.
3. Require `0 <= c_i < N`. Only when `i < n`, set
   `c_(i+1) = sext32(nodes[c_i].next)`. The increment is signed-safe,
   `n - i` decreases and the unchanged budget leaves `N + 1 - i`
   visits, including the final exit test. A repeated cursor is permitted.
4. At `i = n` read only `sext32(nodes[c_n].symbol)`. Local 5 can now hold
   the table. Local 4 receives the result, the branch skips the arithmetic
   fallback and local 9 restores the saved stack pointer.

The record's field 4 is at byte 16. The 64-byte rows use columns 4, 6 and
11 at byte offsets 24, 32 and 52. The actual signed comparison and subtraction
are at instruction offsets 30 and 39. Local 5 is first set at 40. The signed
loop exit is at 163, the next load at 274, the increment at 285, the reuse
of local 5 at 345, the symbol load at 395 and the final branch at 401.

## Why totality is separate

For one row, take `fn_node = first = 0` and `symbol = 7`.

| next | n | Ordinary Wasm | Reference traversal |
| ---: | ---: | --- | --- |
| 1 | 0 | 7 | 7 |
| -1 | 1 | bounds abort | invalid reached cursor |
| 0 | 1 | 7 | 7 |
| 0 | 2 | 7 | visits exhausted |

[FormalPath.bend](../tests/FormalPath.bend) defines `prefix` by recursion
on the number of remaining links. At zero it requires only the current
index. The induction in `walk` maintains `i + d = n` with `d` links left
and at least `d + 1` visits. It checks each signed increment and proves the
exact symbol on exit. [FormalCases.bend](../tests/FormalCases.bend) checks
the one-row boundary, an out-of-order two-hop path and rejection of an
invalid function, first or next index and excess count.

[FormalLimit.bend](../tests/FormalLimit.bend) checks the sign and width of
the actual threshold. [FormalSubtract.bend](../tests/FormalSubtract.bend)
proves that subtracting two negative signed words is safe. With ordered
operands the difference has no borrow and is below the sign weight. This
suffices for the count and the signed loop tests. The tighter numerical
maxima above describe the branches mathematically. The local branch
requires the existing checked addition predicate.

The proof includes empty-table witnesses at zero and
[−1](../tests/FormalLocal.bend), and exact witnesses at
[−1,000,000 and −1,000,001](../tests/FormalRepeat.bend) for the first
and third rows of the table above. The explicit word equalities keep
the large signed bit patterns symbolic during elaboration.

## Remaining contract dependency

The [contract parser](../trusted/contracts.py) accepts branch-local
`if`, `add-safe` and the count `["i64.sub", ["i64.sub", 0, 1000000], "e"]`.
Its path queries stop on a sentinel or a row test. Neither `follow` nor
`acyclic` takes a hop count. For three rows, start at zero and take two
hops. Successors `[1, -1, -1]` and `[1, 2, -1]` both form acyclic chains
ending at −1. Only the second has a valid cursor after two hops.
Requiring acyclicity would also exclude the one-hop self-link above.
Nesting a fixed number of `cell` reads would impose a new cutoff.

A receipt needs a typed, independently audited condition for exactly
the counted prefix, a proof connecting it to `FormalPath.valid`, and
the ordinary satisfiability, totality and certification checks. The
private Bend theorem does not change contract parsing or issue any
receipt. No visits, interpreter rules or planned roots were added.

## Reproduce the focused check

Use the [pinned environment](../CONTINUE.MD). The first command generates
unchecked goals. Pass the printed goal directory to the second command.

```sh
set -eu
goals=$(./gooxedo goals "$SELFHOST/main.goose" life_watch_decode_lsym \
  --module "$SELFHOST/checker_lifetimes.goose" --wasm -O2 | tail -n 1)
python3 tests/formal_symbol.py "$goals/Module.wasm" "$goals"
```

The `check_root_head` runtime regression runs the same check against the
batch module and requires a byte match with the freshly compiled decoder
module. The runner replays the saved rows and checks the source syntax.
It audits the BendTT tree and both input mappings against the independent
capture, checks the original bytes and callee bindings, and re-encodes
changed bodies for rejection. Node executes
the actual Wasm over empty, noncontiguous and repeated paths and compares
the complete memory and stack after each call.
