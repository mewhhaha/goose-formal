# The incoming nonnegative-symbol table

This opt-in checkpoint for [#227](https://github.com/mewhhaha/goose-formal/issues/227)
covers one caller at Goosew `2ac92981326333b71a1e6b3c911c69171c149cca`.
Only the search has a proof receipt. The caller remains outside the compiler plan.

## What the guard reads

At `selfhost/optimizer.goose:1860–1862`, `opt_add_nonneg` (root 441001,
Wasm 1774) returns immediately on a negative symbol or an active count of
at least 32. Otherwise it asks `opt_has_nonneg` (440933, 1773) to search
the active prefix. The guard and both arguments to the inlined
`opt_vec_put<i64>` (specialization 822738) use the same incoming receiver.
The count is field 14 at byte 60. The array reference is field 1 at byte 4.

The test checks the IR bindings and the first 104 instruction bytes against
the optimized search and the expected control flow. On a miss, the original
caller reuses slot `nlen` if it exists, or appends a row and advances the
arena cursor. Both paths increment `nlen` once. Node compares the entire
fixture page, including the inactive suffix and a second disjoint table.
Fixtures use flat arrays, an empty forwarding chain, spare arena space and
`0 <= nlen <= min(32, nonneg.len)`. Three incorrect observations use another
table, reuse a stale miss after a successful insertion, or write a slot before
a duplicate return. These comparisons check the runtime oracle. They do not
establish rejection of those cases by a caller proof.

## Where verification stops

* `./gooxedo goals` reaches the call at line 1862 and reports
  `expected a record update call`. The guard fits `computed_edits` in
  `src/lower.goose`, but `edit_slot` requires a record receiver. Here the
  helper takes an array reference and a separate reference to the count.
* Independent `trusted.capture.capture_root` reports
  `expected a direct emission call`. `is_record_writer` classifies the
  guard and call as emission. After parsing the guard, `record_writer`
  expects the bare return to be an event call.

The next proof step is a scoped read-only reborrow for the guard. Bind the
search to the caller's incoming receiver, active count and table version,
and invalidate the read on a preceding mutation. A separate paired update
must establish disjoint borrows, the reuse or append effect, the unchanged
prefix and the single count increment. Simply changing the emission
classification would leave that effect unverified.

## Reproduce

Use the pinned setup in [CONTINUE.MD](../CONTINUE.MD) from the repository root.
Use a fresh ordinary coverage archive containing the search and supply its
recorded manifest digest when rerunning the check.

```sh
set -eu
mkdir -p build
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only opt_has_nonneg --wasm -O2 --coverage "$SELFHOST" > build/nonneg.log
module=$(tail -n 1 build/nonneg.log)
digest=$(sha256sum "$module" | cut -d ' ' -f1)
./gooxedo replay "$module" --require-current
python3 tests/nonneg_guard.py "$module" --checkout "$SELFHOST/.." --expect-manifest "$digest"
```

To reproduce the outstanding caller rejection, run the following separately.

```sh
./gooxedo goals "$SELFHOST/main.goose" opt_add_nonneg --module "$SELFHOST/optimizer.goose" --wasm -O2
```
