# Moving the compiler proofs to a newer release

The proposed target for [#411](https://github.com/mewhhaha/goose-formal/issues/411)
is [v2026.6-25](https://github.com/mewhhaha/goose-to-wasm/releases/tag/v2026.6-25).
It includes the fixes for stale lengths ([#58](https://github.com/mewhhaha/goose-to-wasm/pull/58)),
loops inside `defer` ([#64](https://github.com/mewhhaha/goose-to-wasm/pull/64))
and bounds checks across replacement ([#76](https://github.com/mewhhaha/goose-to-wasm/pull/76)
and [#84](https://github.com/mewhhaha/goose-to-wasm/pull/84)).
The later release `v2026.6-31` includes the same fixes, changes nine more
uniquely matched declarations and removes `opt_watch_dependency` from its
original module. The proofs still use `2ac9298`.

## What needs work

The [per-function comparison](compiler-migration.csv) covers the plans at
[`820b329`](https://github.com/mewhhaha/goose-formal/tree/820b3291810989b8d6c69afc7c26b670ae00669a/examples).
They contain 693 full proofs, 45 partial proofs and 3 proofs up to an
error report. Each row has one outcome in the following table.

| Outcome | v2026.6-25 | v2026.6-31 |
| --- | ---: | ---: |
| Same declaration and Wasm signature, changed body | 347 | 338 |
| Changed declaration and body, same signature | 67 | 75 |
| Changed declaration, signature and body | 2 | 2 |
| Declaration found, body absent | 272 | 271 |
| Declaration found, body identity ambiguous | 12 | 13 |
| Multiple declarations in the same module | 19 | 19 |
| Missing from the original module | 22 | 23 |
| **Total** | **741** | **741** |

Every body that could be identified changed. For example, the body of
`check_align` in the optimized library shrank from 104 to 86 bytes in
`v2026.6-25`, including local declarations. Its source stayed the same.
Both releases changed the signatures of `check_nonnegative_get` and
`parse_trusted`. Changes to call indices, global addresses or the way the
compiler sets up a frame can change the bytes without changing an answer.

* Recheck every identifiable body. Review calling conventions first for
  the two signature changes.
* For a body the optimizer dropped, find a surviving caller or prove the
  operation at the inlined site. A name in the checked IR alone cannot
  identify a compiled function.
* Resolve overloads by type and declaration site. Trace the missing
  functions to their replacements before changing the plans.
* Update the trusted binding rules for the new compiler and review the
  runtime helpers before changing their digests. Update the hoist tests
  and run the complete proof gate without saved verdicts.

## Reproduce the comparison

Use the [comparison command](../GUIDE.md#compare-compiler-releases)
with the following revisions of `mewhhaha/goose-to-wasm`. The two
candidate compilers were the Linux x64 release binaries. Their build
records match the respective bootstrap seeds and source trees.

| Build | Revision |
| --- | --- |
| Baseline | `2ac92981326333b71a1e6b3c911c69171c149cca` |
| v2026.6-25 | `f9a707495fb7ff67095bffdf5a814fc79d37d5b0` |
| v2026.6-31 | `bedb63bd205896f4de53d60662c947cec6bdc4ee` |

To reproduce the historical CSV, use the three plans at the revision
above. From the proof repository, with the baseline and candidate
checked out and built alongside it, run

```sh
mkdir -p build/plans-411
for plan in compiler agreed reported
do
  git show "820b3291810989b8d6c69afc7c26b670ae00669a:examples/$plan.json" > "build/plans-411/$plan.json"
done
python3 tools/compare_compilers.py ../goose-to-wasm ../candidate --plans build/plans-411 > build/release.csv
diff -u docs/compiler-migration.csv build/release.csv
```

Omit `--plans` to include functions added since the comparison.
The report grants no proof credit.
