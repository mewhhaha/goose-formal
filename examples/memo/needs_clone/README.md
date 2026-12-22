# Recursive clone query

The [laws](LAWS.bend) compare the result **and the returned program**
of `cc_needs_clone(p, type_id, depth)` with [the rule](../../../src/CloneRule.bend).
The source input is a projected program with immutable nodes and a mutable
type table. The Wasm entry takes the program pointer and two signed i64s.

| Path | Return | Receiver at return |
| --- | --- | --- |
| Negative or out-of-range key | false | original |
| Matching tag and nonzero two-bit code at shift 18 | true only for code 2 | original |
| Miss, image true | true | image result, plus clone publication if depth is zero |
| Miss, image false, signed depth above 64 | true | image result |
| Remaining cases | array or aggregate decision, false otherwise | last receiver, plus clone publication if depth is zero |

An owning array returns true immediately. Other arrays query the element
at the next depth. Structs and enums follow the declaration's first link,
while tuples begin at the type's own first link. Only structs skip padding.
A true child breaks immediately. A false child passes its receiver to the
next sibling without increasing the sibling's depth. At depth 64 an
eligible child is still called at 65. A hit there can still return false.
A call at signed depth −1 can have a child at zero.

A zero-depth miss calls the ordinary two-bit setter with 1 for false or
2 for true. Tag preparation can clear stale entries on that row.
The proof makes no freshness assumption and proves no freshness property
for arbitrary incoming caches.

## Scope

The [entry condition](conditions.json) checks a structural traversal
independently of cached answers. It uses the existing layout and image
requirements, including their own link and type budgets. The outer
query has 66 visits along a recursive path plus the type count for
negative starting depths. Each query has a new field budget of one
plus the node count. The condition checks all candidate siblings even
when a particular cache hit or successful child will skip them. It
excludes unranked paths. The theorem for exact source termination and
successful compiled execution is conditional on this entry predicate.
The translation and optimized execution equalities also include failures.

The input layout and the original table lengths stay fixed while
the currently revised type rows flow through all calls. The proof
binds one direct recursive array site and one site in each of three
Wasm loops. The embedded image and size searches retain their original
two-argument recursion and independent budgets. The closure of this
query is distinct from the recursive frame-size callers in #22.

## Reproduce

Use the pinned tools from the repository README and set `SELFHOST`
to the absolute selfhost directory. From the repository root run

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_needs_clone --only cc_owner --only cc_kind \
  --only cc_memo_get2 --only cc_memo_prepare --only cc_memo_set2 \
  --only root_struct_type --only cc_size_class --only cc_image_fields \
  --only cc_image_type --only cc_variable_enum_image \
  --wasm -O2 --coverage "$SELFHOST" --check-group --checkpoint
```

Assign the printed module.json path to `receipt` and run

```sh
./gooxedo replay "$receipt" --require-current --check-group
python3 tests/clone_capture.py "$receipt"
python3 tests/clone_links.py "$receipt"
python3 tests/clone_conditions.py "$receipt"
python3 tests/clone_layout.py "$receipt"
python3 tests/clone_writes.py "$receipt"
```

The [BendTT fixtures](../../../tests/clone_cases.bend) check the returned
tables at depths 0, 64 and 65, a valid array, a field cycle hidden by an
early break and an invalid image path at depth 65. The diagnostic evaluator
also exercises the archived entry condition with the all-ones i32 terminator.

The runtime harness compares the full memory, alias and stack state
of the original optimized module after repeated calls. It includes an
untouched sibling with a live memo entry and checks that codes 1 and 3
both override a positive image answer. The mutation tests change one
depth guard at a time in local copies, validate the resulting Wasm and
recheck the execution lemma with the changed body and encoding. In the
array case the parent at depth 64 would cache its child's depth-limited
answer. The next lookup at depth zero should instead recompute false.
