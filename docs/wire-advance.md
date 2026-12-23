# Four calls on one code buffer

The opt-in [wire advance test](../tests/wire_advance.py) checks part of
[#104](https://github.com/mewhhaha/goose-formal/issues/104) on Goosew
`2ac9298`. Use the normal pinned tools and `make extractor`, a default
`-O2` coverage archive, its independently recorded manifest hash and
the compiler-profile module (32,768 maximum pages).

```sh
python3 tests/wire_advance.py "$dir/module.json" --checkout "$SELFHOST/.." \
  --expect-manifest "$manifest_sha" --page-wasm "$page_wasm"
```

At `codegen.goose:5722`, `cg_wire_advance` is root 523667, Wasm 2159.
Both optimized modules have the same 78-byte body including the locals
declaration. The four calls are in the compiler plan separately.

| Callee | Root | Wasm | Actual arguments |
| --- | ---: | ---: | --- |
| cg_get | 466549 | 1893 | f, cursor |
| wa_const | 466658 | 1898 | f.code, amount |
| wa_op | 466679 | 1899 | f.code, 106 |
| cg_set | 466574 | 1894 | f, cursor |

## Checked scope

The driver checks the source file hash and the checked argument symbols,
projects the callees independently, and compares the linked bodies across
profiles. [BendTT](../tests/WireAdvance.bend) checks the caller and resolver
encodings and the four ordered call sites with the writer bodies left as
parameters. At separate supplied entry states, the first and last argument
sequences push the same record and cursor. The middle sequences resolve
the code field at byte 5 and push the amount or add opcode. These cuts
use an empty alias chain and an output view of the supplied record.

A separate test composes the four extracted source models, carrying the
event list around the two byte writes and materializing each appended
suffix before the next call. It starts with one event and two bytes of
code, five parameters, cursor 7 and amount 64. When recording is enabled,
get records offset 2 and set records offset 8. With recording disabled
only the original event remains. Both widths emit ten bytes including
the prefix. These are four concrete cases.

The [runtime check](../tests/wire_advance.mjs) compares both the actual
caller and four direct calls against independently encoded events and
instructions. It checks memory outside 56 bytes of dead scratch, both
pool cursors, stack restoration and aliases. Each profile covers 64
cases across both widths and recording flags, including parameter slots.
The arrays are disjoint and pre-reserved. Twelve controls per profile
redirect a write to another byte array or reorder the operations. Five
separate re-encoded edits must fail the argument or call-order proofs.

## First missing correspondence

The Python projection reaches `cg_record` (466439) under `cg_get` and
rejects table access in the enclosing update. The Goose extractor reports
`expected a record update call` on line 5723. The first buffer call is
`wa_const` at node 523684. A byte writer has no projected record output
slot for `edit_slot` in [lower.goose](../src/lower.goose).

A caller rule would need to retain the revised events and enclosing
receiver while reborrowing only its code buffer. Both projections must
check that the same field is returned with the new length and capacity,
then use that length for the set event and its signed offset precondition.
The existing Wasm `emit_inputs` expects a record and one scalar. Neither
the argument cuts nor the model witness proves that the first call
establishes the next supplied machine state. General growth, aliasing,
full caller execution and the wider caller resurvey remain open. This
test adds no receipt and makes no change to the compiler plan.
