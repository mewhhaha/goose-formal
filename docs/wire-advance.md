# Four calls on one code buffer

The opt-in [wire advance test](../tests/wire_advance.py) checks four concrete runs of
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

## The complete proof

[The proof](../examples/events/advance) now covers every input that meets
the [entry conditions](../examples/events/advance/conditions.json): fewer
than 2^31 - 23 bytes of code and a cursor in signed i32 range. It states
the final code, events, flags and parameter count at both address widths,
with recording on or off, and it has a compiler receipt. See
[consecutive instructions](trust.md#writing-consecutive-instructions) for
the model and its assumptions. This test stays opt-in, as an independent
check of the linked caller in both profiles.
