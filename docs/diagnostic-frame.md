# Checked frame allocation in diag_edit_distance

[Issue #213](https://github.com/mewhhaha/goose-formal/issues/213) needs
three 520-byte rows and three equally sized initialization temporaries.
At Gooxedo `d3e942a` the compiler emitted valid optimized Wasm, but the
interpreter reserved only 48 bytes for the isolated prefix. Its ordinary
`Add32` trapped on a `Large` operand and a frame address for every budget.
The [original witness](https://github.com/mewhhaha/goose-formal/blob/e182e2e6ff76b7d3e12f39fa62e526b39230969d/docs/diagnostic-frame.md)
records the reduction.

The first eight bytes are `23 00 22 15 41 b0 18 6a`. They read global
zero, save it in local 21, push 3,120 and add. The frame view groups the
last two instructions at function entry and re-encodes both. Its second
signed LEB128 byte is between 2 and 63. The first byte contributes seven
payload bits, with the low three zero for eight-byte alignment. Here
`48 + 24 * 128 = 3120`. The interpreter requires an empty stack below
the fresh relative frame base, saved in a one-byte local. It checks the
offset against the supplied budget. The existing scratch assumptions
still require the whole disjoint region to fit in current memory and
below the applicable limit.

The peak is the largest local frame plus the largest callee peak, with
a 48-byte floor for functions using frame storage. Large receipt totals
must themselves fit the aligned two-byte positive range. The theorem
binds both digits. Existing byte-sized statements, byte and index checks,
and the first-frame execution allowance for wrappers are unchanged.

## Reproduce with the pinned tools

Run at the repository root with the compiler environment from
[CONTINUE.MD](../CONTINUE.MD) and goose-to-wasm
`2ac92981326333b71a1e6b3c911c69171c149cca`. This checks the mapping
from the checked declaration to the actual optimized body.

```sh
set -eu
mkdir -p build
d=$(mktemp -d build/frame-213-XXXXXXXX)
"$GOOSEW" --library -O2 "$SELFHOST/main.goose" --wasm-stats "$d/Stats.json" -o "$d/Module.wasm"
"$GOOSEW" --library -O2 --check --dump-ir "$SELFHOST/main.goose" > "$d/Checked.json"
node -e 'new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))' "$d/Module.wasm"
python3 - "$d" <<'PY'
import json, sys
from pathlib import Path
from trusted.layout import checked_indices, layout

d = Path(sys.argv[1])
module = layout((d / "Module.wasm").read_bytes())
stats = json.loads((d / "Stats.json").read_bytes())
ir = json.loads((d / "Checked.json").read_bytes())
root, = [f["id"] for f in stats["function_names"] if f["name"] == "diag_edit_distance"]
assert root == 89472 and checked_indices(ir, module, stats)[root] == 595
PY
python3 tests/frame_allocation.py "$d/Module.wasm"
python3 tests/wasm_immediates.py
python3 tests/wasm_control.py
```

The [frame test](../tests/frame_allocation.py) uses the compiler module
already built by the normal suite. BendTT checks the entire 1,979-byte
encoding, 45 links to the 87-byte resolver, the exact scratch peak and
global 10 limit flag. A structural equality joins the first 77 bytes to
the remaining code. The [execution proof](../tests/frame_allocation.bend)
covers that prefix through the write to global zero, including the wrap,
limit and page guards. It proves the resulting state for an arbitrary
incoming local environment and rejects a 3,119-byte budget. Separate
controls exercise 56, 256, 3,120 and 8,184 bytes in Bend and Node.

## First row displacement at instruction byte 90

The [opt-in check](../tests/diagnostic_offset.py) reuses the pinned default
`-O2` selfhost coverage archive. Set `ARCHIVE` to its directory and
`GOOSE` to the pinned goose-to-wasm checkout. Supply the independently
recorded digest of `module.json`. The archive needs the original inventory
and member files, checked IR, statistics and Wasm. It need not contain a
proof receipt for either diagnostic function.

```sh
python3 tests/diagnostic_offset.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256"
```

The [BendTT proof](../tests/DiagnosticOffset.bend) splits the checked
quote at the first row address addition. Starting from the allocation
theorem, bytes 77 through 89 leave `Large(520)` above `Frame(0)`.
Local 21 still holds the incoming frame base. The signed LEB bytes
`88 04` encode the positive displacement 8 + 4 × 128.

The proposed `Frame(520)` passes the existing relative alignment and
extent check for a row of 65 eight-byte cells. The row would occupy
`[520, 1040)` within the live `[0, 3120)` scratch region. Absolute alignment
also requires an aligned incoming base. Under the existing reservation
condition `base + 3120 < 2^32`, ordinary unsigned i32 addition gives
`base + 520` without wrap and preserves the locals and scratch state.
The [Node control](../tests/diagnostic_offset.mjs) executes just bytes
85 through 90 with a supplied base. It performs no memory access.

The controls distinguish offset 512 (aligned but in the preceding row),
a row crossing the frame end, an unaligned offset, the wrong local or
operand origin and an unsigned carry. The encoding audit also rejects
substituting local 22 or displacement 512 in a copy of the module.

## Remaining work

The correspondence is a proof about a candidate address and separate
numeric operands. The interpreter still traps on the actual
`Large(520)` and `Frame(0)` operands at byte 90. A typed rule would need
to preserve the saved origin, check the positive static displacement
against the live frame and leave its size and contents unchanged.
The existing allocation rule applies only to a fresh frame.

General large frame offsets, row initialization and copying, the
recurrence, rotation and cutoff are outside the allocation proof.
The source projections still stop on the repeat expression at
`checker.goose:3508` and the typed byte addition at line 3500. The
independent IR checks reject nodes 89545 and 89466. Neither
`diag_edit_distance` nor `diag_lower_byte` has a whole-function receipt.

```sh
./gooxedo verify "$SELFHOST/main.goose" diag_edit_distance --module "$SELFHOST/checker.goose" --auto --wasm -O2
./gooxedo verify "$SELFHOST/main.goose" diag_lower_byte --module "$SELFHOST/checker.goose" --auto --wasm -O2
```
