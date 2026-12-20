# First frame operation in diag_edit_distance

Diagnostic for [#213](https://github.com/mewhhaha/goose-formal/issues/213)
at Gooxedo `d3e942add4987054a4635c82e52f06611afef6e3` and
goose-to-wasm `2ac92981326333b71a1e6b3c911c69171c149cca`.
This describes a limitation of the reference interpreter. The program
compiles to valid optimized Wasm. There is no function proof or replay
for the edit distance or its lower-byte helper at this revision.

The first eight instruction bytes read the frame base, save it in local
21, push 3,120 and add. The two unsigned groups of this positive signed
constant give `48 + 24 * 128`. There are three 520-byte rows and three
equally sized initialization temporaries. The current reservation
recognizers match only `Small32`. More importantly, execution of
`Add32` on `Large` and `Frame` reaches the interpreter's `Trap` for
**every** budget, before the first input guard.

## Reproduce on the pinned tools

Run from the repository root with the compiler environment from
[CONTINUE.MD](../CONTINUE.MD). The diagnostic checks the prefix against
the actual module, then proves its effect for any continuation in the
ordinary interpreter. The 48-byte calculation below is for the isolated
prefix. No compiler proof credit comes from this check.

```sh
set -eu
mkdir -p build
d=$(mktemp -d build/frame-213-XXXXXXXX)
"$GOOSEW" --library -O2 "$SELFHOST/main.goose" -o "$d/Module.wasm"
node -e 'new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))' "$d/Module.wasm"
python3 - "$d/Module.wasm" <<'PY'
import hashlib, sys
from pathlib import Path
from trusted.layout import layout

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == "a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74"
reader, signature, body = layout(raw).body(595)
assert signature == (b"\x7e" * 3, b"\x7e")
assert body["instruction_offset"] == 1502916
assert reader.take(8) == bytes.fromhex("23 00 22 15 41 b0 18 6a")
PY
cp src/{Bits,Encode,Semantics,Signed,Wasm}.bend "$d/"
cat > "$d/Frame213.bend" <<'BEND'
import Base
import ./Wasm.bend as W
import ./Encode.bend as E

def prefix(tail: W.Code) -> W.Code:
  W.Step{W.ReadFrame{},W.Step{W.Tee{21n},W.Step{W.Large32{W.Groups{48n,24n}},W.Step{W.Add32{},tail}}}}

def exact_bytes() -> {E.emit(prefix(W.End{}),[]) == [35n,0n,34n,21n,65n,176n,24n,106n] : List<&2,Nat>}:
  {==}

def peak() -> {E.scratch(prefix(W.End{})) == 48n : Nat}:
  {==}

def absorbed(tail: W.Code,ls: W.Locals,m: Nat,limit: Nat,budget: Nat) ->
  {W.limited_in(prefix(tail),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m,limit,budget) == W.Trap{} : W.Flow}:
  match tail:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Call{_,_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
BEND
(cd "$d" && bend Frame213.bend --verdict)
```

## Independent source checks

These reductions isolate the two extraction failures without any loop,
call, negative operand or external mutable input.

```goose
fn first() -> i64 { var row: i64[65] = [0; 65]; return row[0]; }
fn plus32(b: u8) -> u8 { return b + 32; }
```

With `./gooxedo verify FILE FUNCTION --auto --wasm -O2`, the first
fails on the repeat expression (node kind 25) and the second on byte
addition (kind 19). In the actual `checker.goose` these are lines 3508
and 3500. Independent IR capture rejects nodes 89545 and 89466.
The standalone addition isolates syntax and typing only. The real
helper establishes the ASCII range before adding 32.

The first Wasm prerequisite is to recognize the exact two-group
immediate in both reservation calculations and prove checked frame
addition with the existing bounds. Separate work remains for mutable
local i64 rows, initialization and copy, nested traversal, the guarded
byte addition and the complete function proof. The full compiler and
hosted gates remain outstanding.
