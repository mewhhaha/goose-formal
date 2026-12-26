"""Check the byte memory laws, compare them with an engine and break them."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parent / "src"

# A word, a byte, a flag, a 16-bit number, a pointer to an array header, a
# word and an array header at address 3.
EXAMPLE = """import Base
import ./FlatMemory.bend as F
import ./FrameMemory.bend as K
import ./RecordMemory.bend as M
import ./TableMemory.bend as L
import ./Wasm.bend as W

def shared() -> M.Value:
  M.Part{M.Header{4096n,W.Unknown{}}}

def owned() -> M.Value:
  M.Other{M.Inline{M.Bytes{4096n,0n,[]}}}

def words(last: Nat) -> M.Record:
  M.Field{0n,0n,M.Number{M.Long{513n}},M.Field{8n,1n,M.Number{M.Small{7n}},M.Field{9n,2n,M.Number{M.Flag{True{}}},
    M.Field{10n,6n,M.Part{M.Unsigned{2056n}},M.Field{12n,3n,shared(),M.Field{16n,4n,M.Number{M.Long{last}},M.Field{24n,5n,owned(),M.End{}}}}}}}}

def bytes(last: Nat) -> List<&2,Nat>:
  [9n,9n,9n,1n,2n,0n,0n,0n,0n,0n,0n,7n,1n,8n,8n,0n,16n,0n,0n,last,0n,0n,0n,0n,0n,0n,0n,
   0n,16n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,9n]

def placed() -> M.Placed(words(4n),3n,bytes(4n)):
  ((({==},Unit{}),{==}),((({==},Unit{}),{==}),((M.flag(True{}),{==}),(({==},{==}),(({==},{==}),((({==},Unit{}),{==}),(({==},(({==},{==}),(({==},{==}),(({==},{==}),Unit{})))),Unit{})))))))

def store() -> M.Outcome(Some{words(5n)},M.Long{5n},16n,3n,bytes(4n)):
  M.store(words(4n),M.Long{5n},16n,3n,bytes(4n),({==},Unit{}),{==},placed())

def stored() -> {F.store(M.width(M.Long{5n}),19n,5n,bytes(4n)) == F.Stored{bytes(5n)} : F.Access}:
  {==}

def state(last: Nat) -> W.State:
  W.Editing{W.Unknown{},M.writable(words(last))}

def model() -> {W.step(W.Store64{},W.Push{W.Long{5n},W.Push{W.Mutable{3n,16n,W.Unknown{}},W.EmptyStack{}}},W.BaseLocals{},state(4n),0n) ==
                W.Run{W.BaseLocals{},W.EmptyStack{},state(5n)} : W.Flow}:
  M.write(words(4n),M.Long{5n},16n,3n,W.Unknown{},W.BaseLocals{},W.EmptyStack{},W.Unknown{},0n)

def loaded() -> {W.step(W.Load8{},W.Push{W.Mutable{3n,8n,W.Unknown{}},W.EmptyStack{}},W.BaseLocals{},state(4n),0n) ==
                 W.Run{W.BaseLocals{},W.Push{W.Small{7n},W.EmptyStack{}},state(4n)} : W.Flow}:
  M.current(words(4n),False{},3n,8n,W.Unknown{},W.BaseLocals{},W.EmptyStack{},W.Unknown{},0n)

def ahead() -> {W.step(W.StoreField{True{},W.Groups{16n,0n}},W.Push{W.Long{5n},W.Push{W.Mutable{3n,0n,W.Unknown{}},W.EmptyStack{}}},
                       W.BaseLocals{},state(4n),0n) == W.Run{W.BaseLocals{},W.EmptyStack{},state(5n)} : W.Flow}:
  M.write_field(words(4n),M.Long{5n},W.Groups{16n,0n},0n,3n,W.Unknown{},W.BaseLocals{},W.EmptyStack{},W.Unknown{},0n)

def half() -> {W.step(W.LoadU16{},W.Push{W.Mutable{3n,10n,W.Unknown{}},W.EmptyStack{}},W.BaseLocals{},state(4n),0n) ==
               W.Run{W.BaseLocals{},W.Push{W.Half{2056n},W.EmptyStack{}},state(4n)} : W.Flow}:
  M.current_part(words(4n),M.LoadU16{},3n,10n,W.Unknown{},W.BaseLocals{},W.EmptyStack{},W.Unknown{},0n)

def tag() -> {W.step(W.Load32{20n},W.Push{W.Mutable{3n,24n,W.Unknown{}},W.EmptyStack{}},W.BaseLocals{},state(4n),0n) ==
              W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},state(4n)} : W.Flow}:
  M.current_tag(words(4n),M.Bytes{4096n,0n,[]},3n,24n,W.Unknown{},W.BaseLocals{},W.EmptyStack{},W.Unknown{},0n,{==})

def refused() -> {M.change(words(4n),12n,M.Long{5n}) == None{} : Maybe<&2,M.Record>}:
  {==}

# A field after an array header starts 24 bytes later, not 8.
def overlap() -> {M.separate(M.Field{0n,0n,owned(),M.Field{16n,1n,M.Number{M.Long{0n}},M.End{}}}) == False{} : Bool}:
  {==}

def truncated() -> {F.store(M.width(M.Small{300n}),0n,300n,[7n]) == F.Stored{[44n]} : F.Access}:
  {==}

# A frame of 16 bytes at address 2, with bytes 7 and 8 at its offset 8.
def rest() -> K.Rest:
  K.Rest{W.Saved{},[],[],0n,0n,0n,K.Bare{}}

def frame() -> K.Trail:
  K.Wrote{9n,8n,K.Wrote{8n,7n,K.Fresh{}}}

def saved() -> {W.step(W.StorePair{},W.Push{W.Parcel{[7n,8n]},W.Push{W.Frame{8n},W.EmptyStack{}}},W.BaseLocals{},K.state(rest(),16n,K.Fresh{}),0n) ==
                K.put([7n,8n],8n,rest(),16n,K.Fresh{},W.BaseLocals{},W.EmptyStack{}) : W.Flow}:
  K.write(K.Pair{7n,8n},8n,rest(),16n,K.Fresh{},W.BaseLocals{},W.EmptyStack{},0n)

def read() -> {W.step(W.LoadPair{},W.Push{W.Frame{8n},W.EmptyStack{}},W.BaseLocals{},K.state(rest(),16n,frame()),0n) ==
               W.Run{W.BaseLocals{},W.Push{W.Parcel{[7n,8n]},W.EmptyStack{}},K.state(rest(),16n,frame())} : W.Flow}:
  K.read(False{},8n,rest(),16n,frame(),W.BaseLocals{},W.EmptyStack{},0n)

def unwritten() -> {W.step(W.LoadPair{},W.Push{W.Frame{9n},W.EmptyStack{}},W.BaseLocals{},K.state(rest(),16n,frame()),0n) == W.Trap{} : W.Flow}:
  K.read(False{},9n,rest(),16n,frame(),W.BaseLocals{},W.EmptyStack{},0n)

def replayed() -> {K.replay(frame(),2n,W.zeros(20n)) == F.put(10n,[7n,8n],W.zeros(20n)) : List<&2,Nat>}:
  K.replayed([7n,8n],8n,K.Fresh{},2n,W.zeros(20n))

def matched() -> {F.store(M.short(M.Unsigned{2055n}),10n,2055n,W.zeros(20n)) == F.Stored{K.replay(frame(),2n,W.zeros(20n))} : F.Access}:
  K.engine(M.short(M.Unsigned{2055n}),2055n,[7n,8n],10n,W.zeros(20n),{==},{==})

def held() -> {F.bytes(10n,2n,K.replay(frame(),2n,W.zeros(20n))) == [7n,8n] : List<&2,Nat>}:
  K.loaded(2n,8n,frame(),2n,W.zeros(20n),K.reserved(2n,8n,2n,16n,K.Fresh{},W.zeros(20n),{==},{==}))

def copied() -> {W.step(W.Copy{},W.Push{W.Small{2n},W.Push{W.Frame{8n},W.Push{W.Frame{9n},W.EmptyStack{}}}},W.BaseLocals{},
                        K.state(rest(),16n,frame()),0n) ==
                 W.Fork{True{},W.Run{W.BaseLocals{},W.EmptyStack{},K.state(rest(),16n,K.Wrote{10n,8n,K.Wrote{9n,7n,frame()}})},
                   W.Trap{}} : W.Flow}:
  K.copy(2n,8n,9n,rest(),16n,frame(),W.BaseLocals{},W.EmptyStack{},0n)

# A table of two rows at address 1: a byte at offset 0 and a 16-bit number
# at offset 1 of four bytes.
def columns() -> M.Columns:
  M.Column{0n,0n,W.Byte{},M.Column{1n,1n,W.Unsigned16{},M.Last{}}}

def rows() -> List<&2,List<&2,Nat>>:
  [[5n,258n],[6n,3n]]

def table() -> L.Rows(rows(),columns(),4n,1n,[9n,5n,2n,1n,9n,6n,3n,0n,9n]):
  (((({==},Unit{}),{==}),(({==},{==}),Unit{})),(((({==},Unit{}),{==}),(({==},{==}),Unit{})),Unit{}))

# A slice of the table: address 1 and two elements.
def described() -> M.Placed(M.Field{0n,0n,M.Other{M.Packed{M.Rows{1n,4n,M.schema(columns()),rows()}}},M.End{}},0n,
                            [1n,0n,0n,0n,2n,0n,0n,0n]):
  (({==},(({==},{==}),(({==},{==}),Unit{}))),Unit{})

def second() -> M.Placed(L.row(columns(),[6n,3n]),5n,[9n,5n,2n,1n,9n,6n,3n,0n,9n]):
  L.select(rows(),1n,columns(),4n,1n,[9n,5n,2n,1n,9n,6n,3n,0n,9n],{==},table())

def column() -> {W.step(W.LoadU16{},W.Push{L.pointer(5n,1n,4n,columns(),[6n,3n]),W.EmptyStack{}},W.BaseLocals{},W.Plain{W.Saved{}},0n) ==
                 W.Run{W.BaseLocals{},W.Push{W.Half{3n},W.EmptyStack{}},W.Plain{W.Saved{}}} : W.Flow}:
  L.column_part(columns(),[6n,3n],M.LoadU16{},5n,1n,4n,W.BaseLocals{},W.EmptyStack{},W.Plain{W.Saved{}},0n)

def character() -> M.Reads(M.span(False{}),8n,3n,[9n,9n,7n,8n]):
  L.character([7n,8n],1n,2n,[9n,9n,7n,8n],{==},({==},({==},Unit{})))
"""

# Each changed definition, in this work or in the model, and the law that
# has to fail.
# Laws of TableMemory. The others are in files that FrameMemory imports.
LAST = ("valued", "indexed", "byte", "select", "column_part_field")
MUTANTS = [
    ("FlatMemory", "case d <> ds _ <> xs: d <> over(ds,xs)", "case d <> ds _ <> xs: d <> xs", "over_size"),
    ("FlatMemory", "case 1n+_ Nil{}: []\n    case 1n+k x <> xs: x <> put(k,data,xs)",
     "case 1n+_ Nil{}: []\n    case 1n+k x <> xs: put(k,data,xs)", "size"),
    ("FlatMemory", "Bool.or(Nat.is_le(Nat.add(b,y),a),", "Bool.or(Nat.is_le(b,a),", "frame"),
    ("FlatMemory", "case T.One{}: [B.low(8n,x)]", "case T.One{}: [x]", "decoded"),
    ("RecordMemory", "case Number{Long{_}} Ones{_}: True{}", "case Number{Long{_}} Ones{_}: False{}", "swap"),
    ("RecordMemory", "+Sigma<{F.low(width(v),number(v)) == number(v) : Nat}, _ => Full(v)>",
     "+Sigma<{F.low(T.One{},number(v)) == number(v) : Nat}, _ => Full(v)>", "fresh"),
    ("RecordMemory", "Bool.and(free(rest,at,n),disjoint(rest))", "disjoint(rest)", "store"),
    ("RecordMemory", "False{}: W.StoreByte{}", "False{}: W.Store64{}", "write"),
    ("RecordMemory", "case Other{Inline{_}}: 24n", "case Other{Inline{_}}: 8n", "contained"),
    ("RecordMemory", "case Signed{_}: T.Two{}", "case Signed{_}: T.Four{}", "widths"),
    ("Wasm", "    case Half{v}:\n      Half{v}\n    case _:\n      Unknown{}\n\ndef loaded32",
     "    case Half{v}:\n      Half{0n}\n    case _:\n      Unknown{}\n\ndef loaded32", "caught"),
    ("Wasm", "write_current(Nat.add(at, number(off)), v, wide", "write_current(at, v, wide", "write_field"),
    ("Wasm", "case Small{x} False{}:\n      Run{ls, Push{Small{x}, stack}, state}",
     "case Small{x} _:\n      Run{ls, Push{Small{x}, stack}, state}", "took"),
    ("Wasm", "case Long{x} True{}:\n      Run{ls, Push{Long{x}, stack}, state}",
     "case Long{x} True{}:\n      Run{ls, Push{Long{x}, EmptyStack{}}, state}", "took"),
    ("Wasm", "case Small{x} Small{n} False{}:\n      Entry{at, ordinal, Small{n}, rest}",
     "case Small{x} Small{n} False{}:\n      Entry{at, ordinal, Small{x}, rest}", "swap"),
    ("Wasm", "case Small{x} Flag{b} False{}:\n      Entry{at, ordinal, Small{Bool.pick(Nat, b, 1n, 0n)}, rest}",
     "case Small{x} Flag{b} False{}:\n      Entry{at, ordinal, Small{Bool.pick(Nat, b, 0n, 1n)}, rest}", "swap"),
    ("RecordMemory", "case Number{Small{_}}: Small{bit(b)}", "case Number{Small{_}}: Flag{b}", "swap"),
    ("Wasm", "ok = Nat.is_le(Nat.add(at, S.count(xs)), top)", "ok = Nat.is_le(at, top)", "stored"),
    ("Wasm", "put_bytes(xs, 1n+at, SetAt{at, Small{x}, mem})", "SetAt{at, Small{x}, put_bytes(xs, 1n+at, mem)}", "logged"),
    ("Wasm", "cons_byte(get(mem, at), fetch(n, 1n+at, mem))", "cons_byte(get(mem, at), fetch(n, at, mem))", "fetched"),
    ("FrameMemory", "case Low{x}: [B.low(8n,B.low(32n,x))]", "case Low{x}: [x]", "write"),
    ("Wasm", "    case Unsigned16{}:\n      Half{v}", "    case Unsigned16{}:\n      Signed16{v}", "valued"),
    ("Wasm", "at = Nat.add(base,Nat.mul(index,stride))", "at = Nat.add(base,index)", "indexed"),
    ("Wasm", "Push{Small{byte(data, i)}, s}", "Push{Small{byte(data, 0n)}, s}", "byte"),
    ("TableMemory", "Rows(rest,cs,stride,Nat.add(base,stride),memory)", "Rows(rest,cs,stride,base,memory)", "select"),
    ("TableMemory", "M.got(M.get(row(cs,values),Nat.add(at,M.step_size(k)))", "M.got(M.get(row(cs,values),at)", "column_part_field"),
    ("FrameMemory", "case Wrote{i,x,rest}: newer(Nat.is_eq(at,i)", "case Wrote{i,x,rest}: newer(Nat.is_le(at,i)", "looked"),
]


def bend(folder, name, *flags):
    return subprocess.run(["bend", name, *flags], cwd=folder, stdin=subprocess.DEVNULL, capture_output=True, text=True)


def copy(folder):
    folder.mkdir()
    for path in SOURCES.glob("*.bend"):
        shutil.copyfile(path, folder / path.name)
    return folder


def reject(work, number, name, old, new, law):
    """Break one definition and expect its law to fail."""
    folder = copy(work / str(number))
    source = (folder / f"{name}.bend").read_text()
    assert source.count(old) == 1, old
    (folder / f"{name}.bend").write_text(source.replace(old, new))
    target = "FlatMemory" if name == "FlatMemory" else "TableMemory" if law in LAST else "FrameMemory"
    result = bend(folder, f"{target}.bend")
    assert result.returncode and f"Location: {law}\n" in result.stdout + result.stderr, (old, result)


with tempfile.TemporaryDirectory() as work:
    folder = copy(Path(work) / "good")
    (folder / "Example.bend").write_text(EXAMPLE)
    # The example imports the four files, and the kernel checks them too.
    result = bend(folder, "Example.bend", "--verdict")
    assert not result.returncode and result.stdout.strip() == "ALL PROOFS CHECK", result
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda job: reject(Path(work), job[0], *job[1]), enumerate(MUTANTS)))
    print(f"Checked four files and an example, and rejected {len(MUTANTS)} broken variants.")
    result = bend(folder, "FlatMemory.bend", "-o", "memory.mjs")
    assert not result.returncode, result
    # These two count down by twos, which takes too long for large numbers.
    compiled = (folder / "memory.mjs").read_text()
    for head, value in (("function $Bits_half(_x_0) {", "Math.floor(_x_0 / 2)"), ("function $Bits_odd($0) {", "$0 % 2 === 1")):
        assert compiled.count(head) == 1
        compiled = compiled.replace(head, f"{head}\n  return {value};")
    (folder / "memory.mjs").write_text(compiled)
    subprocess.run(["node", HERE / "flat_memory.mjs", folder / "memory.mjs"], check=True)
