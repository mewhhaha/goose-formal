import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The compiled decimal reader, without its code. The cursor is either the
# caller's own reference or one word lent from the caller's frame. A
# caller that lends the word can also pass only the front of its text.
type Home is Data:
  Shared{record: Nat, old: Nat}
  Lent{}
  Front{len: Nat}

def cell(v: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Long{v},W.Position{}}

def address(home: Home) -> W.Slot:
  match home:
    case Shared{record,old}: W.Mutable{record,0n,cell(old)}
    case _: W.Frame{0n}

def text(home: Home, +xs: List<&2,Nat>, ptr: Nat) -> W.Slot:
  match home:
    case Front{len}: W.Region{ptr,0n,len,xs}
    case _: W.DirectSlice{ptr,S.count(xs),xs}

def measure(home: Home, xs: List<&2,Nat>) -> W.Slot:
  match home:
    case Front{len}: W.Length{len}
    case _: W.Long{S.count(xs)}

def origin(home: Home, xs: List<&2,Nat>, ptr: Nat) -> W.Slot:
  match home:
    case Front{len}: W.Address{ptr,0n,xs}
    case _: W.Pointer{ptr,xs}

def holding(home: Home, v: Nat) -> W.State:
  match home:
    case Shared{record,old}: W.Editing{W.Saved{},cell(v)}
    case _: W.Copying{W.Saved{},8n,W.Cell{0n,W.Long{v},W.Unknown{}}}

# Local 3 holds the starting position, 4 the value, 5 the length and 8
# the data address. The others are temporaries.
def ready(+xs: List<&2,Nat>, +ptr: Nat, +home: Home, start: Nat, n: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,origin(home,xs,ptr),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,measure(home,xs),W.SetAt{4n,W.Long{n},W.SetAt{3n,W.Long{start},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,address(home),
    W.SetAt{0n,text(home,xs,ptr),ls}}}}}}}}}

# The low byte of the 32-bit difference, as the masked digit.
def digit(+b: Nat) -> Nat:
  B.low(8n,S.difference(32n,b,48n))

def quota(+d: Nat) -> Nat:
  S.bound_result(S.Minus{},64n,False{},63n,d)

def grown(n: Nat, d: Nat) -> Nat:
  S.sum(64n,S.multiply(64n,n,10n),d)

def moved(v: Nat) -> Nat:
  S.sum(64n,v,1n)

def out(n: Nat, ok: Bool, v: Nat) -> S.Value:
  S.Good{S.Pair{S.Pair{S.Word{n},S.Bit{ok}},S.Word{v}}}

def leaving(+start: Nat, +v: Nat, yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ne(v,start)),yes,no)

# Each load repeats its unsigned bound before using the address.
def load(+v: Nat, +len: Nat, +size: Nat, tail: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ge(v,len)),S.Fault{},S.choose(S.bit(Nat.is_lt(v,size)),tail,S.Fault{}))

def division(+n: Nat, +q: Nat, over: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.bit(S.div_safe(q,10n)),
    S.choose(S.bit(Cmp.is_le(Z.compare(n,S.quotient(q,10n)))),tail,over),S.Fault{})

# One trip up to its two exits and the backedge. A text can be shorter
# than the bytes behind it. Both sizes are checked on every load.
def branch(+len: Nat, +size: Nat, +b: Nat, +v: Nat, +n: Nat, +leave: S.Value, over: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(v,len))),leave,
    load(v,len,size,S.choose(S.bit(Nat.is_lt(b,48n)),leave,
      load(v,len,size,S.choose(S.bit(Nat.is_gt(b,57n)),leave,
        load(v,len,size,division(n,quota(digit(b)),over,tail)))))))

# The locals at the backedge. Later reads use only their newest values.
def advance(+xs: List<&2,Nat>, +ptr: Nat, +home: Home, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals) -> W.Locals:
  +d = digit(W.byte(xs,v))
  W.SetAt{6n,W.Long{moved(v)},W.SetAt{9n,address(home),W.SetAt{4n,W.Long{grown(n,d)},
    W.SetAt{6n,W.Long{d},W.SetAt{6n,W.Long{v},W.SetAt{6n,W.Long{v},W.SetAt{6n,W.Long{v},
      ready(xs,ptr,home,start,n,ls)}}}}}}}
