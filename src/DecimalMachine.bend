import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Target.bend as T
import ./Backedge.bend as Edge

# The compiled reader keeps its cursor in memory. Local 3 holds the
# starting position, 4 the value, 5 the length and 8 the data address.
def cell(v: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Long{v},W.Position{}}

def ready(+xs: List<&2,Nat>, +ptr: Nat, record: Nat, +old: Nat, start: Nat, n: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Pointer{ptr,xs},W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Long{S.count(xs)},W.SetAt{4n,W.Long{n},W.SetAt{3n,W.Long{start},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Mutable{record,0n,cell(old)},
    W.SetAt{0n,W.DirectSlice{ptr,S.count(xs),xs},ls}}}}}}}}}

def after(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: after(tail)
    case W.Call{i,arity,callee,tail}: after(tail)
    case W.Block{W.Block{W.Loop{a,b},c},d}: d
    case W.Block{W.Loop{a,b},c}: c
    case W.Block{a,b}: after(a)
    case _: W.End{}

def last(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: b
    case _: W.End{}

def finish(f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.observe(W.limited(last(T.code()),W.leave(W.limited(after(T.code()),W.leave(f),m,limit)),m,limit))

def attempt(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +ops = Edge.body(T.code())
  finish(W.rounds(k,ops,W.scheduled(k,ops,ready(xs,ptr,record,old,start,n,ls),W.Editing{W.Saved{},cell(v)},m),m),m,limit)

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

def leaving(+start: Nat, +v: Nat, n: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_ne(v,start)),out(n,True{},v),out(0n,False{},v))

# Each load repeats its unsigned bound before using the address.
def load(+v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ge(v,n)),S.Fault{},S.choose(S.bit(Nat.is_lt(v,n)),tail,S.Fault{}))

def division(+v: Nat, +n: Nat, +q: Nat, tail: S.Value) -> S.Value:
  S.choose(S.bit(S.div_safe(q,10n)),
    S.choose(S.bit(Cmp.is_le(Z.compare(n,S.quotient(q,10n)))),tail,out(0n,False{},v)),S.Fault{})

def branch(+len: Nat, +b: Nat, +start: Nat, +v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  +leave = leaving(start,v,n)
  S.choose(S.bit(Cmp.is_ge(Z.compare(v,len))),leave,
    load(v,len,S.choose(S.bit(Nat.is_lt(b,48n)),leave,
      load(v,len,S.choose(S.bit(Nat.is_gt(b,57n)),leave,
        load(v,len,division(v,n,quota(digit(b)),tail)))))))

def stop(+xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(0n,xs,ptr,record,old,start,v,n,ls,m,limit) == branch(S.count(xs),W.byte(xs,v),start,v,n,S.Fault{}) : S.Value}:
  {==}

# The locals at the backedge. Later reads use only their newest values.
def advance(+xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals) -> W.Locals:
  +d = digit(W.byte(xs,v))
  W.SetAt{6n,W.Long{moved(v)},W.SetAt{9n,W.Mutable{record,0n,cell(old)},W.SetAt{4n,W.Long{grown(n,d)},
    W.SetAt{6n,W.Long{d},W.SetAt{6n,W.Long{v},W.SetAt{6n,W.Long{v},W.SetAt{6n,W.Long{v},
      ready(xs,ptr,record,old,start,n,ls)}}}}}}}

def step(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(1n+k,xs,ptr,record,old,start,v,n,ls,m,limit) == branch(S.count(xs),W.byte(xs,v),start,v,n,
    attempt(k,xs,ptr,record,old,start,moved(v),grown(n,digit(W.byte(xs,v))),advance(xs,ptr,record,old,start,v,n,ls),m,limit)) : S.Value}:
  {==}
