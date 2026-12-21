import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

# Shared normal form for the two wrapping executions. No entry condition
# is available here. Preserve the independent signed tests, unsigned load
# bounds, and a fault on exhaustion of the actual loop budget.
def word(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def mask(x: Nat,i: Nat) -> Nat:
  B.masked(64n,x,B.boundary(True{},B.low(6n,B.masked(64n,i,63n))))

def found(g: Nat,x: Nat) -> Nat:
  S.sum(64n,B.low(64n,B.shift(6n,g)),S.trailing(64n,x))

def next(i: Nat) -> Nat:
  S.sum(64n,i,1n)

def miss() -> S.Value:
  S.boundary(True{},0n)

def read(+i: Nat,+size: Nat,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,size))),miss(),S.within(Nat.is_lt(i,size),v))

def hit(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(found(i,word(xs,i))))

def step(xs: List<&2,List<&2,Nat>>,+size: Nat,+g: Nat,+v: Nat,more: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ne(v,0n)),hit(xs,found(g,v)),read(next(g),size,more))

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,v: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      step(xs,S.rows(ys),g,v,walk(k,xs,ys,next(g),word(ys,next(g))))

def prefix(+size: Nat,+groups: Nat,+w: Nat,+v: Nat,g: Nat,more: S.Value) -> S.Value:
  read(w,size,S.choose(S.bit(Nat.is_ne(v,0n)),S.word(found(w,v)),read(g,groups,more)))

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,after: Nat) -> S.Value:
  +cell = next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(next(w),6n)
  prefix(S.rows(xs),S.rows(ys),w,mask(word(xs,w),cell),g,
    walk(1n+S.rows(ys),xs,ys,g,mask(word(ys,g),next(w))))
