import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

# A successful pair of signed tests implies an unsigned in-bounds
# index. If the length had its sign bit set, the second test would fail.
def action(+positive: Bool, +below: Bool, +inside: Bool, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> Type:
  +written = S.within(inside,S.buffer(ys))
  {S.choose(S.choose(S.bit(positive),S.bit(below),S.bit(False{})),S.seq(written,written),S.buffer(xs)) ==
   S.buffer(Bool.pick(List<&2,Nat>,Bool.and(positive,below),ys,xs)) : S.Value}

def skipped(+positive: Bool, +inside: Bool, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  action(positive,False{},inside,xs,ys):
  match positive:
    case False{}:
      {==}
    case True{}:
      {==}

def bounded(+positive: Bool, +inside: Bool, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  action(positive,inside,inside,xs,ys):
  match positive inside:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def checked(+neg: Bool, +high: Bool, +i: Nat, +n: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  action(Cmp.is_gt(Z.order(neg,False{},i,0n)),Cmp.is_lt(Z.order(neg,high,i,n)),Nat.is_lt(i,n),xs,ys):
  match neg high:
    case True{} _:
      {==}
    case False{} True{}:
      skipped(Cmp.is_gt(Nat.cmp(i,0n)),Nat.is_lt(i,n),xs,ys)
    case False{} False{}:
      bounded(Cmp.is_gt(Nat.cmp(i,0n)),Nat.is_lt(i,n),xs,ys)

def L.mark(xs,i):
  +xs = xs
  +i = i
  checked(Z.high(63n,i),Z.high(63n,S.count(xs)),i,S.count(xs),xs,S.replace_byte(xs,i,1n))

def Safety.total(xs,i):
  +xs = xs
  +i = i
  (S.Buffer{L.marked(xs,i),Nil{}},L.mark(xs,i))
