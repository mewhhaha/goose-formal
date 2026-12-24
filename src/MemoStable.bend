import Base
import ./Bits.bend as B
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./Mask.bend as K
import ./MemoInsert.bend as U
import ./MemoRows.bend as M
import ./RegionRows.bend as R
import ./Semantics.bend as S
import ./SizeFrame.bend as H
import ./TwoBits.bend as T

# Bit 20 of a memo word marks a valid cached width. An answer stored in two
# other bits, below it or above it, keeps that mark.
def beneath(+j: Nat,+m: Nat,+t: Nat,+x: Nat,+v: Nat) ->
  {B.test(j,B.value(T.patch(Nat.add(j,1n+m),Nat.add(j,1n+t),x,v))) == B.test(j,x) : Bool}:
  match j:
    case 0n:
      +b = B.odd(x)
      +rest = T.patch(m,t,B.half(x),v)
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) : {B.odd(_) == b : Bool}
      K.low_bit(b,B.value(rest))
    case 1n+ +n:
      +b = B.odd(x)
      +rest = T.patch(Nat.add(n,1n+m),Nat.add(n,1n+t),B.half(x),v)
      Equal.trans(Bool,B.test(1n+n,B.value(b <> rest)),B.test(n,B.value(rest)),B.test(n,B.half(x)),
        H.next_bit(n,b,rest),beneath(n,m,t,B.half(x),v))

def Marked(+n: Nat) -> Type:
  @+x: Nat -> @+b: Bool -> {B.test(20n,B.value(T.patch(32n,n,x,X.code(b)))) == B.test(20n,x) : Bool}

def relative() -> Marked(4n):
  +x => +b => H.high_bit(4n,14n,x,X.code(b),R.small(b))

def pooled() -> Marked(8n):
  +x => +b => H.high_bit(8n,10n,x,X.code(b),R.small(b))

def owned() -> Marked(10n):
  +x => +b => H.high_bit(10n,8n,x,X.code(b),R.small(b))

def storage() -> Marked(12n):
  +x => +b => H.high_bit(12n,6n,x,X.code(b),R.small(b))

def tail() -> Marked(24n):
  +x => +b => beneath(20n,11n,3n,x,X.code(b))

# The width itself lives in another column, so a stored answer changes no
# probe at all, not even the cached width of its own row.
def update(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+b: Bool,
           safe: {H.observable(q) == True{} : Bool},mark: Marked(B.low(5n,n))) ->
  {H.read(q,U.replace(M.clean(ys,i,B.low(32n,i)),i,n,X.code(b))) == H.read(q,ys) : Nat}:
  +old = M.bits(M.clean(ys,i,B.low(32n,i)),i)
  H.update(q,ys,i,B.value(T.patch(32n,B.low(5n,n),old,X.code(b))),safe,mark(old,b))
