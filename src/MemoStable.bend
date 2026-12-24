import Base
import ./Bits.bend as B
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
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
  @+q: H.Probe -> @+x: Nat -> @+b: Bool -> H.Needs(q,B.value(T.patch(32n,n,x,X.code(b))),x)

def relative_bits(+q: H.Probe,+x: Nat,+b: Bool) -> H.Needs(q,B.value(T.patch(32n,4n,x,X.code(b))),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: H.outer_bit(4n,14n,11n,x,X.code(b),R.small(b))
    case H.Frame{_}: H.outer_bit(4n,15n,10n,x,X.code(b),R.small(b))
    case H.Tail{_}: H.outer_bit(4n,19n,6n,x,X.code(b),R.small(b))

def relative() -> Marked(4n):
  +q => +x => +b => relative_bits(q,x,b)

def pooled_bits(+q: H.Probe,+x: Nat,+b: Bool) -> H.Needs(q,B.value(T.patch(32n,8n,x,X.code(b))),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: H.outer_bit(8n,10n,11n,x,X.code(b),R.small(b))
    case H.Frame{_}: H.outer_bit(8n,11n,10n,x,X.code(b),R.small(b))
    case H.Tail{_}: H.outer_bit(8n,15n,6n,x,X.code(b),R.small(b))

def pooled() -> Marked(8n):
  +q => +x => +b => pooled_bits(q,x,b)

def owned_bits(+q: H.Probe,+x: Nat,+b: Bool) -> H.Needs(q,B.value(T.patch(32n,10n,x,X.code(b))),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: H.outer_bit(10n,8n,11n,x,X.code(b),R.small(b))
    case H.Frame{_}: H.outer_bit(10n,9n,10n,x,X.code(b),R.small(b))
    case H.Tail{_}: H.outer_bit(10n,13n,6n,x,X.code(b),R.small(b))

def owned() -> Marked(10n):
  +q => +x => +b => owned_bits(q,x,b)

def storage_bits(+q: H.Probe,+x: Nat,+b: Bool) -> H.Needs(q,B.value(T.patch(32n,12n,x,X.code(b))),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: H.outer_bit(12n,6n,11n,x,X.code(b),R.small(b))
    case H.Frame{_}: H.outer_bit(12n,7n,10n,x,X.code(b),R.small(b))
    case H.Tail{_}: H.outer_bit(12n,11n,6n,x,X.code(b),R.small(b))

def storage() -> Marked(12n):
  +q => +x => +b => storage_bits(q,x,b)

# The width itself lives in another column, so a stored answer changes no
# probe at all, not even the cached width of its own row.
def update(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+b: Bool,
           safe: {H.observable(q) == True{} : Bool},mark: Marked(B.low(5n,n))) ->
  {H.read(q,U.replace(M.clean(ys,i,B.low(32n,i)),i,n,X.code(b))) == H.read(q,ys) : Nat}:
  +old = M.bits(M.clean(ys,i,B.low(32n,i)),i)
  H.update(q,ys,i,B.value(T.patch(32n,B.low(5n,n),old,X.code(b))),safe,mark(q,old,b))

# The answer about a growing tail. Only a probe of that answer sees it.
def apart(+q: H.Probe) -> Bool:
  match q:
    case H.Count{}: True{}
    case H.Cell{i,+k}: H.observable(H.Cell{i,k})
    case H.Width{_}: True{}
    case H.Frame{_}: True{}
    case H.Tail{_}: False{}

def settled(+q: H.Probe,ok: {apart(q) == True{} : Bool}) -> {H.observable(q) == True{} : Bool}:
  match q:
    case H.Count{}: {==}
    case H.Cell{_,_}: ok
    case H.Width{_}: {==}
    case H.Frame{_}: {==}
    case H.Tail{_}: {==}

def tailed(+q: H.Probe,+x: Nat,+b: Bool,ok: {apart(q) == True{} : Bool}) ->
  H.Needs(q,B.value(T.patch(32n,24n,x,X.code(b))),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: beneath(20n,11n,3n,x,X.code(b))
    case H.Frame{_}: beneath(21n,10n,2n,x,X.code(b))
    case H.Tail{_}: J.absurd({B.test(25n,B.value(T.patch(32n,24n,x,X.code(b)))) == B.test(25n,x) : Bool},J.impossible(ok))

def tail(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+ok: {apart(q) == True{} : Bool}) ->
  {H.read(q,U.replace(M.clean(ys,i,B.low(32n,i)),i,24n,X.code(b))) == H.read(q,ys) : Nat}:
  +old = M.bits(M.clean(ys,i,B.low(32n,i)),i)
  H.update(q,ys,i,B.value(T.patch(32n,B.low(5n,24n),old,X.code(b))),settled(q,ok),tailed(q,old,b,ok))
