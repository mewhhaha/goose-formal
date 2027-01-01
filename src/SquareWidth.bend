import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./FloatFold.bend as F
import ./IntervalTotal.bend as I
import ./SquareArithmetic.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# For hi = lo + 1 + t the middle is lo + 1 + floor(t/2).
def middle(lo: Nat,t: Nat) -> Nat: 1n+Nat.add(lo,B.half(t))

def center(+lo: Nat,+t: Nat) ->
  {B.half(Nat.add(Nat.add(lo,Nat.add(lo,1n+t)),1n)) == middle(lo,t) : Nat}:
  match lo:
    case 0n:
      %Equal.sym(Nat,Nat.add(t,1n),1n+t,A.swap(t,1n)) :
        {B.half(1n+_) == middle(0n,t) : Nat}
      {==}
    case 1n+ +k:
      +h = Nat.add(k,1n+t)
      %Equal.sym(Nat,Nat.add(k,1n+h),1n+Nat.add(k,h),A.right_succ(k,h)) :
        {B.half(1n+Nat.add(_,1n)) == middle(1n+k,t) : Nat}
      %Equal.sym(Nat,B.half(Nat.add(Nat.add(k,h),1n)),middle(k,t),center(k,t)) :
        {1n+_ == middle(1n+k,t) : Nat}
      {==}

def remains(+lo: Nat,+t: Nat) ->
  {Nat.add(lo,1n+t) == Nat.add(middle(lo,t),B.half(1n+t)) : Nat}:
  +a = B.half(t)
  +b = B.half(1n+t)
  %Equal.sym(Nat,Nat.add(lo,1n+t),1n+Nat.add(lo,t),A.right_succ(lo,t)) :
    {_ == Nat.add(middle(lo,t),b) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(lo,a),b),Nat.add(lo,Nat.add(a,b)),I.group(lo,a,b)) :
    {1n+Nat.add(lo,t) == 1n+_ : Nat}
  %Equal.sym(Nat,Nat.add(a,b),Nat.add(b,a),A.swap(a,b)) :
    {1n+Nat.add(lo,t) == 1n+Nat.add(lo,_) : Nat}
  %Equal.sym(Nat,Nat.add(b,a),t,I.parts(t)) :
    {1n+Nat.add(lo,t) == 1n+Nat.add(lo,_) : Nat}
  {==}

def smaller(+lo: Nat,+d: Nat,p: R.Top(Nat.add(lo,d))) -> R.Top(lo):
  I.inside(lo,1n+Z.weight(11n),I.under(lo,d,1n+Z.weight(11n),R.low(11n,Nat.add(lo,d),p)))

def middle_top(+lo: Nat,+t: Nat,p: R.Top(Nat.add(lo,1n+t))) -> R.Top(middle(lo,t)):
  smaller(middle(lo,t),B.half(1n+t),%remains(lo,t) : R.Top(_) p)

def exact(+lo: Nat,+t: Nat,+p: R.Top(Nat.add(lo,1n+t))) ->
  {R.midpoint(lo,Nat.add(lo,1n+t)) == S.word(middle(lo,t)) : S.Value}:
  %center(lo,t) : {R.midpoint(lo,Nat.add(lo,1n+t)) == S.word(_) : S.Value}
  R.middle(lo,Nat.add(lo,1n+t),smaller(lo,1n+t,p),p)

def open(d: Nat) -> Bool:
  match d:
    case 0n: False{}
    case 1n+t: True{}

def ordered(lo: Nat,+d: Nat) ->
  {Nat.is_lt(lo,Nat.add(lo,d)) == open(d) : Bool}:
  match lo d:
    case 0n 0n: {==}
    case 0n 1n+t: {==}
    case 1n+ +k +j: ordered(k,j)

def tested(+lo: Nat,+d: Nat,+p: R.Top(Nat.add(lo,d))) ->
  {S.binary(S.SignedLt{},S.Exact{},S.word(lo),S.word(Nat.add(lo,d))) == S.bit(open(d)) : S.Value}:
  +hi = Nat.add(lo,d)
  %ordered(lo,d) : {S.binary(S.SignedLt{},S.Exact{},S.word(lo),S.word(hi)) == S.bit(_) : S.Value}
  %I.less(lo,d,R.clear(lo,smaller(lo,d,p)),R.clear(hi,p)) :
    {S.binary(S.SignedLt{},S.Exact{},S.word(lo),S.word(hi)) == S.bit(_) : S.Value}
  {==}

def step_down(+x: Nat,p: R.Top(1n+x)) -> R.Top(x):
  I.inside(x,1n+Z.weight(11n),A.weaken(x,Z.weight(11n),R.low(11n,1n+x,p)))

def Width(+k: Nat,+d: Nat) -> Data:
  {Nat.is_lt(d,Z.weight(k)) == True{} : Bool}

def upper(+k: Nat,+t: Nat,p: Width(1n+k,1n+t)) -> Width(k,B.half(1n+t)):
  I.inside(B.half(1n+t),Z.weight(k),I.halved(k,t,I.strict(1n+t,Z.weight(1n+k),p)))

def lower(+k: Nat,+t: Nat,p: Width(1n+k,1n+t)) -> Width(k,B.half(t)):
  I.inside(B.half(t),Z.weight(k),I.lesser(k,t,I.strict(1n+t,Z.weight(1n+k),p)))

def initial() -> Width(11n,1025n): {==}

def Limit(+x: Nat) -> Data:
  {Nat.is_lt(x,1026n) == True{} : Bool}

def included(+x: Nat,p: Limit(x)) -> R.Top(x):
  I.inside(x,1n+Z.weight(11n),F.strict(x,1025n,1n+Z.weight(11n),
    I.strict(x,1026n,p),A.weaken(1025n,Z.weight(11n),I.strict(1025n,Z.weight(11n),initial()))))

def reduced(+lo: Nat,+d: Nat,p: Limit(Nat.add(lo,d))) -> Limit(lo):
  I.inside(lo,1026n,I.under(lo,d,1026n,I.strict(Nat.add(lo,d),1026n,p)))

def shrink(+lo: Nat,+t: Nat,p: Limit(Nat.add(lo,1n+t))) -> Limit(Nat.add(lo,B.half(t))):
  +m = Nat.add(lo,B.half(t))
  I.inside(m,1026n,A.weaken(m,1025n,I.strict(1n+m,1026n,
    reduced(1n+m,B.half(1n+t),%remains(lo,t) : Limit(_) p))))
