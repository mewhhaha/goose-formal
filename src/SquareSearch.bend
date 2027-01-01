import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./IntervalTotal.bend as I
import ./LAWS.bend as L
import ./Model.bend as M
import ./SquareArithmetic.bend as R
import ./SquareWidth.bend as W
import ./Semantics.bend as S

def run(k: Nat,u: Nat,lo: Nat,hi: Nat) -> S.Value:
  M.loop0_0(k,S.word(u),S.word(lo),S.word(hi))

def check(u: Nat,+m: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},m,m),S.word(u))

def decrement(m: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},m,S.word(1n))

def fall(k: Nat,u: Nat,lo: Nat,v: S.Value) -> S.Value:
  S.bind(v,+j => M.loop0_0(k,S.word(u),S.word(lo),j))

def step(+k: Nat,+u: Nat,+lo: Nat,+hi: Nat,v: S.Value) -> S.Value:
  S.bind(v,+m => S.choose(check(u,m),
    S.bind(m,+i => M.loop0_0(k,S.word(u),i,S.word(hi))),
    fall(k,u,lo,decrement(m))))

def opened(+k: Nat,+u: Nat,+lo: Nat,+d: Nat,p: R.Top(Nat.add(lo,d))) ->
  {run(1n+k,u,lo,Nat.add(lo,d)) ==
   S.choose(S.bit(W.open(d)),step(k,u,lo,Nat.add(lo,d),R.midpoint(lo,Nat.add(lo,d))),S.word(lo)) : S.Value}:
  +hi = Nat.add(lo,d)
  %W.tested(lo,d,p) :
    {run(1n+k,u,lo,hi) == S.choose(_,step(k,u,lo,hi,R.midpoint(lo,hi)),S.word(lo)) : S.Value}
  {==}

def exact_test(+u: Nat,+m: Nat,p: R.Top(m)) ->
  {check(u,S.word(m)) == S.bit(L.fits(m,u)) : S.Value}:
  %Equal.sym(S.Value,S.binary(S.SignedMul{False{}},S.Exact{},S.word(m),S.word(m)),S.word(R.square(m)),R.product(m,p)) :
    {S.binary(S.SignedLt{},S.Exact{},_,S.word(u)) == S.bit(L.fits(m,u)) : S.Value}
  {==}

def branched(+k: Nat,+u: Nat,+lo: Nat,+hi: Nat,+m: Nat,+j: Nat,eq: {m == 1n+j : Nat},+p: R.Top(m)) ->
  {step(k,u,lo,hi,S.word(m)) ==
   S.choose(S.bit(L.fits(m,u)),run(k,u,m,hi),run(k,u,lo,j)) : S.Value}:
  +up = run(k,u,m,hi)
  +down = run(k,u,lo,j)
  +test = S.bit(L.fits(m,u))
  %Equal.sym(S.Value,check(u,S.word(m)),test,exact_test(u,m,p)) :
    {S.choose(_,up,fall(k,u,lo,decrement(S.word(m)))) == S.choose(test,up,down) : S.Value}
  %Equal.sym(S.Value,decrement(S.word(m)),S.word(j),R.previous(m,j,eq,p)) :
    {S.choose(test,up,fall(k,u,lo,_)) == S.choose(test,up,down) : S.Value}
  {==}

def split(+k: Nat,+u: Nat,+lo: Nat,+t: Nat,+p: R.Top(Nat.add(lo,1n+t))) ->
  {run(1n+k,u,lo,Nat.add(lo,1n+t)) ==
   S.choose(S.bit(L.fits(W.middle(lo,t),u)),run(k,u,W.middle(lo,t),Nat.add(lo,1n+t)),
            run(k,u,lo,Nat.add(lo,B.half(t)))) : S.Value}:
  +hi = Nat.add(lo,1n+t)
  +j = Nat.add(lo,B.half(t))
  +m = W.middle(lo,t)
  +answer = S.choose(S.bit(L.fits(m,u)),run(k,u,m,hi),run(k,u,lo,j))
  %Equal.sym(S.Value,run(1n+k,u,lo,hi),S.choose(S.bit(True{}),step(k,u,lo,hi,R.midpoint(lo,hi)),S.word(lo)),
    opened(k,u,lo,1n+t,p)) : {_ == answer : S.Value}
  %Equal.sym(S.Value,R.midpoint(lo,hi),S.word(m),W.exact(lo,t,p)) :
    {step(k,u,lo,hi,_) == answer : S.Value}
  branched(k,u,lo,hi,m,j,{==},W.middle_top(lo,t,p))

def halt(+k: Nat,+u: Nat,+lo: Nat,+p: W.Limit(Nat.add(lo,0n)),a: L.Lower(lo,u),b: L.Upper(Nat.add(lo,0n),u)) ->
  L.Answer(u,run(1n+k,u,lo,Nat.add(lo,0n))):
  (lo,opened(k,u,lo,0n,W.included(Nat.add(lo,0n),p)),W.reduced(lo,0n,p),a,%A.right_zero(lo) : L.Upper(_,u) b)

def either(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def yes(+m: Nat,+u: Nat,ok: {L.fits(m,u) == True{} : Bool}) -> L.Lower(m,u):
  %Equal.sym(Bool,L.fits(m,u),True{},ok) : {Bool.or(Nat.is_eq(m,0n),_) == True{} : Bool}
  either(Nat.is_eq(m,0n))

def no(+j: Nat,+u: Nat,ok: {L.fits(1n+j,u) == False{} : Bool}) -> L.Upper(j,u):
  %Equal.sym(Bool,L.fits(1n+j,u),False{},ok) : {Bool.or(Nat.is_eq(j,1025n),Bool.not(_)) == True{} : Bool}
  either(Nat.is_eq(j,1025n))

def decide(+u: Nat,+b: Bool,+x: S.Value,+y: S.Value,
           high: @ok:{b == True{} : Bool} -> L.Answer(u,x),
           low: @ok:{b == False{} : Bool} -> L.Answer(u,y)) ->
  L.Answer(u,S.choose(S.bit(b),x,y)):
  match b:
    case True{}: high({==})
    case False{}: low({==})

def impossible(+t: Nat,small: W.Width(0n,1n+t)) -> {False{} == True{} : Bool}:
  match t:
    case 0n: small
    case 1n+j: small

# Each branch halves the distance between the two inclusive endpoints.
# At most eleven updates fit in the entry distance of 1,025. Keep every
# unused round in the call to the original model.
def fuel(k: Nat,extra: Nat) -> Nat: 1n+Nat.add(k,extra)

def search(k: Nat,+extra: Nat,+u: Nat,+lo: Nat,+d: Nat,+small: W.Width(k,d),
           +p: W.Limit(Nat.add(lo,d)),a: L.Lower(lo,u),b: L.Upper(Nat.add(lo,d),u)) ->
  L.Answer(u,run(fuel(k,extra),u,lo,Nat.add(lo,d))):
  match k d:
    case +j 0n: halt(Nat.add(j,extra),u,lo,p,a,b)
    case 0n 1n+ +t:
      I.impossible(L.Answer(u,run(fuel(0n,extra),u,lo,Nat.add(lo,1n+t))),impossible(t,small))
    case 1n+ +j 1n+ +t:
      +hi = Nat.add(lo,1n+t)
      +m = W.middle(lo,t)
      +n = Nat.add(lo,B.half(t))
      +e = B.half(1n+t)
      +f = fuel(j,extra)
      +test = L.fits(m,u)
      +up = run(f,u,m,hi)
      +down = run(f,u,lo,n)
      +eq = W.remains(lo,t)
      %Equal.sym(S.Value,run(1n+f,u,lo,hi),S.choose(S.bit(test),up,down),split(f,u,lo,t,W.included(hi,p))) :
        L.Answer(u,_)
      decide(u,test,up,down,
        ok =>
          %Equal.sym(Nat,hi,Nat.add(m,e),eq) : L.Answer(u,run(f,u,m,_))
          search(j,extra,u,m,e,W.upper(j,t,small),%eq : W.Limit(_) p,yes(m,u,ok),%eq : L.Upper(_,u) b),
        ok => search(j,extra,u,lo,B.half(t),W.lower(j,t,small),W.shrink(lo,t,p),a,no(n,u,ok)))
