import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailCode.bend as C
import ./TailRule.bend as U
import ./Wasm.bend as W

# The cached answer leaves the body with its flag in local 2. Otherwise
# the search starts with the receiver, the key and no caller frame.
type Read is Data:
  Unread{}
  Aborted{}
  Found{v: W.Slot,st: W.State}
  Missing{p: W.Slot,i: W.Slot,base: W.Locals,st: W.State}

def read(f: W.Flow) -> Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(Read,b,read(x),read(y))
    case W.Run{+ls,W.EmptyStack{},st}: Missing{W.get(ls,0n),W.get(ls,1n),W.shared(ls),st}
    case W.Jump{0n,ls,st}: Found{W.get(ls,2n),st}
    case W.Trap{}: Aborted{}
    case _: Unread{}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case W.Jump{_,ls,_}: ls
    case _: W.BaseLocals{}

def Holds(r: Read,+f: W.Flow) -> Type:
  match r:
    case Unread{}: Unit
    case Aborted{}: {f == W.Trap{} : W.Flow}
    case Found{x,st}:
      {f == W.Jump{0n,frame(f),st} : W.Flow} & {W.get(frame(f),2n) == x : W.Slot}
    case Missing{p,i,b,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} & {W.get(frame(f),1n) == i : W.Slot} & {W.shared(frame(f)) == b : W.Locals}

def exact(+f: W.Flow) -> Holds(read(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Jump{0n,ls,st}: ({==},{==})
    case W.Jump{1n+_,_,_}: Unit{}
    case W.Trap{}: {==}
    case W.Run{_,W.EmptyStack{},_}: ({==},{==},{==},{==})
    case W.Run{_,W.Push{_,_},_}: Unit{}
    case W.Exited{_,_}: Unit{}

def evidence(+f: W.Flow,+r: Read,ok: {read(f) == r : Read}) -> Holds(r,F.path(f)):
  %ok : Holds(_,F.path(f))
  exact(f)

def path(+f: W.Flow) -> {read(f) == read(F.path(f)) : Read}:
  match f:
    case W.Fork{True{},l,r}: path(l)
    case W.Fork{False{},l,r}: path(r)
    case W.Run{ls,s,st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def use(+f: W.Flow,+g: W.Flow,+v: Read,ok: {F.path(f) == F.path(g) : W.Flow},end: {read(g) == v : Read}) ->
  {read(f) == v : Read}:
  %Equal.sym(Read,read(f),read(F.path(f)),path(f)) : {_ == v : Read}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {read(_) == v : Read}
  %path(g) : {_ == v : Read}
  end

def body() -> W.Code:
  A.take(11n,C.main(),W.End{})

def run(+top: Bool,+a: R.ABI,xs: U.Rows(),ys: U.Rows(),i: Nat,ls: W.Locals,m: Nat,n: Nat) -> W.Flow:
  W.limited(body(),R.start(P.params(top,R.owner(a,xs),i,ls),ys),m,n)

def need(p: W.Slot,i: Nat,ls: W.Locals,st: W.State) -> Read:
  Missing{p,W.Long{i},W.shared(ls),st}

def trial(+p: W.Slot,+i: Nat,+ls: W.Locals,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> Read:
  +tag = B.push(low,B.push(high,0n))
  +next = need(p,i,ls,st)
  +hit : Read = Found{W.Flag{Nat.is_eq(tag,2n)},st}
  +row = Bool.pick(Read,Cmp.is_lt(bound),Bool.pick(Read,Nat.is_eq(tag,0n),next,hit),Aborted{})
  +value = Bool.pick(Read,Bool.not(miss),row,next)
  +out = Bool.pick(Read,Cmp.is_ge(bound),Aborted{},Bool.pick(Read,Cmp.is_lt(bound),value,Aborted{}))
  +done : Read = Found{W.Flag{False{}},st}
  Bool.pick(Read,neg,done,Bool.pick(Read,Bool.not(large),out,done))

def execute(+top: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {read(run(top,a,xs,ys,i,ls,m,n)) ==
    trial(R.owner(a,xs),i,ls,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
     B.odd(B.high(24n,M.bits(ys,i))),B.odd(B.half(B.high(24n,M.bits(ys,i))))) : Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def lookup(p: W.Slot,i: Nat,ls: W.Locals,st: W.State,hit: Maybe<&2,D.Class>) -> Read:
  match hit:
    case None{}: need(p,i,ls,st)
    case Some{c}: Found{W.Flag{Nat.is_eq(D.size(c),1n)},st}

def answer(p: W.Slot,i: Nat,ls: W.Locals,+st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> Read:
  Bool.pick(Read,out,Found{W.Flag{False{}},st},Bool.pick(Read,inside,lookup(p,i,ls,st,hit),Aborted{}))

def agree(+p: W.Slot,+i: Nat,+ls: W.Locals,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+miss: Bool,+lo: Bool,+hi: Bool) ->
  {trial(p,i,ls,st,neg,large,bound,miss,lo,hi) ==
    answer(p,i,ls,st,Bool.or(neg,large),Cmp.is_lt(bound),D.cached(miss,lo,hi)) : Read}:
  match neg large bound miss lo hi:
    case True{} _ _ _ _ _: {==}
    case False{} True{} _ _ _ _: {==}
    case False{} False{} EQ{} _ _ _: {==}
    case False{} False{} GT{} _ _ _: {==}
    case False{} False{} LT{} True{} _ _: {==}
    case False{} False{} LT{} False{} False{} False{}: {==}
    case False{} False{} LT{} False{} True{} False{}: {==}
    case False{} False{} LT{} False{} False{} True{}: {==}
    case False{} False{} LT{} False{} True{} True{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(run(top,a,xs,ys,i,ls,m,n)) == answer(R.owner(a,xs),i,ls,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),U.lookup(ys,i)) : Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +lo = B.odd(B.high(24n,M.bits(ys,i)))
  +hi = B.odd(B.half(B.high(24n,M.bits(ys,i))))
  +goal = answer(p,i,ls,st,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),U.lookup(ys,i))
  +probe = read(run(top,a,xs,ys,i,ls,m,n))
  %Equal.sym(Read,probe,trial(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
    Nat.cmp(i,S.rows(R.initial(a))),miss,lo,hi),execute(top,a,xs,ys,i,ls,m,n)) : {_ == goal : Read}
  %length : {trial(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,_)),Nat.cmp(i,_),miss,lo,hi) == goal : Read}
  agree(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,S.rows(ys))),Nat.cmp(i,S.rows(ys)),miss,lo,hi)
