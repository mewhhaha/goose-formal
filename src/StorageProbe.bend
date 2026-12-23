import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./StorageCode.bend as C
import ./StorageRule.bend as Q
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z

# Distinguish an early return from the fallthrough that still has to
# search the row.
type Read is Data:
  InvalidStore{}
  AbortStore{}
  FoundStore{v: W.Slot,st: W.State}
  NeedStore{p: W.Slot,i: W.Slot,st: W.State}

def read(f: W.Flow) -> Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(Read,b,read(x),read(y))
    case W.Run{+ls,W.EmptyStack{},st}: NeedStore{W.get(ls,0n),W.get(ls,1n),st}
    case W.Jump{0n,ls,st}: FoundStore{W.get(ls,2n),st}
    case W.Trap{}: AbortStore{}
    case _: InvalidStore{}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case W.Jump{_,ls,_}: ls
    case _: W.BaseLocals{}

def Holds(r: Read,+f: W.Flow) -> Type:
  match r:
    case InvalidStore{}: Unit
    case AbortStore{}: {f == W.Trap{} : W.Flow}
    case FoundStore{x,st}:
      {f == W.Jump{0n,frame(f),st} : W.Flow} & {W.get(frame(f),2n) == x : W.Slot}
    case NeedStore{p,i,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} & {W.get(frame(f),1n) == i : W.Slot}

def exact(+f: W.Flow) -> Holds(read(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Jump{0n,ls,st}: ({==},{==})
    case W.Jump{1n+_,_,_}: Unit{}
    case W.Trap{}: {==}
    case W.Run{_,W.EmptyStack{},_}: ({==},{==},{==})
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

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def finish(f: W.Flow,m: Nat) -> W.Flow:
  R.finish(W.exec(last(),W.leave(f),m))

def params(top: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,W.Long{i},ls}}

def run(+a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(params(top,R.owner(a,xs),i,ls),ys),m)

def need(p: W.Slot,i: Nat,st: W.State) -> Read:
  NeedStore{p,W.Long{i},st}

def trial(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> Read:
  +tag = B.push(low,B.push(high,0n))
  +next = need(p,i,st)
  +hit : Read = FoundStore{W.Flag{Nat.is_eq(tag,2n)},st}
  +row = Bool.pick(Read,Cmp.is_lt(bound),Bool.pick(Read,Nat.is_eq(tag,0n),next,hit),AbortStore{})
  +value = Bool.pick(Read,Bool.not(miss),row,next)
  +out = Bool.pick(Read,Cmp.is_ge(bound),AbortStore{},Bool.pick(Read,Cmp.is_lt(bound),value,AbortStore{}))
  +done : Read = FoundStore{W.Flag{True{}},st}
  Bool.pick(Read,neg,done,Bool.pick(Read,Bool.not(large),out,done))

# The callee receives its arguments in either order of assignment.
def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {read(run(a,xs,ys,i,top,ls,m)) ==
    trial(R.owner(a,xs),i,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
     B.odd(B.high(12n,M.bits(ys,i))),B.odd(B.high(13n,M.bits(ys,i)))) : Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def lookup(p: W.Slot,i: Nat,st: W.State,hit: Maybe<&2,D.Class>) -> Read:
  match hit:
    case None{}: need(p,i,st)
    case Some{c}: FoundStore{W.Flag{Nat.is_eq(D.size(c),1n)},st}

def answer(p: W.Slot,i: Nat,+st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> Read:
  Bool.pick(Read,out,FoundStore{W.Flag{True{}},st},
    Bool.pick(Read,inside,lookup(p,i,st,hit),AbortStore{}))

def agree(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+miss: Bool,+lo: Bool,+hi: Bool) ->
  {trial(p,i,st,neg,large,bound,miss,lo,hi) ==
    answer(p,i,st,Bool.or(neg,large),Cmp.is_lt(bound),D.cached(miss,lo,hi)) : Read}:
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

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ls: W.Locals,+m: Nat,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(run(a,xs,ys,i,top,ls,m)) ==
    answer(R.owner(a,xs),i,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(ys,i)) : Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(ys)))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +word = M.bits(ys,i)
  +lo = B.odd(B.high(12n,word))
  +hi = B.odd(B.high(13n,word))
  +goal = answer(p,i,st,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(ys,i))
  +probe = read(run(a,xs,ys,i,top,ls,m))
  %Equal.sym(Read,probe,trial(p,i,st,neg,Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
    Nat.cmp(i,S.rows(R.initial(a))),miss,lo,hi),execute(top,a,xs,ys,i,ls,m)) : {_ == goal : Read}
  %length : {trial(p,i,st,neg,Cmp.is_ge(Z.compare(i,_)),Nat.cmp(i,_),miss,lo,hi) == goal : Read}
  agree(p,i,st,neg,large,Nat.cmp(i,S.rows(ys)),miss,lo,hi)
