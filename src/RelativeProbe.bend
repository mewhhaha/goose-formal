import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./RelativeCode.bend as C
import ./RelativeRule.bend as Q
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z

# Distinguish an early return from the fallthrough that still has to
# search. Only the latter path needs the question and its memo shift.
type Read is Data:
  InvalidLink{}
  AbortLink{}
  FoundLink{v: W.Slot,st: W.State}
  NeedLink{p: W.Slot,i: W.Slot,own: W.Slot,k: W.Slot,st: W.State}

def read(f: W.Flow) -> Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(Read,b,read(x),read(y))
    case W.Run{+ls,W.EmptyStack{},st}: NeedLink{W.get(ls,0n),W.get(ls,1n),W.get(ls,6n),W.get(ls,7n),st}
    case W.Jump{0n,ls,st}: FoundLink{W.get(ls,3n),st}
    case W.Trap{}: AbortLink{}
    case _: InvalidLink{}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case W.Jump{_,ls,_}: ls
    case _: W.BaseLocals{}

def Holds(r: Read,+f: W.Flow) -> Type:
  match r:
    case InvalidLink{}: Unit
    case AbortLink{}: {f == W.Trap{} : W.Flow}
    case FoundLink{x,st}:
      {f == W.Jump{0n,frame(f),st} : W.Flow} & {W.get(frame(f),3n) == x : W.Slot}
    case NeedLink{p,i,o,k,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} & {W.get(frame(f),1n) == i : W.Slot} &
      {W.get(frame(f),6n) == o : W.Slot} & {W.get(frame(f),7n) == k : W.Slot}

def exact(+f: W.Flow) -> Holds(read(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Jump{0n,ls,st}: ({==},{==})
    case W.Jump{1n+_,_,_}: Unit{}
    case W.Trap{}: {==}
    case W.Run{_,W.EmptyStack{},_}: ({==},{==},{==},{==},{==})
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
  A.take(18n,C.main(),W.End{})

def last() -> W.Code:
  W.Step{W.Get{3n},W.End{}}

def finish(f: W.Flow,m: Nat) -> W.Flow:
  R.finish(W.exec(last(),W.leave(f),m))

def params(top: Bool,p: W.Slot,i: Nat,own: Bool,ls: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{2n,W.Flag{own},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,W.Long{i},W.SetAt{2n,W.Flag{own},ls}}}

def run(+a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,own: Bool,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(params(top,R.owner(a,xs),i,own,ls),ys),m)

def need(p: W.Slot,i: Nat,+own: Bool,st: W.State) -> Read:
  NeedLink{p,W.Long{i},W.Flag{own},W.Small{Q.shift(own)},st}

def trial(+own: Bool,+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> Read:
  +tag = B.push(low,B.push(high,0n))
  +next = need(p,i,own,st)
  +hit : Read = FoundLink{W.Flag{Nat.is_eq(tag,2n)},st}
  +row = Bool.pick(Read,Cmp.is_lt(bound),Bool.pick(Read,Nat.is_eq(tag,0n),next,hit),AbortLink{})
  +value = Bool.pick(Read,Bool.not(miss),row,next)
  +out = Bool.pick(Read,Cmp.is_ge(bound),AbortLink{},Bool.pick(Read,Cmp.is_lt(bound),value,AbortLink{}))
  +done : Read = FoundLink{W.Flag{False{}},st}
  Bool.pick(Read,neg,done,Bool.pick(Read,Bool.not(large),out,done))

# The callee receives its arguments in either order of assignment, and
# each question reads its own pair of memo bits.
def execute(+top: Bool,+own: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {read(run(a,xs,ys,i,own,top,ls,m)) ==
    trial(own,R.owner(a,xs),i,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
     B.odd(B.high(Q.shift(own),M.bits(ys,i))),B.odd(B.high(1n+Q.shift(own),M.bits(ys,i)))) : Read}:
  match top own:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def lookup(p: W.Slot,i: Nat,own: Bool,st: W.State,hit: Maybe<&2,D.Class>) -> Read:
  match hit:
    case None{}: need(p,i,own,st)
    case Some{c}: FoundLink{W.Flag{Nat.is_eq(D.size(c),1n)},st}

def answer(p: W.Slot,i: Nat,own: Bool,+st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> Read:
  Bool.pick(Read,out,FoundLink{W.Flag{False{}},st},
    Bool.pick(Read,inside,lookup(p,i,own,st,hit),AbortLink{}))

def agree(+own: Bool,+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+miss: Bool,+lo: Bool,+hi: Bool) ->
  {trial(own,p,i,st,neg,large,bound,miss,lo,hi) ==
    answer(p,i,own,st,Bool.or(neg,large),Cmp.is_lt(bound),D.cached(miss,lo,hi)) : Read}:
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

def top_bit(+own: Bool,+x: Nat) ->
  {B.odd(B.high(1n+Q.shift(own),x)) == B.odd(B.half(B.high(Q.shift(own),x))) : Bool}:
  match own:
    case True{}: {==}
    case False{}: {==}

def simulate(+top: Bool,+own: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ls: W.Locals,+m: Nat,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(run(a,xs,ys,i,own,top,ls,m)) ==
    answer(R.owner(a,xs),i,own,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(own,ys,i)) : Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(ys)))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +word = M.bits(ys,i)
  +lo = B.odd(B.high(Q.shift(own),word))
  +hi = B.odd(B.high(1n+Q.shift(own),word))
  +goal = answer(p,i,own,st,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(own,ys,i))
  +probe = read(run(a,xs,ys,i,own,top,ls,m))
  %Equal.sym(Read,probe,trial(own,p,i,st,neg,Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
    Nat.cmp(i,S.rows(R.initial(a))),miss,lo,hi),execute(top,own,a,xs,ys,i,ls,m)) : {_ == goal : Read}
  %length : {trial(own,p,i,st,neg,Cmp.is_ge(Z.compare(i,_)),Nat.cmp(i,_),miss,lo,hi) == goal : Read}
  %top_bit(own,word) : {trial(own,p,i,st,neg,large,Nat.cmp(i,S.rows(ys)),miss,lo,hi) ==
    answer(p,i,own,st,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),D.cached(miss,lo,_)) : Read}
  agree(own,p,i,st,neg,large,Nat.cmp(i,S.rows(ys)),miss,lo,hi)
