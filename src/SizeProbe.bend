import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z

# A miss continues with the original receiver and key. A jump leaves
# the whole function with a return value in local 2.
type Read is Data:
  Rejected{}
  Aborted{}
  FoundSize{result: W.Slot,state: W.State}
  NeedSize{receiver: W.Slot,key: W.Slot,state: W.State}

def read(f: W.Flow) -> Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(Read,b,read(x),read(y))
    case W.Run{+ls,W.EmptyStack{},st}: NeedSize{W.get(ls,0n),W.get(ls,1n),st}
    case W.Jump{0n,ls,st}: FoundSize{W.get(ls,2n),st}
    case W.Trap{}: Aborted{}
    case _: Rejected{}

def body() -> W.Code:
  A.take(11n,C.main(),W.End{})

def params(top: Bool,p: W.Slot,i: Nat,base: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{1n,W.Long{i},W.SetAt{0n,p,base}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,W.Long{i},base}}

def trial(+p: W.Slot,+i: Nat,+st: W.State,+sign: Cmp,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> Read:
  +tag = B.push(low,B.push(high,0n))
  +next : Read = NeedSize{p,W.Long{i},st}
  +hit : Read = FoundSize{W.Extended{S.difference(32n,tag,1n)},st}
  +row = Bool.pick(Read,Cmp.is_lt(bound),Bool.pick(Read,Nat.is_eq(tag,0n),next,hit),Aborted{})
  +value = Bool.pick(Read,Bool.not(miss),row,next)
  +out = Bool.pick(Read,Cmp.is_ge(bound),Aborted{},Bool.pick(Read,Cmp.is_lt(bound),value,Aborted{}))
  Bool.pick(Read,Cmp.is_ge(sign),out,FoundSize{W.Long{0n},st})

def lookup(p: W.Slot,i: Nat,st: W.State,hit: Maybe<&2,D.Class>) -> Read:
  match hit:
    case None{}: NeedSize{p,W.Long{i},st}
    case Some{c}: FoundSize{W.Extended{D.size(c)},st}

def answer(p: W.Slot,i: Nat,+st: W.State,sign: Cmp,bound: Cmp,hit: Maybe<&2,D.Class>) -> Read:
  Bool.pick(Read,Cmp.is_lt(sign),FoundSize{W.Long{0n},st},
    Bool.pick(Read,Cmp.is_lt(bound),lookup(p,i,st,hit),Aborted{}))

def agree(+p: W.Slot,+i: Nat,+st: W.State,+sign: Cmp,+bound: Cmp,+miss: Bool,+lo: Bool,+hi: Bool) ->
  {trial(p,i,st,sign,bound,miss,lo,hi) == answer(p,i,st,sign,bound,D.cached(miss,lo,hi)) : Read}:
  match sign bound miss lo hi:
    case LT{} _ _ _ _: {==}
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case EQ{} LT{} True{} _ _: {==}
    case EQ{} LT{} False{} False{} False{}: {==}
    case EQ{} LT{} False{} True{} False{}: {==}
    case EQ{} LT{} False{} False{} True{}: {==}
    case EQ{} LT{} False{} True{} True{}: {==}
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}
    case GT{} LT{} True{} _ _: {==}
    case GT{} LT{} False{} False{} False{}: {==}
    case GT{} LT{} False{} True{} False{}: {==}
    case GT{} LT{} False{} False{} True{}: {==}
    case GT{} LT{} False{} True{} True{}: {==}

def run(a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(params(top,R.owner(a,xs),i,ls),ys),m)

def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {read(run(a,xs,ys,i,top,ls,m)) ==
    trial(R.owner(a,xs),i,R.state(ys),Z.compare(i,0n),Nat.cmp(i,S.rows(R.initial(a))),
     Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(M.bits(ys,i)),B.odd(B.half(M.bits(ys,i)))) : Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ls: W.Locals,+m: Nat,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(run(a,xs,ys,i,top,ls,m)) ==
   answer(R.owner(a,xs),i,R.state(ys),Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),D.lookup(ys,i)) : Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +sign = Z.compare(i,0n)
  +b = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +lo = B.odd(M.bits(ys,i))
  +hi = B.odd(B.half(M.bits(ys,i)))
  +rhs = answer(p,i,st,sign,Nat.cmp(i,S.rows(ys)),D.lookup(ys,i))
  +value = read(run(a,xs,ys,i,top,ls,m))
  %Equal.sym(Read,value,trial(p,i,st,sign,Nat.cmp(i,S.rows(R.initial(a))),b,lo,hi),execute(top,a,xs,ys,i,ls,m)) :
    {_ == rhs : Read}
  %length : {trial(p,i,st,sign,Nat.cmp(i,_),b,lo,hi) == rhs : Read}
  agree(p,i,st,sign,Nat.cmp(i,S.rows(ys)),b,lo,hi)

def Holds(r: Read,+f: W.Flow) -> Type:
  match r:
    case Rejected{}: Unit
    case Aborted{}: {f == W.Trap{} : W.Flow}
    case FoundSize{x,st}:
      {f == W.Jump{0n,frame(f),st} : W.Flow} & {W.get(frame(f),2n) == x : W.Slot}
    case NeedSize{p,i,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} & {W.get(frame(f),1n) == i : W.Slot}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case W.Jump{_,ls,_}: ls
    case _: W.BaseLocals{}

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
