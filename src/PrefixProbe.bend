import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./PrefixCode.bend as C
import ./PrefixRule.bend as P
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z

# The first eleven instructions test the signed key and read bits 14
# and 15 of the memo word. A cache miss keeps the owner and the key.
def body() -> W.Code:
  A.take(11n,C.main(),W.End{})

def run(+a: R.ABI,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)

def trial(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> K.Read:
  +tag = B.push(low,B.push(high,0n))
  +next : K.Read = K.NeedSize{p,W.Long{i},st}
  +hit : K.Read = K.FoundSize{W.Flag{Nat.is_eq(tag,2n)},st}
  +row = Bool.pick(K.Read,Cmp.is_lt(bound),Bool.pick(K.Read,Nat.is_eq(tag,0n),next,hit),K.Aborted{})
  +value = Bool.pick(K.Read,Bool.not(miss),row,next)
  +out = Bool.pick(K.Read,Cmp.is_ge(bound),K.Aborted{},Bool.pick(K.Read,Cmp.is_lt(bound),value,K.Aborted{}))
  +done : K.Read = K.FoundSize{W.Flag{False{}},st}
  Bool.pick(K.Read,neg,done,Bool.pick(K.Read,Bool.not(large),out,done))

def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) ==
    trial(R.owner(a,xs),i,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
     B.odd(B.high(14n,M.bits(ys,i))),B.odd(B.high(15n,M.bits(ys,i)))) : K.Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def lookup(p: W.Slot,i: Nat,st: W.State,hit: Maybe<&2,D.Class>) -> K.Read:
  match hit:
    case None{}: K.NeedSize{p,W.Long{i},st}
    case Some{c}: K.FoundSize{W.Flag{Nat.is_eq(D.size(c),1n)},st}

def answer(p: W.Slot,i: Nat,+st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> K.Read:
  Bool.pick(K.Read,out,K.FoundSize{W.Flag{False{}},st},
    Bool.pick(K.Read,inside,lookup(p,i,st,hit),K.Aborted{}))

def agree(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+miss: Bool,+lo: Bool,+hi: Bool) ->
  {trial(p,i,st,neg,large,bound,miss,lo,hi) ==
    answer(p,i,st,Bool.or(neg,large),Cmp.is_lt(bound),D.cached(miss,lo,hi)) : K.Read}:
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

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) ==
    answer(R.owner(a,xs),i,R.state(ys),X.outside(i,R.initial(a)),
      Nat.is_lt(i,S.rows(R.initial(a))),P.lookup(ys,i)) : K.Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(R.initial(a))))
  +bound = Nat.cmp(i,S.rows(R.initial(a)))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +lo = B.odd(B.high(14n,M.bits(ys,i)))
  +hi = B.odd(B.high(15n,M.bits(ys,i)))
  +goal = answer(p,i,st,X.outside(i,R.initial(a)),Nat.is_lt(i,S.rows(R.initial(a))),P.lookup(ys,i))
  Equal.trans(K.Read,K.read(run(a,xs,ys,i,top,ls,m)),trial(p,i,st,neg,large,bound,miss,lo,hi),goal,
    execute(top,a,xs,ys,i,ls,m),agree(p,i,st,neg,large,bound,miss,lo,hi))
