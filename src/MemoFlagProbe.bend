import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z

# Signed bounds may return false before either memo read. A tag miss
# continues with the receiver and key, even if old bits are nonzero.
def trial(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,miss: Bool,+low: Bool,+high: Bool) -> K.Read:
  +tag = B.push(low,B.push(high,0n))
  +next : K.Read = K.NeedSize{p,W.Long{i},st}
  +hit : K.Read = K.FoundSize{W.Flag{Nat.is_eq(tag,2n)},st}
  +row = Bool.pick(K.Read,Cmp.is_lt(bound),Bool.pick(K.Read,Nat.is_eq(tag,0n),next,hit),K.Aborted{})
  +value = Bool.pick(K.Read,Bool.not(miss),row,next)
  +out = Bool.pick(K.Read,Cmp.is_ge(bound),K.Aborted{},Bool.pick(K.Read,Cmp.is_lt(bound),value,K.Aborted{}))
  +done : K.Read = K.FoundSize{W.Flag{False{}},st}
  Bool.pick(K.Read,neg,done,Bool.pick(K.Read,Bool.not(large),out,done))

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

def observed(+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> K.Read:
  +bits = B.high(n,M.bits(ys,i))
  trial(R.owner(a,xs),i,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
    Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(bits),B.odd(B.half(bits)))

def cached(+n: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +bits = B.high(n,M.bits(ys,i))
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(bits),B.odd(B.half(bits)))

def simulate(+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: W.Flow,
             +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},ok: {K.read(f) == observed(n,a,xs,ys,i) : K.Read}) ->
  {K.read(f) == answer(R.owner(a,xs),i,R.state(ys),X.outside(i,ys),
    Nat.is_lt(i,S.rows(ys)),cached(n,ys,i)) : K.Read}:
  +bits = B.high(n,M.bits(ys,i))
  +out = answer(R.owner(a,xs),i,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),cached(n,ys,i))
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +lo = B.odd(bits)
  +hi = B.odd(B.half(bits))
  Equal.trans(K.Read,K.read(f),observed(n,a,xs,ys,i),out,ok,
    (%length : {trial(p,i,st,neg,Cmp.is_ge(Z.compare(i,_)),Nat.cmp(i,_),miss,lo,hi) == out : K.Read}
      agree(p,i,st,neg,Cmp.is_ge(Z.compare(i,S.rows(ys))),Nat.cmp(i,S.rows(ys)),miss,lo,hi)))
