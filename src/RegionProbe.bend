import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./RegionCache.bend as E
import ./ImageTypeRule.bend as X
import ./RegionCode.bend as C
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Signed.bend as Z
import ./FlagField.bend as F

def body() -> W.Code:
  A.take(2n,C.main(),W.End{})

def run(a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)

# The bounds check repeats at every address computation. On a cache
# miss the next block needs only the receiver, key and current state.
def load(+bound: Cmp,ok: K.Read) -> K.Read:
  Bool.pick(K.Read,Cmp.is_ge(bound),K.Aborted{},Bool.pick(K.Read,Cmp.is_lt(bound),ok,K.Aborted{}))

def trial(p: W.Slot,i: Nat,+st: W.State,neg: Bool,large: Bool,+bound: Cmp,same: Bool,valid: Bool,cached: Nat) -> K.Read:
  +miss : K.Read = K.NeedSize{p,W.Long{i},st}
  +zero : K.Read = K.FoundSize{W.Long{0n},st}
  result = load(bound,K.FoundSize{W.Long{cached},st})
  ready = load(bound,Bool.pick(K.Read,Bool.not(valid),miss,result))
  row = load(bound,Bool.pick(K.Read,same,ready,miss))
  Bool.pick(K.Read,neg,zero,Bool.pick(K.Read,Bool.not(large),row,zero))

def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) ==
   trial(R.owner(a,xs),i,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_eq(M.tag(ys,i),B.low(32n,i)),F.hit(20n,11n,M.bits(ys,i)),E.cached(ys,i)) : K.Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def answer(p: W.Slot,i: Nat,+st: W.State,out: Bool,inside: Bool,hit: Bool,cached: Nat) -> K.Read:
  Bool.pick(K.Read,out,K.FoundSize{W.Long{0n},st},
    Bool.pick(K.Read,inside,
      Bool.pick(K.Read,hit,K.FoundSize{W.Long{cached},st},K.NeedSize{p,W.Long{i},st}),K.Aborted{}))

def agree(+p: W.Slot,+i: Nat,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+same: Bool,+valid: Bool,+cached: Nat) ->
  {trial(p,i,st,neg,large,bound,same,valid,cached) ==
   answer(p,i,st,Bool.or(neg,large),Cmp.is_lt(bound),Bool.and(same,valid),cached) : K.Read}:
  match neg large bound same valid:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} EQ{} _ _: {==}
    case False{} False{} GT{} _ _: {==}
    case False{} False{} LT{} False{} _: {==}
    case False{} False{} LT{} True{} False{}: {==}
    case False{} False{} LT{} True{} True{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) ==
   answer(R.owner(a,xs),i,R.state(ys),X.outside(i,R.initial(a)),
    Nat.is_lt(i,S.rows(R.initial(a))),E.hit(ys,i),E.cached(ys,i)) : K.Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(R.initial(a))))
  +bound = Nat.cmp(i,S.rows(R.initial(a)))
  +same = Nat.is_eq(M.tag(ys,i),B.low(32n,i))
  +bits = M.bits(ys,i)
  +cached = E.cached(ys,i)
  +goal = answer(p,i,st,X.outside(i,R.initial(a)),Cmp.is_lt(bound),E.hit(ys,i),cached)
  %Equal.sym(K.Read,K.read(run(a,xs,ys,i,top,ls,m)),trial(p,i,st,neg,large,bound,same,F.hit(20n,11n,bits),cached),
    execute(top,a,xs,ys,i,ls,m)) : {_ == goal : K.Read}
  %Equal.sym(Bool,F.hit(20n,11n,bits),B.test(20n,bits),F.observe(20n,11n,bits)) :
    {trial(p,i,st,neg,large,bound,same,_,cached) == goal : K.Read}
  agree(p,i,st,neg,large,bound,same,B.test(20n,bits),cached)
