import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./FlagField.bend as Flag
import ./FrameCache.bend as E
import ./FrameLinked.bend as C
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailProbe.bend as K
import ./TailRule.bend as U
import ./Wasm.bend as W

# The optimized body first tests the key and then reads the cached size.
# A hit leaves the size in local 2, a miss keeps the two arguments.
def body() -> W.Code:
  A.take(2n,C.main(),W.End{})

def run(+top: Bool,+a: R.ABI,xs: U.Rows(),ys: U.Rows(),i: Nat,ls: W.Locals,m: Nat,n: Nat) -> W.Flow:
  W.limited(body(),R.start(P.params(top,R.owner(a,xs),i,ls),ys),m,n)

# The bounds check repeats at every address computation.
def load(+bound: Cmp,ok: K.Read) -> K.Read:
  Bool.pick(K.Read,Cmp.is_ge(bound),K.Aborted{},Bool.pick(K.Read,Cmp.is_lt(bound),ok,K.Aborted{}))

def trial(+p: W.Slot,+i: Nat,+ls: W.Locals,+st: W.State,neg: Bool,large: Bool,+bound: Cmp,same: Bool,valid: Bool,cached: Nat) -> K.Read:
  +miss = K.need(p,i,ls,st)
  +zero : K.Read = K.Found{W.Long{0n},st}
  result = load(bound,K.Found{W.Long{cached},st})
  ready = load(bound,Bool.pick(K.Read,Bool.not(valid),miss,result))
  row = load(bound,Bool.pick(K.Read,same,ready,miss))
  Bool.pick(K.Read,neg,zero,Bool.pick(K.Read,Bool.not(large),row,zero))

def execute(+top: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {K.read(run(top,a,xs,ys,i,ls,m,n)) ==
   trial(R.owner(a,xs),i,ls,R.state(ys),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.cmp(i,S.rows(R.initial(a))),Nat.is_eq(M.tag(ys,i),B.low(32n,i)),Flag.hit(21n,10n,M.bits(ys,i)),E.cached(ys,i)) : K.Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def answer(p: W.Slot,i: Nat,ls: W.Locals,+st: W.State,out: Bool,inside: Bool,hit: Bool,cached: Nat) -> K.Read:
  Bool.pick(K.Read,out,K.Found{W.Long{0n},st},
    Bool.pick(K.Read,inside,Bool.pick(K.Read,hit,K.Found{W.Long{cached},st},K.need(p,i,ls,st)),K.Aborted{}))

def agree(+p: W.Slot,+i: Nat,+ls: W.Locals,+st: W.State,+neg: Bool,+large: Bool,+bound: Cmp,+same: Bool,+valid: Bool,+cached: Nat) ->
  {trial(p,i,ls,st,neg,large,bound,same,valid,cached) ==
   answer(p,i,ls,st,Bool.or(neg,large),Cmp.is_lt(bound),Bool.and(same,valid),cached) : K.Read}:
  match neg large bound same valid:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} EQ{} _ _: {==}
    case False{} False{} GT{} _ _: {==}
    case False{} False{} LT{} False{} _: {==}
    case False{} False{} LT{} True{} False{}: {==}
    case False{} False{} LT{} True{} True{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(run(top,a,xs,ys,i,ls,m,n)) == answer(R.owner(a,xs),i,ls,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),E.hit(ys,i),E.cached(ys,i)) : K.Read}:
  +p = R.owner(a,xs)
  +st = R.state(ys)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +same = Nat.is_eq(M.tag(ys,i),B.low(32n,i))
  +bits = M.bits(ys,i)
  +cached = E.cached(ys,i)
  +goal = answer(p,i,ls,st,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),E.hit(ys,i),cached)
  %Equal.sym(K.Read,K.read(run(top,a,xs,ys,i,ls,m,n)),trial(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
    Nat.cmp(i,S.rows(R.initial(a))),same,Flag.hit(21n,10n,bits),cached),execute(top,a,xs,ys,i,ls,m,n)) : {_ == goal : K.Read}
  %length : {trial(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,_)),Nat.cmp(i,_),same,Flag.hit(21n,10n,bits),cached) == goal : K.Read}
  %Equal.sym(Bool,Flag.hit(21n,10n,bits),B.test(21n,bits),Flag.observe(21n,10n,bits)) :
    {trial(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,S.rows(ys))),Nat.cmp(i,S.rows(ys)),same,_,cached) == goal : K.Read}
  agree(p,i,ls,st,neg,Cmp.is_ge(Z.compare(i,S.rows(ys))),Nat.cmp(i,S.rows(ys)),same,B.test(21n,bits),cached)
