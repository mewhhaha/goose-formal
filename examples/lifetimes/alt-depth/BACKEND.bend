import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Query.bend as Q
import ./Lookup.bend as D
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

def select(outside: Bool, greater: Bool, bound: Nat, +depth: Nat) -> S.Value:
  S.choose(S.bit(outside),S.choose(S.bit(Bool.not(greater)),S.word(L.wide(depth)),S.word(L.wide(bound))),
    S.word(L.wide(depth)))

def maximum(+outside: Bool, +greater: Bool, +bound: Nat, +depth: Nat) ->
  {select(outside,greater,bound,depth) ==
    S.word(L.wide(Bool.pick(Nat,Bool.and(outside,greater),bound,depth))) : S.Value}:
  match outside greater:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def Target.execution(roots,island,root,bound,l,alt,data,m):
  +roots = roots
  +bound = bound
  +i = L.wide(root)
  +order = Nat.cmp(i,S.rows(roots))
  +hit = Cmp.is_lt(order)
  +raw = D.field(roots,i,15n)
  +outside = Nat.is_eq(island,0n)
  +depth = B.extend(15n,16n,raw)
  +greater = Cmp.is_gt(Z.compare32(bound,depth))
  +v = select(outside,greater,bound,depth)
  +goal = S.word(L.answer(outside,bound,raw))
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,P.source(hit,outside,bound,raw,p),S.within(hit,goal),
    P.exact(hit,outside,bound,raw,p)) :
    {Q.load(1n,order,v) == _ : S.Value}
  %maximum(outside,greater,bound,depth) : {Q.load(1n,order,v) == S.within(hit,_) : S.Value}
  D.checked(1n,order,v)
