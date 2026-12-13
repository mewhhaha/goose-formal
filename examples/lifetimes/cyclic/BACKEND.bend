import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Tables.bend as T
import ./Query.bend as Q
import ./Lookup.bend as D
import ./PROOF.bend as P
import ./Target.bend as Target

def inspect(+checks: Nat, +order: Cmp, +flags: Nat, +p: S.Policy) ->
  {Q.load(checks,LT{},Q.load(1n,order,P.flag(S.word(flags),p))) ==
    P.flag(S.within(Cmp.is_lt(order),S.word(flags)),p) : S.Value}:
  match checks order:
    case 0n LT{}:
      {==}
    case 0n EQ{}:
      {==}
    case 0n GT{}:
      {==}
    case 1n+n LT{}:
      {==}
    case 1n+n EQ{}:
      {==}
    case 1n+n GT{}:
      {==}

def recurse(+checks: Nat, +rec: Bool, +order: Cmp, +flags: Nat, +p: S.Policy) ->
  {S.choose(S.bit(rec),S.bit(True{}),Q.load(checks,LT{},Q.load(1n,order,P.flag(S.word(flags),p)))) ==
    S.choose(S.bit(rec),S.bit(True{}),P.flag(S.within(Cmp.is_lt(order),S.word(flags)),p)) : S.Value}:
  match rec:
    case True{}:
      {==}
    case False{}:
      inspect(checks,order,flags,p)

def entry(+pos: Bool, +order: Cmp, +checks: Nat, +rec: Nat, +fn: Nat,
          +nodes: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {S.choose(S.bit(pos),
    Q.load(1n,order,S.choose(S.bit(Nat.is_ne(rec,0n)),S.bit(True{}),Q.load(checks,order,
      Q.load(1n,Nat.cmp(fn,S.rows(nodes)),P.flag(S.word(D.field(nodes,fn,1n)),p))))),S.bit(False{})) ==
    P.source(pos,Cmp.is_lt(order),rec,fn,nodes,p) : S.Value}:
  match pos order:
    case False{} _:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}
    case True{} LT{}:
      recurse(checks,Nat.is_ne(rec,0n),Nat.cmp(fn,S.rows(nodes)),D.field(nodes,fn,1n),p)

def Target.execution(nodes,frames,id,p,l,ns,nh,fs,m):
  +frames = frames
  +id = id
  entry(Cmp.is_gt(Z.compare(id,0n)),Nat.cmp(id,S.rows(frames)),Nat.sub(T.checks(Target.code()),2n),
    D.field(frames,id,27n),D.field(frames,id,0n),nodes,S.Modulo{m})
