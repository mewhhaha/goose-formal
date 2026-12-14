import Base
import ./PROOF.bend as P
import ./Query.bend as Q
import ./QueryBranch.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeMachine.bend as M
import ./Tables.bend as T
import ./Target.bend as Target
import ./TypeQuery.bend as K
import ./TypeRow.bend as R
import ./TypeSize.bend as Y

def compiled(+cut: Cmp, +neg: Bool, +past: Bool, +checks: Nat, +order: Cmp,
             +row: List<&2,Nat>, +wide: Bool, +p: S.Policy) ->
  {K.flow(neg,past,checks,order,1n,S.cell(row,0n),P.rule(S.cell(row,11n)),
     Q.ContinueWith{B.run(Q.EqualTo{S.cell(row,11n),0n},order,1n,S.word(10n),
       M.run(cut,neg,past,checks,order,row,wide)),M.run(cut,neg,past,checks,order,row,wide)}) ==
   P.source(neg,past,Cmp.is_lt(order),S.cell(row,0n),S.cell(row,11n),
     Y.source(Cmp.is_lt(cut),neg,past,Cmp.is_lt(order),row,wide,p),p) : S.Value}:
  +tag = S.cell(row,0n)
  +len = S.cell(row,11n)
  +hit = Cmp.is_lt(order)
  +query = P.rule(len)
  +condition = P.relative(neg,past,hit,tag,len,p)
  +next = M.run(cut,neg,past,checks,order,row,wide)
  +fallback = Y.source(Cmp.is_lt(cut),neg,past,hit,row,wide,p)
  +short = B.run(Q.EqualTo{len,0n},order,1n,S.word(10n),next)
  +k : Q.Rest = Q.ContinueWith{short,next}
  Equal.trans(S.Value,K.flow(neg,past,checks,order,1n,tag,query,k),
    B.zero(condition,order,1n,len,S.word(10n),next),P.source(neg,past,hit,tag,len,fallback,p),
    K.followed(neg,past,checks,order,1n,tag,query,k,p,{==}),
    B.guarded(condition,order,1n,len,S.word(10n),next,fallback,p,
      M.compiled(cut,neg,past,checks,order,row,wide,p)))

def Target.execution(xs,id,wide,record,data,header,m):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  # The direct callees retain at least two explicit checks, one for
  # length_storage and one for array_kind. The rest depend on inlining.
  checks = Nat.sub(T.helper_checks(Target.code()),2n)
  compiled(Z.compare(id,13n),R.negative(id),R.past(id,size),checks,Nat.cmp(id,size),
    S.row_at(xs,id),wide,S.Modulo{m})
