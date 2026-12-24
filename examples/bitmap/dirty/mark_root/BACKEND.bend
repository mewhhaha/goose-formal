import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,ys,off,i,owner,roots,list,m):
  match off:
    case True{}: {==}
    case False{}:
      +xs = xs
      +ys = ys
      +i = i
      +ok = Nat.is_lt(i,S.rows(xs))
      +flags = I.column(xs,i,3n)
      I.compiled(Nat.cmp(i,S.rows(xs)),I.column(xs,i,0n),Nat.is_eq(B.masked(8n,flags,2n),0n),I.column(xs,i,1n),I.column(xs,i,2n),
        S.Good{P.record(S.replaced(xs,i,3n,I.stored(flags)),I.appended(ys,i))},S.Good{P.record(xs,ys)},
        S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(ok,S.word(flags)),S.word(2n)),S.word(0n)),
        P.update(I.raise(ok,xs,i,3n,flags),xs,ys,I.item(i)),I.masked(ok,flags,2n),P.writes(xs,ys,i,flags))
