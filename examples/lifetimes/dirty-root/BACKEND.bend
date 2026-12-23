import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,off,ys,i,owner,roots,list,m):
  match off:
    case True{}: {==}
    case False{}:
      +xs = xs
      +ys = ys
      +i = i
      +ok = Nat.is_lt(i,S.rows(xs))
      +flags = I.column(xs,i,16n)
      I.compiled_in(Nat.cmp(i,S.rows(xs)),I.column(xs,i,1n),I.sign(I.column(xs,i,13n)),Nat.is_eq(B.masked(8n,flags,2n),0n),I.column(xs,i,4n),I.column(xs,i,5n),
        S.Good{P.record(S.replaced(xs,i,16n,I.stored(flags)),I.appended(ys,i))},S.Good{P.record(xs,ys)},
        S.binary(S.SignedLt32{},S.Exact{},S.within(ok,S.word(I.column(xs,i,13n))),S.word(0n)),
        S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(ok,S.word(flags)),S.word(2n)),S.word(0n)),
        P.update(I.raise(ok,xs,i,16n,flags),xs,ys,I.item(i)),I.negative(ok,I.column(xs,i,13n)),I.masked(ok,flags,2n),P.writes(xs,ys,i,flags))
