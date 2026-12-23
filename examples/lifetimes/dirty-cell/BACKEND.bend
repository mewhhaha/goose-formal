import Base
import ./DirtyList.bend as I
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,off,ys,i,owner,cells,list,m):
  match off:
    case True{}: {==}
    case False{}:
      +xs = xs
      +ys = ys
      +i = i
      +ok = Nat.is_lt(i,S.rows(xs))
      I.compiled_on(Nat.cmp(i,S.rows(xs)),I.column(xs,i,1n),Nat.is_eq(I.column(xs,i,14n),0n),I.column(xs,i,4n),I.column(xs,i,5n),
        S.Good{P.record(S.replaced(xs,i,14n,1n),I.appended(ys,i))},S.Good{P.record(xs,ys)},
        S.invert(S.binary(S.Ne{},S.Exact{},S.within(ok,S.word(I.column(xs,i,14n))),S.word(0n))),
        P.update(S.set_row(xs,i,14n,1n),xs,ys,I.item(i)),I.boolean(ok,I.column(xs,i,14n)),P.writes(xs,ys,i))
