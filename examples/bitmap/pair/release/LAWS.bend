import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S

law release:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +ks: List<&2,List<&2,Nat>>
  for +last: Nat
  for +k: Nat
  for +i: Nat
  for +x: Nat
  for +y: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,ks,last,k,i,x,y),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,ks,last,k,i,x,y) == S.Good{P.owner(P.edited(P.Clear{},xs,i,x),
    P.kept(Nat.is_eq(P.cell(P.edited(P.Clear{},xs,i,x),i),0n),P.plain(ks,k),P.edited(P.Clear{},ys,P.group(i),y),ys),
    S.Field{2n,S.Table{ks},S.Field{3n,S.Word{i},S.EmptyRecord{}}})} : S.Value}
