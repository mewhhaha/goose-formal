import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DirtyList.bend as I
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Entry
import ./Semantics.bend as S

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, off: Bool) -> S.Atom:
  S.Field{1n,S.Table{xs},S.Field{143n,S.Bit{off},S.Field{249n,S.Table{ys},S.EmptyRecord{}}}}

def clear(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Nat.is_eq(B.masked(8n,I.column(xs,i,16n),2n),0n)

def flagged(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,16n,B.disjoin(8n,I.column(xs,i,16n),2n))

def listed(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  I.listed_in(Nat.is_eq(I.column(xs,i,1n),0n),I.sign(I.column(xs,i,13n)),clear(xs,i),Nat.is_eq(I.column(xs,i,5n),I.column(xs,i,4n)))

def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +off: Bool, +i: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.not(off),
    Bool.pick(S.Atom,listed(xs,i),record(flagged(xs,i),I.appended(ys,i),off),record(xs,ys,off)),record(xs,ys,off))

law life_mark_dirty_groot:
  for +xs: List<&2,List<&2,Nat>>
  for +off: Bool
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,off,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,off,ys,i) == S.Good{final(xs,ys,off,i)} : S.Value}
