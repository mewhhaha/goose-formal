import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./RowMatch.bend as F
import ./RowReverse.bend as Rev

# The latest binding matching both slot and ordinal supplies the destination.
def find(+x: Nat, y: Nat) -> F.Query:
  F.Find{0n,x,F.Equals{1n,y},F.Field{2n},S.Limit{True{},0n}}

def owner(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(15n,S.table(xs),S.blank())

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),v)

def ordinal(e: G.Env) -> S.Value:
  G.lookup(e,2n)

def answer(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ordinal: Nat) -> S.Atom:
  Rev.answer(S.rows(xs),xs,find(S.bits64(key),S.bits64(ordinal)))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +ordinal: Nat
  {M.run(xs,key,ordinal) == S.Good{answer(xs,key,ordinal)} : S.Value}
