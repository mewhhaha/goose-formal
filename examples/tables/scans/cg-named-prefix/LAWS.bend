import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./RowMatch.bend as F
import ./RowReverse.bend as Rev

# The latest binding with this symbol and a nonnegative prefix wins.
def find(+x: Nat, y: Nat) -> F.Query:
  F.Find{3n,x,F.Nonnegative{4n},F.Field{4n},S.Limit{True{},0n}}

def owner(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(15n,S.table(xs),S.blank())

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),v)

def ordinal(e: G.Env) -> S.Value:
  S.word(0n)

def answer(+xs: List<&2,List<&2,Nat>>, +key: Nat) -> S.Atom:
  Rev.answer(S.rows(xs),xs,find(S.bits64(key),0n))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  {M.run(xs,key) == S.Good{answer(xs,key)} : S.Value}
