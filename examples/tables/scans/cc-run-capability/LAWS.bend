import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RowMatch.bend as F
import ./RowChoice.bend as Ch

# Find the first channel at this address with a nonnegative run capability.
def find(+x: Nat) -> F.Query:
  F.Find{1n,x,F.Nonnegative{2n},F.Field{2n},S.Limit{True{},0n}}

def owner(xs: List<&2,List<&2,Nat>>, limit: Nat) -> S.Value:
  S.put(23n,S.table(xs),S.blank())

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),v)

def skip(x: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,0n))

def direct() -> Bool:
  False{}

def signed() -> Bool:
  False{}

def end(xs: List<&2,List<&2,Nat>>, limit: Nat) -> Nat:
  S.rows(xs)

def answer(+xs: List<&2,List<&2,Nat>>, +key: Nat) -> S.Atom:
  +x = S.bits64(key)
  Ch.answer(skip(x),0n,S.rows(xs),xs,find(x))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,key) == S.Good{answer(xs,key)} : S.Value}
