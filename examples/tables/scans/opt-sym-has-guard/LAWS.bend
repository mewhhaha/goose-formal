import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RowMatch.bend as F
import ./RowChoice.bend as Ch

# Ignore negative keys. A matching guard needs a negative index_field.
def find(+x: Nat) -> F.Query:
  F.Find{0n,x,F.Negative{1n},F.Present{},S.Bit{False{}}}

def owner(xs: List<&2,List<&2,Nat>>, limit: Nat) -> S.Value:
  S.put(0n,S.table(xs),S.put(13n,S.word(limit),S.blank()))

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),v)

def skip(x: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,0n))

def direct() -> Bool:
  False{}

def signed() -> Bool:
  True{}

def end(xs: List<&2,List<&2,Nat>>, limit: Nat) -> Nat:
  limit

def answer(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat) -> S.Atom:
  +x = S.bits64(key)
  Ch.answer(skip(x),0n,limit,xs,find(x))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +limit: Nat
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,limit,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,limit,key) == Some{Ch.flag(answer(xs,limit,key))} : Maybe<&2,Bool>}
