import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RowMatch.bend as F
import ./RowChoice.bend as Ch

# Search from map_start to maps_len. A miss preserves the original symbol.
def find(+x: Nat) -> F.Query:
  F.Find{0n,x,F.Any{},F.Field{1n},S.Word{x}}

def owner(xs: List<&2,List<&2,Nat>>, limit: Nat) -> S.Value:
  S.put(6n,S.table(xs),S.put(14n,S.word(limit),S.blank()))

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),v)

def skip(x: Nat) -> Bool:
  False{}

def direct() -> Bool:
  True{}

def signed() -> Bool:
  True{}

def end(xs: List<&2,List<&2,Nat>>, limit: Nat) -> Nat:
  limit

def answer(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +base: Nat) -> S.Atom:
  +x = S.bits64(key)
  Ch.answer(skip(x),S.bits64(base),limit,xs,find(x))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +limit: Nat
  for +key: Nat
  for +base: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,limit,key,base),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,limit,key,base) == S.Good{answer(xs,limit,key,base)} : S.Value}
