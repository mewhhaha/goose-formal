import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./PagedEntry.bend as Y
import ./PagedLaws.bend as N
import ./PagedMap.bend as P
import ./Requires.bend as Req
import ./RootTables.bend as T
import ./Semantics.bend as S

def Allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +value: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(xs,ys,key,value),S.Exact{}) == S.bit(True{}) : S.Value}

# xs is the page directory and ys the pool of page slots. A key is a page
# number (its high bits) and a slot in that page (its low 10 bits).
# Storing a key opens its page if there is none, and reading the key back
# finds the stored source set. Y.Answer says that the run returns the record
# made of Y.directory and Y.pool, and that Y.lookup of the key in it is the
# value. It is named, because writing it out here makes Bend expand the
# 1024 slots of a new page.
law stored:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +key: Nat
  for +value: Nat
  for +none: S.Value
  for allowed: Allowed(xs,ys,key,value)
  Y.Answer(1024n,none,False{},xs,ys,B.low(64n,key),B.low(64n,value),M.run(xs,ys,key,value))

# Every other key keeps its answer, whether it had a value or not. The
# answer for a missing key is the widened fill element, -1. A key in a
# different page needs that page to lie inside the pool, apart from the
# written slot. Y.apart tests this and holds for a key in the same page.
law others:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +key: Nat
  for +value: Nat
  for +other: Nat
  for +none: S.Value
  for +fill: {N.blank(T.minus()) == none : S.Value}
  for allowed: Allowed(xs,ys,key,value)
  for distinct: {Nat.is_eq(B.low(64n,key),other) == False{} : Bool}
  for clear: {Y.apart(xs,ys,B.low(64n,key),other) == True{} : Bool}
  Y.Kept(1024n,none,False{},xs,ys,B.low(64n,key),B.low(64n,value),other,M.run(xs,ys,key,value))
