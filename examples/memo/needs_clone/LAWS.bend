import Base
import ./Capture.bend as C
import ./CloneCases.bend as A
import ./CloneDepth.bend as L
import ./CloneRule.bend as R
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

law clone:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +depth: Nat
  {M.run(xs,ys,id,depth) == R.result(S.Exact{},xs,ys,S.bits64(id),S.bits64(depth)) : S.Value}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +depth: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id,depth) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

# A hit is authoritative even at depth 65 and even for a stale code.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +depth: Nat
  for +c: D.Class
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for hit: {R.lookup(ys,S.bits64(id)) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id,depth) == X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys}) : S.Value}

# On a root miss, publish to bits 18 and 19 of the last returned table.
law root:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: A.Miss(ys,S.bits64(id))
  {M.run(xs,ys,id,0n) == X.value(xs,A.publish(S.bits64(id),
    A.decision(R.plan(xs,ys),xs,S.bits64(id),0n,A.image(xs,ys,S.bits64(id))))) : S.Value}

# This invocation makes no clone-cache write at any nonzero signed
# depth. Image and recursive calls may still update the receiver.
law nested:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +depth: Nat
  for nonzero: {Nat.is_eq(S.bits64(depth),0n) == False{} : Bool}
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: A.Miss(ys,S.bits64(id))
  {M.run(xs,ys,id,depth) == X.value(xs,Bool.pick(X.Reply,L.cut(S.bits64(depth)),
    A.forced(A.image(xs,ys,S.bits64(id))),
    A.decision(R.plan(xs,ys),xs,S.bits64(id),S.bits64(depth),A.image(xs,ys,S.bits64(id))))) : S.Value}

# Depth 64 still descends after a false image query.
law limit:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: A.Miss(ys,S.bits64(id))
  {M.run(xs,ys,id,64n) == X.value(xs,
    A.decision(R.plan(xs,ys),xs,S.bits64(id),64n,A.image(xs,ys,S.bits64(id)))) : S.Value}

# At 65, both image answers yield true with exactly the image receiver.
law cutoff:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +b: Bool
  for +zs: List<&2,List<&2,Nat>>
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: A.Miss(ys,S.bits64(id))
  for reached: {X.run(S.Exact{},xs,ys,S.bits64(id)) == X.Flagged{b,zs} : X.Reply}
  {M.run(xs,ys,id,65n) == X.value(xs,X.Flagged{True{},zs}) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +depth: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id,depth),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id,depth) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
