import Base
import ./Capture.bend as C
import ./CloneCases.bend as A
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./PrefixCases.bend as B
import ./PrefixRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

law frame:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

# A matching nonzero code wins, and nothing is written.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +c: D.Class
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for hit: {R.lookup(ys,S.bits64(id)) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys}) : S.Value}

# A miss always publishes its answer to bits 14 and 15 of the last table.
law missed:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: {R.lookup(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id) == X.value(xs,B.body(xs,ys,S.bits64(id),B.fields(R.plan(xs,ys),xs))) : S.Value}

# Only a type of size class two can have a variable prefix.
law small:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +c: D.Class
  for +zs: List<&2,List<&2,Nat>>
  for inside: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for valid: A.Valid(ys,S.bits64(id))
  for miss: {R.lookup(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>}
  for sized: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Sized{c,zs} : D.Reply}
  for below: {Nat.is_eq(D.size(c),2n) == False{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,R.commit(S.bits64(id),X.Flagged{False{},zs})) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
