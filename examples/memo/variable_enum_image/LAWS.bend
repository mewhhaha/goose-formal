import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Model.bend as M
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as D
import ./ImageTypeDispatch.bend as U
import ./EnumImageSource.bend as Z

# Includes short-circuiting, propagated child changes and faults.
law image:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == Z.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

# Invalid signed keys return false without changing the table.
law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {X.outside(S.bits64(id),ys) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

law skipped:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for admitted: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for test: {Nat.is_eq(U.key(ys,S.bits64(id)),9n) == False{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

law forwarded:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for admitted: {X.outside(S.bits64(id),ys) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for test: {Nat.is_eq(U.key(ys,S.bits64(id)),9n) == True{} : Bool}
  {M.run(xs,ys,id) == X.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
