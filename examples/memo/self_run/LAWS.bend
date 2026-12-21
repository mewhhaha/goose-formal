import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M
import ./ImageTypeRule.bend as X
import ./RunRule.bend as R
import ./SizeClass.bend as D

# Includes faults and all writes by the selected callee.
law run:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

law negative:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for out: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

# A nonnegative out-of-range key faults on the caller's first load.
law missing:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for live: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}
  for out: {Nat.is_lt(S.bits64(id),S.rows(ys)) == False{} : Bool}
  {M.run(xs,ys,id) == S.Fault{} : S.Value}

law skipped:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for live: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for other: {Bool.or(Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),0n),5n),
                      Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),9n),3n)) == True{} : Bool}
  {M.run(xs,ys,id) == X.value(xs,X.Flagged{False{},ys}) : S.Value}

# GROW forwards the unaltered element and returns the callee's entire
# result, including its updated receiver.
law forwarded:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for live: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for array: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),0n),5n) == False{} : Bool}
  for grow: {Nat.is_ne(S.cell(S.row_at(ys,S.bits64(id)),9n),3n) == False{} : Bool}
  {M.run(xs,ys,id) == M.callee0(S.Good{D.record(xs,ys)},S.word(S.cell(S.row_at(ys,S.bits64(id)),1n))) : S.Value}

law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))
