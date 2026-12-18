import Base
import ./ClassInvariant.bend as H
import ./SizeFresh.bend as V
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeSource.bend as A

# Includes faults. The rule specifies all writes, hits, and child calls.
law classifies:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == D.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}

# Every admitted input produces one of the three classes and a type table.
law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  (&c:D.Class -> (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{D.size(c)},D.record(xs,zs)}} : S.Value}))

# A matching tag with a nonzero class code wins even when the value is stale.
# The receiver remains unchanged and no graph premise is required.
law cached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +c: D.Class
  for sign: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == False{} : Bool}
  for valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool}
  for hit: {D.lookup(ys,S.bits64(id)) == Some{c} : Maybe<&2,D.Class>}
  {M.run(xs,ys,id) == D.value(xs,D.Sized{c,ys}) : S.Value}

# Inspect the length or any cell outside memo columns 24 and 25.
law preserves:
  for +q: F.Probe
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for stable: {F.stable(q) == True{} : Bool}
  A.observed(q,F.read(q,ys),M.run(xs,ys,id))

# The extra hypothesis only applies to this law. A hit can bypass
# children, so validity ranges over the entire incoming type table.
# After this query the result is fresh, the receiver is ready for
# another query and an immediate retry returns exactly the same pair.
law fresh:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  for valid: H.Valid(xs,ys)
  (&zs:List<&2,List<&2,Nat>> ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    H.Valid(xs,zs) &
    {G.eval(Q.entry(),C.inputs(xs,zs,id),S.Exact{}) == S.bit(True{}) : S.Value} &
    {M.run(xs,zs,id) == M.run(xs,ys,id) : S.Value})
