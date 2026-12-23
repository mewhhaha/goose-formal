import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./SlotAppend.bend as A

# A negative key, a full set and a repeated key leave the record as it
# was. Any other key goes to row n and the count becomes n + 1.
law add:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,key) == A.record(S.table(A.after(xs,n,S.bits64(key))),A.size(xs,n,S.bits64(key))) : S.Value}

# Below the limit of 32, the active prefix then contains the key.
law recorded:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +key: Nat
  for valid: {A.negative(S.bits64(key)) == False{} : Bool}
  for space: {A.full(n) == False{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {A.holds(M.run(xs,n,key),S.bits64(key)) == True{} : Bool}

# No earlier entry of the active prefix is changed or lost.
law kept:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +key: Nat
  for +i: Nat
  for below: {Nat.is_lt(i,n) == True{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {A.entry(M.run(xs,n,key),i) == Some{S.row_at(xs,i)} : Maybe<&2,List<&2,Nat>>}
