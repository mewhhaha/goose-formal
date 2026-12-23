import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./SlotAppend.bend as A
import ./GuardRow.bend as Q

def guard(+k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) -> Q.Guard:
  Q.Guard{S.bits64(k),S.bits64(f),r,S.bits64(a),S.bits64(s),i}

# A negative index, an array that is neither a symbol nor the constant
# marker, a full set and a repeated guard leave the record as it was. Any
# other guard goes to row n and the count becomes n + 1.
law add:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +k: Nat
  for +f: Nat
  for +r: Bool
  for +a: Nat
  for +s: Nat
  for +i: Bool
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,k,f,r,a,s,i) == Q.record(S.table(Q.after(xs,n,guard(k,f,r,a,s,i))),Q.size(xs,n,guard(k,f,r,a,s,i))) : S.Value}

# Below the limit of 32, the active prefix then contains a guard with the same
# index and array.
law recorded:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +k: Nat
  for +f: Nat
  for +r: Bool
  for +a: Nat
  for +s: Nat
  for +i: Bool
  for named: {Q.absent(guard(k,f,r,a,s,i),n) == False{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Q.holds(M.run(xs,n,k,f,r,a,s,i),guard(k,f,r,a,s,i)) == True{} : Bool}

# No earlier guard of the active prefix is changed or lost.
law kept:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +k: Nat
  for +f: Nat
  for +r: Bool
  for +a: Nat
  for +s: Nat
  for +i: Bool
  for +j: Nat
  for below: {Nat.is_lt(j,n) == True{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Q.entry(M.run(xs,n,k,f,r,a,s,i),j) == Some{S.row_at(xs,j)} : Maybe<&2,List<&2,Nat>>}
