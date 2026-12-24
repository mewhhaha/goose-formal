import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./SlotAppend.bend as A
import ./LengthRow.bend as Q

def relation(+a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) -> Q.Relation:
  Q.Relation{S.bits64(a),S.bits64(f),i,S.bits64(b),S.bits64(g),j,o,s}

# A missing symbol, one array twice, a repeated relation and a full set
# leave the record as it was. An unordered relation is also repeated when
# the two arrays are stored the other way round. Any other relation goes
# to row n and the count becomes n + 1.
law add:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +a: Nat
  for +f: Nat
  for +i: Bool
  for +b: Nat
  for +g: Nat
  for +j: Bool
  for +o: Bool
  for +s: Bool
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,a,f,i,b,g,j,o,s) == Q.record(S.table(Q.after(xs,n,relation(a,f,i,b,g,j,o,s))),Q.size(xs,n,relation(a,f,i,b,g,j,o,s))) : S.Value}

# The active prefix then contains the relation, apart from its two slice
# marks, unless it is void, or the set holds 8 others.
law recorded:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +a: Nat
  for +f: Nat
  for +i: Bool
  for +b: Nat
  for +g: Nat
  for +j: Bool
  for +o: Bool
  for +s: Bool
  for named: {Q.lost(xs,n,relation(a,f,i,b,g,j,o,s)) == False{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) == S.bit(True{}) : S.Value}
  {Q.holds(M.run(xs,n,a,f,i,b,g,j,o,s),relation(a,f,i,b,g,j,o,s)) == True{} : Bool}

# No earlier relation of the active prefix is changed or lost.
law kept:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +a: Nat
  for +f: Nat
  for +i: Bool
  for +b: Nat
  for +g: Nat
  for +j: Bool
  for +o: Bool
  for +s: Bool
  for +k: Nat
  for below: {Nat.is_lt(k,n) == True{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) == S.bit(True{}) : S.Value}
  {Q.entry(M.run(xs,n,a,f,i,b,g,j,o,s),k) == Some{S.row_at(xs,k)} : Maybe<&2,List<&2,Nat>>}
