import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./FactRow.bend as Q
import ./FactRowTree.bend as X
import ./FactRowLaws.bend as P
import ./RowSlot.bend as R

# The record holds the fact rows (xs), the entries (ys), the slots (zs),
# the number of entries (n) and the overflow mark (o). Every law speaks
# about the whole record after the call. A read or write outside a table,
# a checked calculation that overflows and a probe that finds neither the
# symbol nor a free slot are all S.Fault. The entry condition rules them
# out, and Safety.total proves it.

# The record after any call.
law effect:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +o: Bool
  for +a: Nat
  for +f: Nat
  for +d: Nat
  {M.run(xs,ys,zs,n,o,a,f,d) == Q.result(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),S.Exact{}) : S.Value}

# Without slots the flags and calls go to the row of the symbol, and
# nothing else changes.
law direct:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +n: Nat
  for +o: Bool
  for +a: Nat
  for +f: Nat
  for +d: Nat
  {M.run(xs,ys,Nil{},n,o,a,f,d) == Q.direct(Q.Facts{xs,ys,Nil{},n,o},X.words(a,f,d),S.Exact{}) : S.Value}

# With slots the probe starts at Q.home and goes to the next slot, round
# the table, while a slot belongs to another symbol (P.passes). After j
# such collisions a free slot takes the symbol: the entry goes to row n
# and the count becomes n + 1. If the entries are full, only the overflow
# mark changes.
law inserted:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +o: Bool
  for +a: Nat
  for +f: Nat
  for +d: Nat
  for +j: Nat
  for ok: {P.reaches(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j) == True{} : Bool}
  for clear: {P.free(Q.Facts{xs,ys,zs,n,o},P.slot(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j)) == True{} : Bool}
  {M.run(xs,ys,zs,n,o,a,f,d) == Q.insert(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),P.slot(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j),S.Exact{}) : S.Value}

# After j collisions an entry of the symbol takes the flags and calls.
# The slots, the count and the overflow mark stay the same.
law joined:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +o: Bool
  for +a: Nat
  for +f: Nat
  for +d: Nat
  for +j: Nat
  for ok: {P.reaches(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j) == True{} : Bool}
  for own: {P.owned(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),P.slot(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j)) == True{} : Bool}
  {M.run(xs,ys,zs,n,o,a,f,d) == Q.hit(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),P.slot(Q.Facts{xs,ys,zs,n,o},X.words(a,f,d),j),S.Exact{}) : S.Value}

# The first entry of an empty storage goes to row 0, and its home slot
# holds 0.
law started:
  for +xs: List<&2,List<&2,Nat>>
  for +y: List<&2,Nat>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +o: Bool
  for +a: Nat
  for +f: Nat
  for +d: Nat
  for ok: {P.reaches(Q.Facts{xs,y <> ys,zs,0n,o},X.words(a,f,d),0n) == True{} : Bool}
  for clear: {P.free(Q.Facts{xs,y <> ys,zs,0n,o},P.slot(Q.Facts{xs,y <> ys,zs,0n,o},X.words(a,f,d),0n)) == True{} : Bool}
  {M.run(xs,y <> ys,zs,0n,o,a,f,d) ==
   Q.record(Q.Facts{xs,R.filled([S.bits64(a),S.bits32(f),S.bits32(d)],y,0n) <> ys,S.replaced(zs,P.slot(Q.Facts{xs,y <> ys,zs,0n,o},X.words(a,f,d),0n),0n,0n),1n,o}) : S.Value}
