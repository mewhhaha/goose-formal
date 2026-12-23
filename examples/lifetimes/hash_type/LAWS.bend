import Base
import ./Bits.bend as B
import ./Capture.bend as Q
import ./Goose.bend as G
import ./HashWords.bend as H
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# The word absorbed for a type identifier with no entry in the cache.
def marker() -> H.Item:
  H.Marker{B.expand([0n,0n,0n,0n,0n,0n,0n,0n,122n],64n)}

def missing(+i: Nat,+size: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,size)))

def entry(rows: List<&2,List<&2,Nat>>,i: Nat) -> H.Item:
  H.Cell{S.cell(S.row_at(rows,i),0n)}

# A valid identifier absorbs both halves of its cached hash, in order.
# Any other identifier absorbs one marker.
def hashed(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+h: H.State,+i: Nat) -> H.State:
  Bool.pick(H.State,missing(i,S.rows(first)),
    H.absorb(h,marker()),
    H.absorb(H.absorb(h,entry(first,i)),entry(second,i)))

law hash_type:
  for +first: List<&2,List<&2,Nat>>
  for +second: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +count: Nat
  for +i: Nat
  for allowed: {G.eval(Requires.entry(),Q.inputs(first,second,a,b,c,d,count,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(first,second,a,b,c,d,count,i) ==
    H.parent(hashed(first,second,H.Hash{a,b,c,d,count},i)) : S.Value}
