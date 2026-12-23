import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./OrderedLink.bend as O
import ./Safety.bend as Safety
import ./TypeLinkResult.bend as R

def L.type_link(buckets,links,id,allowed):
  R.linked(buckets,links,B.low(64n,id),allowed)

def Safety.total(buckets,links,id,allowed):
  +buckets = buckets
  +links = links
  +i = B.low(64n,id)
  (O.linked(buckets,links,i),R.linked(buckets,links,i,allowed))

def Safety.satisfiable():
  ([[0n,0n]],([[0n,0n],[0n,0n]],(1n,{==})))
