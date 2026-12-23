import Base
import ./IslandCount.bend as I
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.set_contents(xs,ys,grown,killed,island,root,value,ok):
  I.closed(xs,ys,grown,killed,island,S.bits64(root),S.bits64(value),ok)

def Safety.total(xs,ys,grown,killed,island,root,value,ok):
  +xs = xs
  +ys = ys
  +g = grown
  +k = killed
  +e = island
  +i = root
  +v = value
  (L.final(xs,ys,g,k,e,i,v),L.set_contents(xs,ys,g,k,e,i,v,ok))

def Safety.satisfiable():
  ([[0n,0n]],([[0n,0n]],(0n,(0n,(0n,(0n,(1n,{==})))))))
