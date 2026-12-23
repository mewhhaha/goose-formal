import Base
import ./RelativeWasm.bend as W
import ./Target.bend as Target

def Target.execution(xs,ys,i,own,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +own = own
  +r = r
  +d = d
  +h = h
  +e = e
  +g = g
  +m = m
  W.execution(xs,ys,i,own,r,d,h,e,g,m)
