import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./RootLists.bend as L
import ./Wasm.bend as W
import ./Target.bend as Target

def Target.execution(rows,xs,ys,value,root,kind,record,p,q,r,m):
  +rows = rows
  +xs = xs
  +ys = ys
  L.adds(rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,S.bits64(value),S.bits64(root),S.bits64(kind),m)
