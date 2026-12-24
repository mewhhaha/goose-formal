import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./LengthRowSearch.bend as L
import ./LengthRowMachine.bend as M

def T.execution(xs,n,a,f,i,b,g,j,o,s,ptr,data,header,m):
  M.execute(xs,n,L.At{ptr,data,header},a,f,i,b,g,j,o,s,m)
