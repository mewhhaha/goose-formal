import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./GuardRowSearch.bend as L
import ./GuardRowMachine.bend as M

def T.execution(xs,n,k,f,r,a,s,i,ptr,data,header,m):
  M.execute(xs,n,L.At{ptr,data,header},k,f,r,a,s,i,m)
