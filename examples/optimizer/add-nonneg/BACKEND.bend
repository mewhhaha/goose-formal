import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./SlotMachine.bend as M

def T.execution(xs,n,key,r,p,h,m):
  M.execute(xs,n,key,r,p,h,m)
