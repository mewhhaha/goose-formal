import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./NameExecution.bend as X

def Target.execution(data,rows,i,j,record,p,h,token,header,m):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +record = record
  +p = p
  +h = h
  +token = token
  +header = header
  +m = m
  X.specialize(Target.inputs(data,rows,i,j,record,p,h,token,header),m,X.Input{data,rows,i,j,record,p,h,token,header,m,W.Unknown{},W.BaseLocals{}},
    {==},{==},G.eval(C.tree(),C.inputs(data,rows,i,j),S.Modulo{m}),User.exact(S.Modulo{m},data,rows,i,j))
