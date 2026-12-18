import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./KeySource.bend as Src
import ./KeyValue.bend as V

def L.key(data,rows,id,ok):
  V.exact(data,rows,id,ok)

def Safety.total(data,rows,id,ok):
  +data = data
  +rows = rows
  +id = id
  (V.result(data,rows,id),L.key(data,rows,id,ok))

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],0n,{==})

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(data,rows,id) == G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{}) : S.Value}:
  Src.agreement(data,rows,id)
