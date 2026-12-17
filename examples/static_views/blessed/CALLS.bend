import Base
import ./Safety.bend as Safety
import ./PROOF.bend as U
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Requires.bend as R

def guarded(+ok: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  U.any(S.Exact{},
    S.choose(ok,U.captured(S.Exact{},data,rows,id,L.physics()),S.Fault{}),
    S.choose(ok,U.captured(S.Exact{},data,rows,id,L.gfx()),S.Fault{}),
    S.choose(ok,U.captured(S.Exact{},data,rows,id,L.audio()),S.Fault{}),
    S.choose(ok,U.captured(S.Exact{},data,rows,id,L.ui()),S.Fault{}))

def Safety.calls(data,rows,id,allowed):
  +data = data
  +rows = rows
  +id = id
  +args = C.inputs(data,rows,id)
  +ok = G.eval(R.entry(),args,S.Exact{})
  %Equal.sym(S.Value,ok,S.bit(True{}),allowed) :
    {guarded(_,data,rows,id) == G.eval(C.tree(),args,S.Exact{}) : S.Value}
  {==}
