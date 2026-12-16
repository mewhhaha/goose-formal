import Base
import ./Safety.bend as Safety
import ./PROOF.bend as User
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Requires.bend as Requires

def Safety.calls(data,rows,id,kind,half,text,allowed):
  +data = data
  +rows = rows
  +id = id
  +kind = kind
  +half = half
  +text = text
  +args = C.inputs(data,rows,id,kind,half,text)
  +value = G.eval(C.body2(),User.frame(data,rows,id,kind,half,text),S.Exact{})
  %Equal.sym(S.Value,G.eval(Requires.entry(),args,S.Exact{}),S.bit(True{}),allowed) :
    {L.check(kind,half,S.choose(_,value,S.Fault{})) == L.check(kind,half,value) : S.Value}
  {==}
