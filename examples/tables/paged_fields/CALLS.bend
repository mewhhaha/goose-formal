import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+guard: S.Value, +body: S.Value, ok: {guard == S.bit(True{}) : S.Value}) ->
  {S.choose(guard,body,S.Fault{}) == body : S.Value}:
  %Equal.sym(S.Value,guard,S.bit(True{}),ok) : {S.choose(_,body,S.Fault{}) == body : S.Value}
  {==}

def Safety.calls(d,p,k,ok):
  +d = d
  +p = p
  +k = k
  checked(G.eval(E.entry(),C.inputs(d,p,k),S.Exact{}),
    Model.callee0(S.table(d),S.table(p),S.word64(k)),ok)
