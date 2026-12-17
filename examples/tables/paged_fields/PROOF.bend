import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Paged.bend as P
import ./Refine.bend as R
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.forwarding(d,p,k):
  {==}

def L.lookup(d,p,k):
  +d = d
  +p = p
  +k = k
  Equal.trans(S.Value,Model.run(d,p,k),Model.callee0(S.table(d),S.table(p),S.word64(k)),
    P.lookup(d,p,S.bits64(k),S.Exact{}),L.forwarding(d,p,k),P.resolves(d,p,S.bits64(k),S.Exact{}))

def L.domain(d,p,k):
  +d = d
  +p = p
  +k = k
  %Equal.sym(S.Value,Model.run(d,p,k),P.lookup(d,p,S.bits64(k),S.Exact{}),L.lookup(d,p,k)) :
    {P.returns(_) == P.accepts(G.eval(E.entry(),C.inputs(d,p,k),S.Exact{})) : Bool}
  P.exact(d,p,S.bits64(k))

def Safety.total(d,p,k,ok):
  +d = d
  +p = p
  +k = k
  R.value_result(Model.run(d,p,k),P.admitted(Model.run(d,p,k),
    G.eval(E.entry(),C.inputs(d,p,k),S.Exact{}),L.domain(d,p,k),ok))

# The witness reaches the second slice with a nonzero offset and slot.
def Safety.satisfiable():
  ([[1n]],[[9n],[8n],[7n]],1n,{==})
