import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LocationAppend.bend as O
import ./LocationCases.bend as X
import ./LocationCode.bend as L
import ./LocationKnown.bend as Kn
import ./LocationTree.bend as Source
import ./Target.bend as Target
import ./Wasm.bend as W

# Both sides give the same answer for every program, token and buffer.
def Target.execution(p0,p1,p2,p3,p4,ptr4,record,data0,header0,data1,header1,data2,header2,image0,image1,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +ptr4 = ptr4
  +image0 = image0
  +image1 = image1
  +m = m
  +p : X.Program = X.Holding{p0,p1,p2,record,data0,header0,data1,header1,data2,header2}
  +t = S.bits64(p3)
  Equal.trans(S.Value,
    W.observe(L.part(Target.code(),O.running(X.given(p,t,ptr4,p4,image0,image1),W.initial(O.out(ptr4,p4,Kn.capacity(p0)))),m,Nat.add(S.count(p0),11n))),
    X.answer(p,t,p4),G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4),S.Modulo{m}),
    X.compiled(p,t,ptr4,p4,image0,image1,m),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4),S.Modulo{m}),X.answer(p,t,p4),Source.source(p,t,p4,m)))
