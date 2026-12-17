import Base
import ./Safety.bend as Safety
import ./PROOF.bend as U
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Goose.bend as G
import ./ParserBounds.bend as P
import ./ParserLiteral.bend as Q

def test(+a: S.Value, +b: S.Value, +d: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  +base = C.inputs(data,rows,id,end,kinds,kind,half)
  +i = P.offset(id,1n)
  L.test(L.current(kind,half),S.choose(a,P.look(S.Exact{},id,end,kinds,1n),S.Fault{}),
    Q.guarded(data,rows,i,S.checked(P.safe(id,1n),i),L.keyword(),base,b),
    S.choose(d,P.look(S.Exact{},id,end,kinds,2n),S.Fault{}))

def verified(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, proof: U.Gates(data,rows,id,end,kinds)) ->
  {test(P.ahead(id,end,kinds),P.later(data,rows,id),P.reach(id,end,kinds,2n),data,rows,id,end,kinds,kind,half) ==
   G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}) : S.Value}:
  (first,_,span,last) = proof
  +a = P.ahead(id,end,kinds)
  +b = P.later(data,rows,id)
  +d = P.reach(id,end,kinds,2n)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})
  +yes = S.bit(True{})
  %Equal.sym(S.Value,a,yes,first) :
    {test(_,b,d,data,rows,id,end,kinds,kind,half) == actual : S.Value}
  %Equal.sym(S.Value,b,yes,span) :
    {test(yes,_,d,data,rows,id,end,kinds,kind,half) == actual : S.Value}
  %Equal.sym(S.Value,d,yes,last) :
    {test(yes,yes,_,data,rows,id,end,kinds,kind,half) == actual : S.Value}
  {==}

def Safety.calls(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  verified(data,rows,id,end,kinds,kind,half,U.gates(data,rows,id,end,kinds,allowed))
