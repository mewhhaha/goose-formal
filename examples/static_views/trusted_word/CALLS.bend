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
  +pos = S.checked(P.safe(id,1n),i)
  +next = S.choose(b,P.look(S.Exact{},id,end,kinds,1n),S.Fault{})
  +env : G.Env = G.Bind{20n,next,base}
  +head = Q.captured(S.Exact{},data,rows,id,L.trusted(),U.frame(data,rows,id,end,kinds,kind,half))
  L.test(S.choose(a,L.check(kind,half,S.choose(a,head,S.Fault{})),S.Fault{}),
    L.dispatch(next,L.names(
      Q.guarded(data,rows,i,pos,L.inline_name(),env,d),
      Q.guarded(data,rows,i,pos,L.checkfree(),env,d),
      Q.guarded(data,rows,i,pos,L.trusted(),env,d),
      Q.guarded(data,rows,i,pos,L.deprecated(),env,d),
      Q.guarded(data,rows,i,pos,L.coro(),env,d))))

def verified(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, proof: U.Gates(data,rows,id,end,kinds)) ->
  {test(P.span(data,rows,id),P.ahead(id,end,kinds),P.later(data,rows,id),data,rows,id,end,kinds,kind,half) ==
   G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{}) : S.Value}:
  (first,look,_,last) = proof
  +a = P.span(data,rows,id)
  +b = P.ahead(id,end,kinds)
  +d = P.later(data,rows,id)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})
  +yes = S.bit(True{})
  %Equal.sym(S.Value,a,yes,first) :
    {test(_,b,d,data,rows,id,end,kinds,kind,half) == actual : S.Value}
  %Equal.sym(S.Value,b,yes,look) :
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
