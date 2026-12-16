import Base
import ./Safety.bend as Safety
import ./PROOF.bend as U
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def guarded(+a: S.Value, +look: S.Value, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  +raw = G.eval(C.body4(),U.frame(look,data,rows,id,end,kinds,kind,half),S.Exact{})
  L.ready(S.choose(a,L.check(kind,half,S.choose(a,raw,S.Fault{})),S.Fault{}),look)

def Safety.calls(data,rows,id,end,kinds,kind,half,allowed):
  +data = data
  +rows = rows
  +id = id
  +end = end
  +kinds = kinds
  +kind = kind
  +half = half
  +allowed = allowed
  +a = U.span(data,rows,id)
  +b = U.ahead(id,end,kinds)
  +yes = U.first(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),Nat.is_lt(id,S.rows(rows)),
    S.row_at(rows,id),S.count(data),b,allowed)
  +look = L.look(S.Exact{},id,end,kinds)
  +actual = G.eval(C.tree(),C.inputs(data,rows,id,end,kinds,kind,half),S.Exact{})
  %Equal.sym(S.Value,a,S.bit(True{}),yes) :
    {guarded(_,S.choose(b,look,S.Fault{}),data,rows,id,end,kinds,kind,half) == actual : S.Value}
  %Equal.sym(S.Value,b,S.bit(True{}),U.right(a,b,yes,allowed)) :
    {guarded(S.bit(True{}),S.choose(_,look,S.Fault{}),data,rows,id,end,kinds,kind,half) == actual : S.Value}
  {==}
