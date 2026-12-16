import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Model.bend as Model

def inserted(+rows: List<&2,List<&2,Nat>>, params: Nat, ty: Nat) -> S.Atom:
  S.Pair{S.Word{S.sum(64n,params,S.rows(rows))},S.Table{S.extend_cells(rows,[S.Scalar{S.bits64(ty)}])}}

law append_local:
  for +rows: List<&2,List<&2,Nat>>
  for +params: Nat
  for +ty: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(rows,params,ty),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(rows,params,ty) == S.Good{inserted(rows,params,ty)} : S.Value}
