import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Requires.bend as Requires

def name(symbols: List<&2,List<&2,Nat>>, sym: Nat) -> Nat:
  S.cell(S.row_at(symbols,sym),0n)

def ident(token: Nat, sym: Nat) -> List<&2,S.Cell>:
  +token = token
  N.variable(token,sym,S.Scalar{1n},token)

def member(field: Nat, id: Nat) -> List<&2,S.Cell>:
  +none : S.Cell = S.Ones{32n}
  N.fields(21n,field,0n,N.low(id),none,none,none,none)

# The symbol supplies the identifier's token. The member follows it,
# points back to it, and supplies the returned index.
def answer(+xs: List<&2,List<&2,Nat>>, token: Nat, sym: Nat, field: Nat) -> S.Atom:
  +id = S.rows(xs)
  ys = S.extend_cells(xs,ident(token,sym))
  S.Pair{S.Word{1n+id},S.Table{S.extend_cells(ys,member(field,id))}}

law frame_field:
  for +xs: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +tok: Nat
  for +sym: Nat
  for +field: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,symbols,tok,sym,field),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,symbols,tok,sym,field) == S.Good{answer(xs,name(symbols,sym),sym,field)} : S.Value}
