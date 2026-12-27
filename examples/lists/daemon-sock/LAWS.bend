import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Req
import ./Semantics.bend as S
import ./Signed.bend as Z

# An absent option yields the empty string. Otherwise the result
# borrows the selected payload, with or without the 14-byte prefix.
def answer(absent: Bool,trim: Bool,+bytes: List<&2,Nat>) -> S.Atom:
  match absent trim:
    case True{} _: S.View{0n,0n,Nil{}}
    case False{} False{}: S.View{0n,S.count(bytes),bytes}
    case False{} True{}: S.View{14n,Nat.sub(S.count(bytes),14n),bytes}

def result(+i: Nat,trim: Bool,rows: List<&2,List<&2,Nat>>) -> S.Atom:
  answer(Cmp.is_lt(Z.compare(i,0n)),trim,S.view_bytes(S.row_at(rows,i)))

law post:
  for +i: Nat
  for +trim: Bool
  for +rows: List<&2,List<&2,Nat>>
  for ok: {G.eval(Req.entry(),C.inputs(i,trim,rows),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(i,trim,rows) == S.Good{result(i,trim,rows)} : S.Value}
