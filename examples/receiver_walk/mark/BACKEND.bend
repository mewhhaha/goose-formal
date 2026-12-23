import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(ys,i,record,data,header,m):
  +ys = ys
  +i = i
  +m = m
  +a = Nat.cmp(i,S.rows(ys))
  +done : S.Value = S.Good{K.answer(ys,i)}
  +goose = G.eval(C.tree(),C.inputs(ys,i),S.Modulo{m})
  Equal.trans(S.Value,Q.load(1n,a,Q.load(1n,a,done)),S.within(Cmp.is_lt(a),done),goose,K.loaded(a,done),
    Equal.sym(S.Value,goose,S.within(Cmp.is_lt(a),done),K.marked(ys,i,S.Modulo{m})))
