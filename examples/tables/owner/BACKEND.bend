import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Owner.bend as O
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./Target.bend as Target

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  +row = S.row_at(xs,id)
  +wasm = Laws.wasm()
  O.compiled(O.rejected(wasm,id),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,size)),
    T.helper_checks(Target.code()),Nat.cmp(id,size),Nat.sub(T.checks(Target.code()),1n),
    wasm,S.cell(row,0n),S.cell(row,9n),S.cell(row,2n),Q.Finish{},S.Modulo{m})
