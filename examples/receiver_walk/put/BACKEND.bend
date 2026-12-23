import Base
import ./MarkRow.bend as K
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(ys,i,v,record,data,header,m):
  +ys = ys
  +i = i
  +v = v
  +a = Nat.cmp(i,S.rows(ys))
  +zs = S.replaced(ys,i,1n,v)
  +done = S.within(Cmp.is_lt(a),S.Good{K.owner(zs)})
  Equal.trans(S.Value,S.put(1n,Q.load(1n,a,S.table(zs)),S.blank()),done,K.store(ys,i,v),K.restored(a,zs),
    Equal.sym(S.Value,K.store(ys,i,v),done,K.written(ys,i,v)))
