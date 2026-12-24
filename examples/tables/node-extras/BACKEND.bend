import Base
import ./Bucket.bend as K
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./NodeExtraMachine.bend as N
import ./NodeExtraRun.bend as R
import ./NodeExtras.bend as X
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiled function returns the source's value and leaves its record,
# for every input that the entry condition admits.
def Target.execution(nodes,slots,direct,extras,count,id,record,data0,header0,data1,header1,data2,header2,data3,header3,m,allowed):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  +record = record
  +data0 = data0
  +header0 = header0
  +data1 = data1
  +header1 = header1
  +data2 = data2
  +header2 = header2
  +data3 = data3
  +header3 = header3
  +m = m
  +ok = P.given(nodes,slots,direct,extras,count,id,allowed)
  +goal = X.result(X.Hash{64n,K.first()},nodes,slots,direct,extras,count,S.bits64(id))
  +source = G.eval(C.tree(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{})
  +p : N.Place = N.Place{record,data0,header0,data1,header1,data2,header2,data3,header3}
  R.placed(Target.code(),N.code(),Target.inputs(nodes,slots,direct,extras,count,id,record,data0,header0,data1,header1,data2,header2,data3,header3),
    N.start(nodes,slots,direct,extras,count,S.bits64(id),p),8288n,m,G.eval(C.tree(),C.inputs(nodes,slots,direct,extras,count,id),S.Modulo{m}),{==},{==},{==},
    R.executes(63n,{==},X.Hash{64n,K.first()},{==},nodes,slots,direct,extras,count,S.bits64(id),p,m,
      C.tree(),C.inputs(nodes,slots,direct,extras,count,id),ok,
      Equal.trans(S.Value,source,Model.run(nodes,slots,direct,extras,count,id),goal,
        Equal.sym(S.Value,Model.run(nodes,slots,direct,extras,count,id),source,P.translation(nodes,slots,direct,extras,count,id)),
        L.node_extra_index(nodes,slots,direct,extras,count,id,ok))))
