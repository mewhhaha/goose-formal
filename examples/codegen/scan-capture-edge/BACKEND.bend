import Base
import ./LAWS.bend as L
import ./ScanEdge.bend as E
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(edges,xs,cap,at,b,worker,node,target,record,data0,header0,data1,m):
  match worker:
    case True{}: E.same(True{},edges,xs,cap,at,b,L.tail(True{},node),12n,S.bits64(target),m)
    case False{}: {==}
