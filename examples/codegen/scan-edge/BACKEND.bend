import Base
import ./LAWS.bend as L
import ./ScanEdge.bend as E
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(edges,xs,cap,at,b,worker,symbol,record,data0,header0,data1,m):
  match worker:
    case True{}: E.same(False{},edges,xs,cap,at,b,L.tail(True{}),7n,S.bits64(symbol),m)
    case False{}: {==}
