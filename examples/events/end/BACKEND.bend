import Base
import ./Target.bend as Target

# The whole body runs along its plan, one part of the record at a time.
def Target.execution(events,on,code,labels,record,data0,header0,data2,header2,data3,header3,m):
  match on labels:
    case True{} Nil{}: {==}
    case False{} Nil{}: {==}
    case True{} h <> t: {==}
    case False{} h <> t: {==}
