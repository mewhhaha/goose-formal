import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def parts(+prefix: List<&2,Nat>, +x: Nat, +params: List<&2,Nat>, +args: List<&2,Nat>) -> P.Parts:
  +id = B.low(64n,x)
  P.PlainBytes{L.define(),P.PlainName{prefix,id,P.PlainBytes{params,P.PlainBytes{[32n],P.PlainBytes{prefix,
    P.PlainName{L.value(),id,P.PlainBytes{args,P.ClosingCall{[10n]}}}}}}}}

def L.emit(xs,prefix,id,params,args):
  +id = id
  P.appended(parts(prefix,id,params,args),xs,Nil{},(P.masked(64n,id),(P.masked(64n,id),Unit{})))

def Safety.total(xs,prefix,id,params,args):
  +xs = xs
  +prefix = prefix
  +id = id
  +params = params
  +args = args
  (S.Buffer{xs,P.text(parts(prefix,id,params,args))},L.emit(xs,prefix,id,params,args))
