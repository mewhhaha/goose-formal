import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def parts(+prefix: List<&2,Nat>,+kind: Nat,+id: Nat,+zero: Bool) -> P.Parts:
  +p6 : P.Parts = P.PlainName{prefix,id,P.ClosingCall{L.data()}}
  +p5 : P.Parts = P.PlainCalled{L.type_name(),kind,P.PlainBytes{L.close_cast(),P.PlainBytes{L.pinned(),p6}}}
  +p4 : P.Parts = P.PlainName{prefix,id,P.PlainBytes{L.open_cast(),p5}}
  +p3 : P.Parts = P.PlainEither{zero,[49n],[48n],P.PlainBytes{L.define(),p4}}
  +p2 : P.Parts = P.PlainCalled{L.type_name(),kind,P.PlainBytes{L.comma(),p3}}
  P.PlainBytes{L.declare(),P.PlainName{prefix,id,P.PlainBytes{L.begins(),p2}}}

def L.emit(xs,type_id,prefix,id,zero):
  +kind = B.low(64n,type_id)
  +number = B.low(64n,id)
  +t = P.masked(64n,type_id)
  +n = P.masked(64n,id)
  P.appended(parts(prefix,kind,number,zero),xs,Nil{},(n,(t,(n,(t,(n,Unit{}))))))

def Safety.total(xs,type_id,prefix,id,zero):
  +xs = xs
  +type_id = type_id
  +prefix = prefix
  +id = id
  +zero = zero
  (S.Buffer{xs,L.fixed(prefix,B.low(64n,type_id),B.low(64n,id),zero)},L.emit(xs,type_id,prefix,id,zero))
