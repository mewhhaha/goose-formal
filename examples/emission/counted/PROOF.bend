import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as P
import ./Positive.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Width.bend as X

def normalized(+k: Nat, +n: Nat) -> {B.low(k,B.low(k,n)) == B.low(k,n) : Nat}:
  B.recover(k,B.low(k,n),B.low_fits(k,n))

def measured(+n: Nat) ->
  {Model.callee2(S.word64(S.bits64(n))) == S.word(L.width(n)) : S.Value}:
  %Equal.sym(Nat,S.bits64(S.bits64(n)),S.bits64(n),normalized(64n,n)) :
    {Model.callee2(S.word(_)) == S.word(L.width(n)) : S.Value}
  X.unsigned_correct(n)

def write(xs: List<&2,Nat>, kind: Nat, count: Nat, len: S.Value) -> S.Value:
  S.chain(Model.callee0(S.buffer(xs),S.word64(kind)),+a =>
    S.chain(Model.callee1(a,S.apply(~S.narrow,S.word(64n),len)),+b =>
      S.chain(Model.callee1(b,S.word64(S.bits64(count))),+out => out)))

def emitted(+xs: List<&2,Nat>, +kind: Nat, +count: Nat, +len: Nat) ->
  {write(xs,kind,count,S.word(len)) == S.Good{S.Buffer{xs,L.bytes(kind,count,len)}} : S.Value}:
  +tag = S.bits64(kind)
  +value = S.bits64(count)
  +format : P.Format = P.Then{P.Byte{tag},P.Then{P.Unsigned{len},P.Return{P.Unsigned{value}}}}
  %normalized(64n,count) :
    {write(xs,kind,count,S.word(len)) ==
     S.Good{S.Buffer{xs,B.low(8n,tag) <> S.concat(P.unsigned(len),D.encode(10n,_))}} : S.Value}
  P.correct(format,xs,Nil{})

def checked(+count: Nat, +payload: Nat, allowed: {L.permitted(payload) == S.bit(True{}) : S.Value}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word64(payload),Model.callee2(S.word64(S.bits64(count)))) ==
   S.word(L.length(count,payload)) : S.Value}:
  +a = S.bits64(payload)
  +b = L.width(count)
  +n = L.length(count,payload)
  %Equal.sym(S.Value,Model.callee2(S.word64(S.bits64(count))),S.word(b),measured(count)) :
    {S.calculate(S.Plus{},False{},S.Exact{},S.word(a),_) == S.word(n) : S.Value}
  Q.limited(32n,31n,63n,a,b,10n,{==},D.size(10n,S.bits64(count)),allowed)

def L.emit(xs,kind,count,payload,allowed):
  +xs = xs
  +kind = kind
  +count = count
  +payload = payload
  +len = L.length(count,payload)
  +sum = S.calculate(S.Plus{},False{},S.Exact{},S.word64(payload),Model.callee2(S.word64(S.bits64(count))))
  %Equal.sym(S.Value,sum,S.word(len),checked(count,payload,allowed)) :
    {write(xs,kind,count,_) == S.Good{S.Buffer{xs,L.bytes(kind,count,len)}} : S.Value}
  emitted(xs,kind,count,len)

def Safety.total(xs,kind,count,payload,allowed):
  +xs = xs
  +kind = kind
  +count = count
  +payload = payload
  (S.Buffer{xs,L.bytes(kind,count,L.length(count,payload))},L.emit(xs,kind,count,payload,allowed))

def Safety.satisfiable():
  (Nil{},(0n,(0n,(0n,{==}))))
