import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model
import ./MaskWrite.bend as M
import ./Narrowing.bend as N
import ./LAWS.bend as L
import ./Write.bend as W
import ./Endian.bend as E
import ./Safety.bend as Safety
import ./Token.bend as T

def accept(+flag: Bool, +x: Nat, ok: T.Active(S.bit(flag))) ->
  {S.within(flag,S.word(x)) == S.word(x) : S.Value}:
  match flag:
    case True{}:
      {==}
    case False{}:
      match ok:

def cast(+x: Nat, ok: {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}) ->
  {S.cast32(S.Exact{},S.word(x)) == S.word(B.low(32n,x)) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(x)),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),N.signed32(x)) :
    {S.within(_,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}
  accept(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),B.low(32n,x),
    T.yes(S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)),ok))

def L.append_bytes(xs,x,ok):
  +xs = xs
  +x = x
  +lo = B.low(32n,x)
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(x)),S.word(lo),cast(x,ok)) :
    {M.returned(M.block(S.buffer(xs),_,S.Exact{})) == W.written(W.Four{},True{},xs,lo) : S.Value}
  %Equal.sym(S.Value,M.source(False{},xs,lo,S.Exact{}),W.written(W.Four{},True{},xs,lo),
    M.correct(False{},xs,lo)) :
    {M.returned(_) == W.written(W.Four{},True{},xs,lo) : S.Value}
  {==}

def L.read_back(xs,x,ok):
  +xs = xs
  +x = x
  +lo = B.low(32n,x)
  %Equal.sym(S.Value,Model.run(xs,x),W.written(W.Four{},True{},xs,lo),L.append_bytes(xs,x,ok)) :
    {W.readback(W.Four{},True{},S.count(xs),_) == S.Good{E.answer(True{},lo)} : S.Value}
  %W.reduced(32n,x) :
    {W.readback(W.Four{},True{},S.count(xs),W.written(W.Four{},True{},xs,lo)) == S.Good{E.answer(True{},_)} : S.Value}
  W.roundtrip(W.Four{},True{},xs,lo)

def Safety.total(xs,x,ok):
  +xs = xs
  +x = x
  (S.Buffer{xs,W.digits(W.Four{},B.low(32n,x))},L.append_bytes(xs,x,ok))

def Safety.satisfiable():
  ([],(0n,{==}))
