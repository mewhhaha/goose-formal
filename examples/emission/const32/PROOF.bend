import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./SignedThreshold.bend as H
import ./Sleb.bend as T
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Immediate.bend as I
import ./Safety.bend as Safety

# Keep the wrapped operand abstract while checking the two branches.
# Otherwise reducing the callee can duplicate the entire 32-bit cast.
def branch(+xs: List<&2,Nat>,+v: S.Value,lower: S.Value) -> S.Value:
  +guard = S.binary(S.And{},S.Exact{},lower,S.binary(S.SignedLt32{},S.Exact{},v,S.word(64n)))
  +b = S.apply(~S.checked_narrow,S.word(8n),S.binary(S.BitAnd{32n},S.Exact{},v,S.word(127n)))
  S.choose(guard,I.done(Model.callee0(S.buffer(xs),S.word(65n),b)),
    I.done(Model.callee1(S.buffer(xs),S.word(65n),S.widen32(v))))

def lower(i: Nat) -> S.Value:
  S.bit(Bool.not(B.signed_below(B.digits(32n,i),B.zeros(6n,B.ones(26n)),False{})))

def wrapped(+xs: List<&2,Nat>,+x: Nat) ->
  {Model.run(xs,x) == branch(xs,S.word(B.low(32n,x)),lower(B.low(32n,x))) : S.Value}:
  {==}

def reduced(+xs: List<&2,Nat>,+x: Nat) ->
  {branch(xs,S.word(B.low(32n,x)),lower(B.low(32n,x))) == K.branch32(xs,B.low(32n,x)) : S.Value}:
  +i = B.low(32n,x)
  %Equal.sym(Bool,Bool.not(B.signed_below(B.digits(32n,i),B.zeros(6n,B.ones(26n)),False{})),
    S.lower_bound(6n,B.extend(31n,32n,i)),H.lower32(x)) :
    {branch(xs,S.word(i),S.bit(_)) == K.branch32(xs,i) : S.Value}
  {==}

def opened(+xs: List<&2,Nat>,+x: Nat) ->
  {Model.run(xs,x) == K.branch32(xs,B.low(32n,x)) : S.Value}:
  +i = B.low(32n,x)
  Equal.trans(S.Value,Model.run(xs,x),branch(xs,S.word(i),lower(i)),K.branch32(xs,i),
    wrapped(xs,x),reduced(xs,x))

def L.emit(xs,x):
  +x = x
  +xs = xs
  Equal.trans(S.Value,Model.run(xs,x),K.branch32(xs,B.low(32n,x)),
    S.Good{S.Buffer{xs,65n <> K.bytes(K.wide(x))}},opened(xs,x),K.emit32(xs,x))

def L.instruction(xs,x):
  +x = x
  +xs = xs
  %K.canonical32(x) :
    {Model.run(xs,x) == S.Good{S.Buffer{xs,65n <> _}} : S.Value}
  L.emit(xs,x)

def L.read_back(xs,x):
  +x = x
  +xs = xs
  +v = K.wide(x)
  %Equal.sym(S.Value,Model.run(xs,x),S.Good{S.Buffer{xs,65n <> T.bytes(v)}},L.instruction(xs,x)) :
    {T.read64(L.immediate(_)) == Some{v} : Maybe<&2,Nat>}
  %K.preserved(31n,32n,x) : {T.read64(T.bytes(v)) == Some{_} : Maybe<&2,Nat>}
  T.read_back(v)

def Safety.total(xs,x):
  +xs = xs
  +x = x
  (S.Buffer{xs,65n <> K.bytes(K.wide(x))},L.emit(xs,x))
