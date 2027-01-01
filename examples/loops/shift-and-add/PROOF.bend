import Base
import ./Bits.bend as B
import ./BitModel.bend as V
import ./BitRounds.bend as T
import ./BitSource.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S

def translation(+a: Nat,+b: Nat) ->
  {M.run(a,b) == G.eval(C.tree(),C.inputs(a,b),S.Exact{}) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  +v = T.run(65n,x,y,0n)
  +g = G.eval(C.tree(),C.inputs(a,b),S.Exact{})
  Equal.trans(S.Value,M.run(a,b),v,g,V.start(a,b),Equal.sym(S.Value,g,v,P.start(a,b,S.Exact{})))

def aligned(+n: Nat,+a: Nat,+b: Nat,
             ok: {T.rounds(64n,n,B.low(64n,a),B.low(64n,b),0n) ==
                  S.word(S.multiply(64n,B.low(64n,a),B.low(64n,b))) : S.Value}) ->
  {T.run(n,S.bits64(a),S.bits64(b),0n) == S.word(S.multiply(64n,S.bits64(a),S.bits64(b))) : S.Value}:
  ok

def L.product(a,b):
  +a = a
  +b = b
  +x = S.bits64(a)
  +y = S.bits64(b)
  Equal.trans(S.Value,M.run(a,b),T.run(65n,x,y,0n),S.word(S.multiply(64n,x,y)),
    V.start(a,b),aligned(65n,a,b,T.wrapped(64n,a,b)))

def Safety.total(a,b):
  +a = a
  +b = b
  (S.Word{S.multiply(64n,S.bits64(a),S.bits64(b))},L.product(a,b))
