import Base
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as A
import ./Refine.bend as R
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Width.bend as X
import ./WidthMachine.bend as Y
import ./Target.bend as Target

def emitted(+fuel: Nat, +s: Bool, +x: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Y.inputs(x),m,fuel) == Y.entry(X.Signed{s},x,m,fuel) : S.Value}:
  {==}

def arguments(+x: Nat) ->
  {Target.inputs(x) == Y.inputs(B.low(64n,x)) : W.Locals}:
  {==}

def Target.execution(x,m):
  +x = x
  +m = m
  +v = B.low(64n,x)
  +a = S.word(L.size(x))
  +source = G.eval(A.tree(),A.inputs(x),S.Modulo{m})
  %Equal.sym(W.Locals,Target.inputs(x),Y.inputs(v),arguments(x)) :
    {W.run(Target.code(),_,m) == source : S.Value}
  Equal.trans(S.Value,W.run(Target.code(),Y.inputs(v),m),a,source,
    Y.result(Target.code(),X.Signed{B.test(63n,x)},v,m,a,
      emitted(10n,B.test(63n,x),v,m),X.signed_correct(x)),
    Equal.sym(S.Value,source,a,R.returned(A.tree(),A.inputs(x),m,S.Word{L.size(x)},L.exact(x))))
