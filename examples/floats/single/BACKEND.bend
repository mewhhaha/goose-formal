import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def machine(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.write_values(Target.code(),Target.inputs(xs,x,ptr),m) ==
   S.choose(S.bit(S.ordered64(x)),S.Good{P.answer(xs,x)},S.Fault{}) : S.Value}:
  {==}

def source(+xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m}) == P.after(xs,P.rounded(S.ordered64(x),x)) : S.Value}:
  {==}

def joined(+ok: Bool, +xs: List<&2,Nat>, +x: Nat) ->
  {S.choose(S.bit(ok),S.Good{P.answer(xs,x)},S.Fault{}) == P.after(xs,P.rounded(ok,x)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +ok = S.ordered64(x)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m}),P.after(xs,P.rounded(ok,x)),source(xs,x,m)) :
    {W.write_values(Target.code(),Target.inputs(xs,x,ptr),m) == _ : S.Value}
  %joined(ok,xs,x) : {W.write_values(Target.code(),Target.inputs(xs,x,ptr),m) == _ : S.Value}
  machine(xs,x,ptr,m)
