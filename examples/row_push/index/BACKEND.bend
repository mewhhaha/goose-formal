import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as Target
import ./PROOF.bend as P
import ./LAWS.bend as L
import ./Goose.bend as G
import ./Capture.bend as C

# Abstract only the named flag in the assignment. Instantiating bits
# with 34 must recover the captured tree by definitional equality.
def flag(e: G.Expr, +bits: Nat) -> G.Expr:
  match e:
    case G.Block{x}: G.Block{flag(x,bits)}
    case G.Let{i,x,rest}: G.Let{i,flag(x,bits),flag(rest,bits)}
    case G.Update{i,c,x}: G.Update{i,c,flag(x,bits)}
    case G.Revise{x,y}: G.Revise{x,flag(y,bits)}
    case G.Pair{x,y}: G.Pair{x,flag(y,bits)}
    case G.NamedPower{slot,34n}: G.NamedPower{slot,bits}
    case x: x

def modulo(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, +m: Nat, +bits: Nat) ->
  {G.eval(flag(C.tree(),bits),C.inputs(xs,base,key),S.Modulo{m}) == S.Good{L.marked(bits,xs,base,key)} : S.Value}:
  P.compute(bits,xs,base,key,S.Modulo{m},{==},{==},{==},{==})

def restored(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, +m: Nat, +bits: Nat, +e: G.Expr,
             same: {flag(C.tree(),bits) == e : G.Expr}) ->
  {S.Good{L.marked(bits,xs,base,key)} == G.eval(e,C.inputs(xs,base,key),S.Modulo{m}) : S.Value}:
  +goal : S.Value = S.Good{L.marked(bits,xs,base,key)}
  %same : {goal == G.eval(_,C.inputs(xs,base,key),S.Modulo{m}) : S.Value}
  Equal.sym(S.Value,G.eval(flag(C.tree(),bits),C.inputs(xs,base,key),S.Modulo{m}),goal,modulo(xs,base,key,m,bits))

def Target.execution(xs,base,key,record,data0,header0,m):
  +xs = xs
  +base = base
  +key = key
  +m = m
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(xs,base,key,record,data0,header0),m),
    S.Good{L.marked(34n,xs,base,key)},G.eval(C.tree(),C.inputs(xs,base,key),S.Modulo{m}),
    {==},restored(xs,base,key,m,34n,C.tree(),{==}))
