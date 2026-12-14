import Base
import ./Capture.bend as C
import ./Finite.bend as F
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def claim(+m: Nat, +i: Nat) -> Type:
  {W.run(Target.code(),Target.inputs(i),m) == S.Good{L.digit(L.code(i))} : S.Value}

def Target.execution(c,m):
  +c = c
  +m = m
  +answer = L.digit(L.code(c))
  +observed = G.eval(C.tree(),C.inputs(c),S.Modulo{m})
  %Equal.sym(S.Value,observed,S.Good{answer},R.returned(C.tree(),C.inputs(c),m,answer,L.hexadecimal(c))) :
    {W.run(Target.code(),Target.inputs(c),m) == _ : S.Value}
  F.prefix(i => claim(m,i),104n,0n,c,(
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    {==},{==},{==},{==},{==},{==},{==},{==},
    j => {==}))
