import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./PROOF.bend as User
import ./SuffixMachine.bend as E
import ./SuffixScan.bend as Scan
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,ptr,m):
  +xs = xs
  +m = m
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),p),User.around(xs,p,Scan.trial(User.fuel(xs),p,User.text(xs,p))),User.evaluated(xs,p)) :
    {W.span(Target.code(),Target.inputs(xs,ptr),m,0n) == _ : S.Value}
  %User.wrapped(xs,m) : {W.span(Target.code(),Target.inputs(xs,ptr),m,0n) == _ : S.Value}
  E.whole(xs,ptr,m)
