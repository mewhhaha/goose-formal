import Base
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CursorMachine.bend as H

def matched() -> {W.group_mode(Target.code()) == Some{False{}} : Maybe<&2,Bool>}:
  {==}

def Target.execution(xs,at,x,ptr,cell,m):
  +xs = xs
  +at = at
  +x = x
  %Equal.sym(Maybe<&2,Bool>,W.group_mode(Target.code()),Some{False{}},matched()) :
    {W.group_inputs(_,W.Packed{ptr,S.count(xs),xs},W.RefWord{cell,0n,at},W.Long{x}) ==
     S.slice_groups(False{},S.view(xs),S.word(at),S.word(x)) : S.Value}
  H.result(False{},xs,at,x)
