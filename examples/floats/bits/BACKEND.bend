import Base
import ./Capture.bend as C
import ./FloatBytes.bend as F
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The machine stores the value, copies it and reads one byte per trip.
def machine(+x: Nat, +m: Nat) -> {W.run_values(Target.code(),Target.inputs(x),m) == S.word(F.trips(x)) : S.Value}:
  {==}

def source(+x: Nat, +m: Nat) -> {G.eval(C.tree(),C.inputs(x),S.Modulo{m}) == F.loop(S.Modulo{m},x) : S.Value}:
  {==}

def Target.execution(x,m):
  +x = x
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(x),S.Modulo{m}),F.loop(S.Modulo{m},x),source(x,m)) :
    {W.run_values(Target.code(),Target.inputs(x),m) == _ : S.Value}
  %Equal.sym(S.Value,F.loop(S.Modulo{m},x),S.word(F.trips(x)),F.modulo(x,m)) :
    {W.run_values(Target.code(),Target.inputs(x),m) == _ : S.Value}
  machine(x,m)
