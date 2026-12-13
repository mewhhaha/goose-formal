import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Agreement.bend as A
import ./Intervals.bend as I
import ./Target.bend as Target

def machine(+i: Nat, +m: Nat) -> S.Value:
  W.run(Target.code(), Target.inputs(i), m)

def source(+i: Nat, +m: Nat) -> S.Value:
  G.eval(C.tree(), C.inputs(i), S.Modulo{m})

def Target.execution(i, m):
  +m = m
  A.compare(~machine, ~source, 47n, 0n, i, m, rest =>
    I.agree(2n, 47n+rest, 26n, 33n, m))
