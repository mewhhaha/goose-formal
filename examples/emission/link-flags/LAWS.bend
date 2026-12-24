import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# " -lm", " -lm -lpthread" and " -lm -ldl -pthread"
def flags(win: Bool, mac: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,win,[32n,45n,108n,109n],
    Bool.pick(List<&2,Nat>,mac,[32n,45n,108n,109n,32n,45n,108n,112n,116n,104n,114n,101n,97n,100n],
      [32n,45n,108n,109n,32n,45n,108n,100n,108n,32n,45n,112n,116n,104n,114n,101n,97n,100n]))

# The libraries depend only on the target. Windows wins over macOS.
law emit:
  for +xs: List<&2,Nat>
  for +win: Bool
  for +mac: Bool
  {Model.run(xs,win,mac) == S.Good{S.Buffer{xs,flags(win,mac)}} : S.Value}
