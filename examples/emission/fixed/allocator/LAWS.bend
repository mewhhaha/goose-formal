import Base
import ./Semantics.bend as S
import ./FixedWriter.bend as F
import ./Model.bend as M

def narrow() -> List<&2,List<&2,Nat>>:
  [[1n], [2n], [127n], [35n,1n], [33n,1n],
   [32n,1n], [32n,0n], [106n], [65n,7n], [106n],
   [65n,120n], [113n], [34n,2n], [32n,1n], [73n],
   [4n], [64n], [0n], [11n], [32n,2n],
   [63n,0n], [65n,16n], [116n], [75n], [4n],
   [64n], [32n,2n], [65n,16n], [118n], [32n,2n],
   [65n,255n,255n,3n], [113n], [69n], [69n], Nil{},
   [106n], [63n,0n], [107n], [64n,0n], [65n,127n],
   [70n], [4n], [64n], [0n], [11n],
   [11n], [32n,2n], [36n,1n], [32n,1n], [11n]]

def wide() -> List<&2,List<&2,Nat>>:
  [[1n], [2n], [126n], [35n,1n], [33n,1n],
   [32n,1n], [32n,0n], [124n], [66n,7n], [124n],
   [66n,120n], [131n], [34n,2n], [32n,1n], [84n],
   [4n], [64n], [0n], [11n], [32n,2n],
   [63n,0n], [66n,16n], [134n], [86n], [4n],
   [64n], [32n,2n], [66n,16n], [136n], [32n,2n],
   [66n,255n,255n,3n], [131n], [80n], [69n], [173n],
   [124n], [63n,0n], [125n], [64n,0n], [66n,127n],
   [81n], [4n], [64n], [0n], [11n],
   [11n], [32n,2n], [36n,1n], [32n,1n], [11n]]

def bytes(mode: Bool) -> List<&2,Nat>:
  F.flatten(Bool.pick(List<&2,List<&2,Nat>>,mode,wide(),narrow()))

law emit:
  for +xs: List<&2,Nat>
  for +wide: Bool
  {M.run(xs,wide) == S.Good{S.Buffer{xs,bytes(wide)}} : S.Value}
