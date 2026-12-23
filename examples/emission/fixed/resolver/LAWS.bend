import Base
import ./Semantics.bend as S
import ./FixedWriter.bend as F
import ./Model.bend as M

def narrow() -> List<&2,List<&2,Nat>>:
  [[1n], [3n], [127n], [32n,0n], [35n,7n],
   [73n], [32n,0n], [35n,6n], [79n], [114n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [35n,5n], [34n,2n], [69n], [4n], [64n],
   [32n,0n], [15n], [11n], [3n], [64n],
   [32n,2n], [32n,0n], [65n,12n], [118n], [65n,255n,31n],
   [113n], [65n,2n], [116n], [106n], [40n,2n,0n],
   [33n,1n], [3n], [64n], [32n,1n], [69n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [32n,0n], [32n,1n], [40n,2n,4n], [34n,3n], [79n],
   [32n,0n], [32n,1n], [40n,2n,8n], [73n], [113n],
   [4n], [64n], [32n,0n], [32n,3n], [107n],
   [32n,1n], [40n,2n,12n], [106n], [34n,0n], [35n,7n],
   [73n], [32n,0n], [35n,6n], [79n], [114n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [12n,2n], [11n], [32n,1n], [40n,2n,0n], [33n,1n],
   [12n,0n], [11n], [11n], [32n,0n], [11n]]

def wide() -> List<&2,List<&2,Nat>>:
  [[1n], [3n], [126n], [32n,0n], [35n,7n],
   [84n], [32n,0n], [35n,6n], [90n], [114n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [35n,5n], [34n,2n], [80n], [4n], [64n],
   [32n,0n], [15n], [11n], [3n], [64n],
   [32n,2n], [32n,0n], [66n,12n], [136n], [66n,255n,255n,0n],
   [131n], [66n,3n], [134n], [124n], [41n,3n,0n],
   [33n,1n], [3n], [64n], [32n,1n], [80n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [32n,0n], [32n,1n], [41n,3n,8n], [34n,3n], [90n],
   [32n,0n], [32n,1n], [41n,3n,16n], [84n], [113n],
   [4n], [64n], [32n,0n], [32n,3n], [125n],
   [32n,1n], [41n,3n,24n], [124n], [34n,0n], [35n,7n],
   [84n], [32n,0n], [35n,6n], [90n], [114n],
   [4n], [64n], [32n,0n], [15n], [11n],
   [12n,2n], [11n], [32n,1n], [41n,3n,0n], [33n,1n],
   [12n,0n], [11n], [11n], [32n,0n], [11n]]

def bytes(mode: Bool) -> List<&2,Nat>:
  F.flatten(Bool.pick(List<&2,List<&2,Nat>>,mode,wide(),narrow()))

law emit:
  for +xs: List<&2,Nat>
  for +wide: Bool
  {M.run(xs,wide) == S.Good{S.Buffer{xs,bytes(wide)}} : S.Value}
