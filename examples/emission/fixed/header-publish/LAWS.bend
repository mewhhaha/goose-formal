import Base
import ./Semantics.bend as S
import ./FixedWriter.bend as F
import ./Model.bend as M

def narrow() -> List<&2,List<&2,Nat>>:
  [[1n], [2n], [127n], [2n], [64n],
   [3n], [64n], [35n,11n], [33n,2n], [3n],
   [64n], [32n,2n], [69n], [13n,2n], [32n,0n],
   [32n,2n], [40n,2n,4n], [32n,2n], [40n,2n,16n], [106n],
   [70n], [32n,1n], [65n,4n], [70n], [32n,1n],
   [69n], [32n,2n], [40n,2n,20n], Nil{}, [113n],
   [114n], [113n], [4n], [64n], [32n,2n],
   [40n,2n,8n], [32n,2n], [40n,2n,16n], [106n], [33n,3n],
   [32n,3n], [32n,1n], [106n], [32n,0n], [32n,1n],
   [106n], [40n,2n,0n], [54n,2n,0n], [32n,3n], [33n,0n],
   [12n,2n], [11n], [32n,2n], [40n,2n,0n], [33n,2n],
   [12n,0n], [11n], [11n], [11n], [11n]]

def wide() -> List<&2,List<&2,Nat>>:
  [[1n], [2n], [126n], [2n], [64n],
   [3n], [64n], [35n,11n], [33n,2n], [3n],
   [64n], [32n,2n], [80n], [13n,2n], [32n,0n],
   [32n,2n], [41n,3n,8n], [32n,2n], [41n,3n,32n], [124n],
   [81n], [32n,1n], [66n,8n], [81n], [32n,1n],
   [80n], [32n,2n], [41n,3n,40n], [80n,69n], [113n],
   [114n], [113n], [4n], [64n], [32n,2n],
   [41n,3n,16n], [32n,2n], [41n,3n,32n], [124n], [33n,3n],
   [32n,3n], [32n,1n], [124n], [32n,0n], [32n,1n],
   [124n], [41n,3n,0n], [55n,3n,0n], [32n,3n], [33n,0n],
   [12n,2n], [11n], [32n,2n], [41n,3n,0n], [33n,2n],
   [12n,0n], [11n], [11n], [11n], [11n]]

def bytes(mode: Bool) -> List<&2,Nat>:
  F.flatten(Bool.pick(List<&2,List<&2,Nat>>,mode,wide(),narrow()))

law emit:
  for +xs: List<&2,Nat>
  for +wide: Bool
  {M.run(xs,wide) == S.Good{S.Buffer{xs,bytes(wide)}} : S.Value}
