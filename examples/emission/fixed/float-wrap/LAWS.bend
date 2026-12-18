import Base
import ./Semantics.bend as S
import ./FixedWriter.bend as F
import ./Model.bend as M

def narrow() -> List<&2,List<&2,Nat>>:
  [[2n], [3n], [126n], [1n], [127n],
   [32n,0n], [189n], [33n,1n], [32n,1n], [66n,52n],
   [136n], [66n,255n,15n], [131n], [167n], [65n,255n,7n],
   [107n], [33n,4n], [32n,4n], [65n,0n], [72n],
   [32n,4n], [65n,244n,0n], [78n], [114n], [4n],
   [126n], [66n,0n], [5n], [32n,1n], [66n,255n,255n,255n,255n,255n,255n,255n,7n],
   [131n], [66n,128n,128n,128n,128n,128n,128n,128n,8n], [132n], [33n,2n], [32n,4n],
   [65n,52n], [72n], [4n], [126n], [32n,2n],
   [65n,52n], [32n,4n], [107n], [173n], [136n],
   [5n], [32n,2n], [32n,4n], [65n,52n], [107n],
   [173n], [134n], [11n], [33n,3n], [32n,1n],
   [66n,0n], [83n], [4n], [126n], [66n,0n],
   [32n,3n], [125n], [5n], [32n,3n], [11n],
   [11n], [11n]]

law emit:
  for +xs: List<&2,Nat>
  {M.run(xs) == S.Good{S.Buffer{xs,F.flatten(narrow())}} : S.Value}
