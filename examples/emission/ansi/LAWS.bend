import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def suffix(color: Bool, code: List<&2,Nat>) -> List<&2,Nat>:
  match color:
    case True{}:
      27n <> 91n <> S.append(code,109n)
    case False{}:
      Nil{}

law emit:
  for +xs: List<&2,Nat>
  for +color: Bool
  for +code: List<&2,Nat>
  {Model.run(xs,color,code) == S.Good{S.Buffer{xs,suffix(color,code)}} : S.Value}
