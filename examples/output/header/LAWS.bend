import Base
import ./Semantics.bend as S
import ./Model.bend as M

# The version is the second call in a five-part stdout header.
def observed(v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Pair{S.Pair{S.Bit{False{}},a},
               S.Pair{S.Pair{S.Bit{False{}},version},
               S.Pair{S.Pair{S.Bit{False{}},b},
               S.Pair{S.Pair{S.Bit{False{}},c},
               S.Pair{S.Pair{S.Bit{False{}},d},S.Bit{True{}}}}}}}}:
      S.Good{version}
    case _: S.Fault{}

law header:
  for +version: List<&2,Nat>
  {observed(M.run(version)) == S.view(version) : S.Value}
