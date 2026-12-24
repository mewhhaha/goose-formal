import Base
import ./FloatBytes.bend as F
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def looped(+x: Nat) -> {Model.run(x) == F.loop(S.Exact{},x) : S.Value}:
  {==}

def L.bits(x):
  +x = x
  %F.joined(x) : {Model.run(x) == S.word(_) : S.Value}
  %F.exact(x) : {Model.run(x) == _ : S.Value}
  looped(x)

def Safety.total(x):
  +x = x
  (S.Word{S.bits64(x)},L.bits(x))
