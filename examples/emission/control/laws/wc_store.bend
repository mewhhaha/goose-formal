import Base
import ./Requires.bend as Requires
import ./Goose.bend as G
import ./Capture.bend as C
import ./Memarg.bend as A
import ./Model.bend as Model
import ./Semantics.bend as S

def tag(wide: Bool) -> Nat:
  match wide:
    case True{}: 55n
    case False{}: 54n

def align(wide: Bool) -> Nat:
  match wide:
    case True{}: 3n
    case False{}: 2n

def operation(+wide: Bool) -> A.Operation:
  A.Scalar{tag(wide),align(wide)}

def stride(wide: Bool) -> Nat:
  match wide:
    case True{}: 8n
    case False{}: 4n

def offset(wide: Bool, i: Nat) -> Nat:
  S.multiply(64n,S.bits64(i),stride(wide))

# A narrow address must fit a u32 memarg. The wide product must
# remain nonnegative in the compiler's signed i64 arithmetic.
def bits(wide: Bool) -> Nat:
  match wide:
    case True{}: 60n
    case False{}: 30n

law emit:
  for +xs: List<&2,Nat>
  for +i: Nat
  for +wide: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(xs,i,wide),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,i,wide) == S.Good{S.Buffer{xs,A.bytes(operation(wide),offset(wide,i))}} : S.Value}
