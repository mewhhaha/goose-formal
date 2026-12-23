import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./NumericResult.bend as NU

# A value whose numeric type is f32 is rounded to that format and
# widened again. Any other type leaves every bit of the value unchanged.
def value(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(NU.result(xs,S.bits64(ty)),10n),S.promoted32(S.demoted64(x)),x)

law converted:
  for +xs: List<&2,List<&2,Nat>>
  for +ty: Nat
  for +x: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,ty,x),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ty,x) == S.f64(value(xs,ty,x)) : S.Value}
