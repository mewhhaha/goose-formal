import Base
import ./Capture.bend as C
import ./ComponentCases.bend as E
import ./ComponentRoot.bend as P
import ./FrameCases.bend as O
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./Model.bend as M
import ./RegionCache.bend as W
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U

# The answer and the returned program both follow the rule for components,
# for every input. Inputs that make the source fail make the rule fail too.
law component:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  {M.run(xs,ys,id) == P.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}

# An encoded integer reserves ten bytes and leaves the tables alone.
law encoded:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for sign: {D.nonnegative(S.bits64(id)) == True{} : Bool}
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for kind: {R.encoded(S.row_at(ys,S.bits64(id))) == True{} : Bool}
  {M.run(xs,ys,id) == W.value(xs,W.Width{10n,ys}) : S.Value}

# Every other type has the answer and the effects of cc_frame_size.
law framed:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}
  for kind: {R.encoded(S.row_at(ys,S.bits64(id))) == False{} : Bool}
  {M.run(xs,ys,id) == R.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}

# So does a negative type, whose frame is empty.
law negative:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for sign: {D.nonnegative(S.bits64(id)) == False{} : Bool}
  {M.run(xs,ys,id) == R.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) : S.Value}

# An accepted call answers, and the magnitude of the answer is at most ten
# more than the weight that the entry condition computes for the type.
law succeeds:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}
  O.Output(xs,E.bound(xs,ys,S.bits64(id)),M.run(xs,ys,id))
