import Base
import ./Safety.bend as Safety
import ./VisitCalls.bend as V
import ./Refine.bend as R
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./VisitSource.bend as P
import ./WalkAgreement.bend as A

def pass(+allowed: S.Value, +checked: S.Value, +value: S.Value,
         ok: {allowed == S.bit(True{}) : S.Value}, eq: {checked == value : S.Value}) ->
  {S.choose(allowed,checked,S.Fault{}) == value : S.Value}:
  %Equal.sym(S.Value,allowed,S.bit(True{}),ok) : {S.choose(_,checked,S.Fault{}) == value : S.Value}
  eq

def Safety.calls(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +env = L.inputs(xs,ys,i)
  +n : Nat = 1n+S.rows(xs)
  +pre = P.allowed(xs,ys,i)
  +checked = V.run(V.checked(n),env,i)
  +value = V.run(A.loop(n),env,i)
  V.use({pre == S.bit(True{}) : S.Value},{S.choose(pre,checked,S.Fault{}) == value : S.Value},
    R.duplicate(S.Value,pre,S.bit(True{}),ok),
    outer => inner => pass(pre,checked,value,outer,V.agree(xs,ys,i,inner)))
