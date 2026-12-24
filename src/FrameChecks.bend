import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./FrameCases.bend as A
import ./FrameGraph.bend as E
import ./FrameRoot.bend as T
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./TailRule.bend as U
import ./Token.bend as N

# The condition as the entry check evaluates it.
def entered(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  +b = E.allowed(xs,ys,S.bits64(id))
  N.enabled(True{},b,N.yes(S.bit(b),ok))

# Every nested call of an accepted call meets its own condition.
def calls(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  A.joined(G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}),G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),
    R.result(U.Checked{},xs,ys,i),R.result(U.Plain{S.Exact{}},xs,ys,i),T.checked(xs,ys,id),A.result(xs,ys,i,ok),T.source(S.Exact{},xs,ys,id))
