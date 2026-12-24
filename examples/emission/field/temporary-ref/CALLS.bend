import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./PROOF.bend as User
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./SearchCounterChecks.bend as M
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S

def Safety.calls(xs,serial,channels,value,ok):
  +xs = xs
  +serial = serial
  +t = channels
  +value = value
  %Equal.sym(G.Env,C.inputs(xs,serial,t,value),E.env(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{}),User.inputs(xs,serial,t,value)) :
    {G.eval(K.enforce(C.tree(),Requires.rules()),_,S.Exact{}) == G.eval(C.tree(),_,S.Exact{}) : S.Value}
  M.allowed(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{},ok)
