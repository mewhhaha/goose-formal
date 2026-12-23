import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ReceiverTables.bend as R
import ./ReceiverWalk.bend as T
import ./Requires.bend as E
import ./Semantics.bend as S

# The entry condition of cg_frame_owner on the trials of its walk.
def allowed(t: R.Trial) -> S.Value:
  match t:
    case R.Run{xs,ys,i,f}: G.eval(E.entry(),C.inputs(xs,ys,i,f),S.Exact{})

def chain() -> S.Value:
  allowed(T.chain())

def exhausted() -> S.Value:
  allowed(T.exhausted())

def negative() -> S.Value:
  allowed(T.negative())

def frozen() -> S.Value:
  allowed(T.frozen())

def scalar() -> S.Value:
  allowed(T.scalar())

def outside() -> S.Value:
  allowed(T.outside())

def missing() -> S.Value:
  allowed(T.missing())

def skipped() -> S.Value:
  allowed(T.skipped())

def cycle() -> S.Value:
  allowed(T.cycle())
