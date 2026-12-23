import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ReceiverTables.bend as R
import ./RecordImageTrials.bend as T
import ./Requires.bend as E
import ./Semantics.bend as S

# The entry condition of cg_record_image on the trials of its recursion.
def allowed(t: R.Trial) -> S.Value:
  match t:
    case R.Run{xs,ys,i,f}: G.eval(E.entry(),C.inputs(xs,ys,i,f),S.Exact{})

def nested() -> S.Value:
  allowed(T.nested())

def plain() -> S.Value:
  allowed(T.plain())

def unbounded() -> S.Value:
  allowed(T.unbounded())

def bounded() -> S.Value:
  allowed(T.bounded())

def variable() -> S.Value:
  allowed(T.variable())

def fixed() -> S.Value:
  allowed(T.fixed())

def cached() -> S.Value:
  allowed(T.cached())

def child() -> S.Value:
  allowed(T.child())

def bytes() -> S.Value:
  allowed(T.bytes())

def negative() -> S.Value:
  allowed(T.negative())

def missing() -> S.Value:
  allowed(T.missing())

def deeper() -> S.Value:
  allowed(T.deeper())

def frozen() -> S.Value:
  allowed(T.frozen())

def cycle() -> S.Value:
  allowed(T.cycle())

def scalar() -> S.Value:
  allowed(T.scalar())

def outside() -> S.Value:
  allowed(T.outside())
