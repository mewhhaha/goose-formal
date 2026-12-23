import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./ReceiverTables.bend as R
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def model(t: R.Trial) -> S.Value:
  match t:
    case R.Run{xs,ys,i,f}: Model.run(xs,ys,i,f)

def source(t: R.Trial) -> S.Value:
  match t:
    case R.Run{xs,ys,i,f}: G.eval(C.tree(),C.inputs(xs,ys,i,f),S.Exact{})

def machine(t: R.Trial) -> S.Value:
  match t:
    case R.Run{+xs,+ys,i,f}:
      W.walk_framed(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),
        T.inputs(xs,ys,i,f,1n,4n,2n,5n,3n),0n,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)

# Two misses write to different rows before the array is classified.
def chain() -> R.Trial:
  R.Run{[R.node(14n),R.node(15n)],R.types([R.struct(0n,0n),R.struct(1n,0n),R.array(3n)]),13n,False{}}

# An array of another kind still returns the updated table.
def exhausted() -> R.Trial:
  R.Run{[R.node(14n)],R.types([R.struct(0n,0n),R.array(1n)]),13n,False{}}

# A negative tail leaves early after the write.
def negative() -> R.Trial:
  R.Run{[],R.types([R.struct(R.none(),0n)]),13n,False{}}

# A cached hit leaves before reading a tail outside the node table. The
# earlier write to type 13 is part of the result.
def skipped() -> R.Trial:
  R.Run{[R.node(14n)],R.types([R.struct(0n,0n),R.struct(7n,R.yes(14n))]),13n,False{}}

# Without the hit that same tail is a failed read.
def missing() -> R.Trial:
  R.Run{[R.node(14n)],R.types([R.struct(0n,0n),R.struct(7n,0n)]),13n,False{}}

# A frozen table follows the same links but keeps every old memo.
def frozen() -> R.Trial:
  R.Run{[R.node(14n)],R.types([R.struct(0n,0n),R.array(4n)]),13n,True{}}

# The caller's own cycle runs out of steps although each query ends.
def cycle() -> R.Trial:
  R.Run{[R.node(13n)],R.types([R.struct(0n,0n)]),13n,False{}}

def scalar() -> R.Trial:
  R.Run{[],R.types([]),4n,False{}}

def outside() -> R.Trial:
  R.Run{[],[],R.none(),False{}}
