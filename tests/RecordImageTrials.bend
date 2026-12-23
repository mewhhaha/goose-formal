import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./ReceiverTables.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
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
      W.recursive(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),
        T.inputs(xs,ys,i,f,1n,4n,2n,5n,3n),0n,T.recursion(),ys,5n,
        S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)

def one(tail: List<&2,Nat>) -> R.Trial:
  R.Run{[R.node(14n)],R.types([R.struct(0n,0n),tail]),13n,False{}}

# The inner record writes both of its memos before the outer record
# writes its answer.
def nested() -> R.Trial:
  R.Run{[R.node(14n),R.node(15n)],R.types([R.struct(0n,0n),R.struct(1n,0n),R.array(1n)]),13n,False{}}

# The same descent with a false answer at the end.
def plain() -> R.Trial:
  R.Run{[R.node(14n),R.node(15n)],R.types([R.struct(0n,0n),R.struct(1n,0n),R.array(3n)]),13n,False{}}

# A limited array without a constant length is variable.
def unbounded() -> R.Trial:
  one(R.limited(R.none()))

def bounded() -> R.Trial:
  one(R.limited(5n))

# An enum with a variable payload answers before the recursive call.
def variable() -> R.Trial:
  one(R.enum(Z.weight(31n)))

# Another tail is a recursive call that returns before any write.
def fixed() -> R.Trial:
  one(R.enum(0n))

# The caller's own cached answer needs no read of its tail.
def cached() -> R.Trial:
  R.Run{[],R.types([R.struct(7n,R.image(13n))]),13n,False{}}

# The child's cached answer needs no read of the child's tail.
def child() -> R.Trial:
  one(R.struct(7n,R.image(14n)))

# A byte record is not an image, whatever its tail is.
def bytes() -> R.Trial:
  R.Run{[],R.types([R.struct(7n,R.yes(13n))]),13n,False{}}

def negative() -> R.Trial:
  R.Run{[],R.types([R.struct(R.none(),0n)]),13n,False{}}

# A tail outside the node table is a failed read.
def missing() -> R.Trial:
  R.Run{[],R.types([R.struct(0n,0n)]),13n,False{}}

# So is one below a child, after four writes.
def deeper() -> R.Trial:
  one(R.struct(7n,0n))

def frozen() -> R.Trial:
  R.Run{[R.node(14n),R.node(15n)],R.types([R.struct(0n,0n),R.struct(1n,0n),R.array(1n)]),13n,True{}}

# Only the final write could stop this cycle.
def cycle() -> R.Trial:
  one(R.struct(0n,0n))

def scalar() -> R.Trial:
  R.Run{[],R.types([]),4n,False{}}

def outside() -> R.Trial:
  R.Run{[],[],R.none(),False{}}
