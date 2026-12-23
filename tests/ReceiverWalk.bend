import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Rows zero to twelve are built-in types. A walk starts at type 13 and
# leaves a struct through the last field in the node table.
def types(rest: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> [3n] <> rest

def none() -> Nat:
  Z.mask(64n)

# Columns 0, 3, 4, 9, 16 and 23 are the kind, declaration, first field,
# array kind, tail and packed memo.
def struct(tail: Nat,memo: Nat) -> List<&2,Nat>:
  [8n,0n,0n,none(),none(),0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,tail,0n,0n,0n,0n,0n,0n,memo]

def array(mode: Nat) -> List<&2,Nat>:
  [5n,3n,0n,0n,0n,0n,0n,0n,0n,mode]

def node(ty: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,ty]

# A cache tag is one plus the type index, shifted by sixteen. Its low
# bits hold the predicate and the bit above holds a true answer.
def yes(i: Nat) -> Nat:
  Nat.add(Nat.mul(1n+i,Z.weight(16n)),3n)

type Trial is Data:
  Run{nodes: List<&2,List<&2,Nat>>, types: List<&2,List<&2,Nat>>, id: Nat, frozen: Bool}

def model(t: Trial) -> S.Value:
  match t:
    case Run{xs,ys,i,f}: M.run(xs,ys,i,f)

def source(t: Trial) -> S.Value:
  match t:
    case Run{xs,ys,i,f}: G.eval(C.tree(),C.inputs(xs,ys,i,f),S.Exact{})

def machine(t: Trial) -> S.Value:
  match t:
    case Run{+xs,+ys,i,f}:
      W.walk_framed(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),
        T.inputs(xs,ys,i,f,1n,4n,2n,5n,3n),0n,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)

# Two misses write to different rows before the array is classified.
def chain() -> Trial:
  Run{[node(14n),node(15n)],types([struct(0n,0n),struct(1n,0n),array(3n)]),13n,False{}}

# An array of another kind still returns the updated table.
def exhausted() -> Trial:
  Run{[node(14n)],types([struct(0n,0n),array(1n)]),13n,False{}}

# A negative tail leaves early after the write.
def negative() -> Trial:
  Run{[],types([struct(none(),0n)]),13n,False{}}

# A cached hit leaves before reading a tail outside the node table. The
# earlier write to type 13 is part of the result.
def skipped() -> Trial:
  Run{[node(14n)],types([struct(0n,0n),struct(7n,yes(14n))]),13n,False{}}

# Without the hit that same tail is a failed read.
def missing() -> Trial:
  Run{[node(14n)],types([struct(0n,0n),struct(7n,0n)]),13n,False{}}

# A frozen table follows the same links but keeps every old memo.
def frozen() -> Trial:
  Run{[node(14n)],types([struct(0n,0n),array(4n)]),13n,True{}}

# The caller's own cycle runs out of steps although each query ends.
def cycle() -> Trial:
  Run{[node(13n)],types([struct(0n,0n)]),13n,False{}}

def scalar() -> Trial:
  Run{[],types([]),4n,False{}}

def outside() -> Trial:
  Run{[],[],none(),False{}}
