import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# Small Program tables for queries that can update the type cache.
# Rows zero to twelve are built-in types. Type 13 is the first struct.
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

def limited(count: Nat) -> List<&2,Nat>:
  [5n,0n,count,0n,0n,0n,0n,0n,0n,2n]

# An enum with a variable payload has bit 31 set in its flags.
def enum(flags: Nat) -> List<&2,Nat>:
  [9n,0n,0n,0n,none(),flags]

def node(ty: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,ty]

# A cache tag is one plus the type index, shifted by sixteen. Its low
# bits hold the predicate and the bit above holds a true answer.
def yes(i: Nat) -> Nat:
  Nat.add(Nat.mul(1n+i,Z.weight(16n)),3n)

# A cached false byte record answer and a true record image answer.
def image(i: Nat) -> Nat:
  Nat.add(Nat.mul(1n+i,Z.weight(16n)),49n)

type Trial is Data:
  Run{nodes: List<&2,List<&2,Nat>>, types: List<&2,List<&2,Nat>>, id: Nat, frozen: Bool}

def model(t: Trial) -> S.Value:
  match t:
    case Run{xs,ys,i,f}: M.run(xs,ys,i,f)

def source(t: Trial) -> S.Value:
  match t:
    case Run{xs,ys,i,f}: G.eval(C.tree(),C.inputs(xs,ys,i,f),S.Exact{})
