import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# A post-decrement walk loads the current cell before subtracting.
# The final test is on the signed predecessor of zero.
def previous(i: Nat) -> Nat:
  S.difference(64n,i,1n)

def step(v: S.Value,p: S.Policy) -> S.Value:
  S.calculate(S.Minus{},False{},p,v,S.word(1n))

def load(table: S.Value,v: S.Value) -> S.Value:
  S.apply(~S.column,table,S.apply(~S.pair,v,S.word(0n)))

def turn(t: S.Value,x: S.Value,+v: S.Value,+p: S.Policy,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},p,v,S.word(0n)),
    S.choose(S.binary(S.Eq{},p,load(t,v),x),S.bit(True{}),S.seq(step(v,p),tail)),S.bit(False{}))

def run(n: Nat,+t: S.Value,+x: S.Value,+v: S.Value,+p: S.Policy) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: turn(t,x,v,p,run(k,t,x,step(v,p),p))

def scan(n: Nat,xs: List<&2,List<&2,Nat>>,x: Nat,i: Nat,p: S.Policy) -> S.Value:
  run(n,S.table(xs),S.word(x),S.word(i),p)

def start(+xs: List<&2,List<&2,Nat>>,n: Nat,x: Nat,+p: S.Policy) -> S.Value:
  +i = step(S.word(n),p)
  S.seq(i,run(1n+S.rows(xs),S.table(xs),S.word(x),i,p))

def field(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def any(n: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +i: Bool.or(Nat.is_eq(field(xs,i),x),any(i,xs,x))

def negative(+i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,0n))

def result(xs: List<&2,List<&2,Nat>>,x: Nat,+i: Nat) -> Bool:
  Bool.pick(Bool,negative(i),False{},any(1n+i,xs,x))
