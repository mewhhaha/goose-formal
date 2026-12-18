import Base
import ./Semantics.bend as S

# The two loops differ only in the indexed storage and the source
# of the upper bound. Retain all values until the individual reads.
type Input is Data:
  Words{a: S.Value, b: S.Value}
  Bytes{buffer: S.Value, offset: S.Value, pattern: S.Value}

def length(r: Input) -> S.Value:
  match r:
    case Words{a,b}: S.length(a)
    case Bytes{buf,at,pat}: S.length(pat)

def col(a: S.Value, i: S.Value) -> S.Value:
  S.apply(~S.column,a,S.apply(~S.pair,i,S.word(0n)))

def load(r: Input, +v: S.Value, +p: S.Policy) -> S.Value:
  match r:
    case Words{a,b}: S.binary(S.Ne{},p,col(a,v),col(b,v))
    case Bytes{buf,at,pat}:
      left = S.apply(~S.index,buf,S.calculate(S.Plus{},False{},p,at,v))
      S.binary(S.Ne{},p,left,S.apply(~S.index,pat,v))

def increment(v: S.Value, p: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},p,v,S.word(1n))

def decide(+r: Input, +v: S.Value, +p: S.Policy, tail: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,v,length(r)),
    S.choose(load(r,v,p),S.bit(False{}),S.seq(increment(v,p),tail)),S.bit(True{}))

def run(n: Nat, +r: Input, +v: S.Value, +p: S.Policy) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: decide(r,v,p,run(k,r,increment(v,p),p))

def words(a: List<&2,List<&2,Nat>>, b: List<&2,List<&2,Nat>>) -> Input:
  Words{S.table(a),S.table(b)}

def bytes(buf: List<&2,Nat>, at: Nat, pat: List<&2,Nat>) -> Input:
  Bytes{S.view(buf),S.word(at),S.view(pat)}

def same(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, p: S.Policy) -> S.Value:
  S.choose(S.bit(Nat.is_ne(S.rows(a),S.rows(b))),S.bit(False{}),
    run(1n+S.rows(a),words(a,b),S.word(0n),p))

def guard(+p: S.Policy, at: Nat, n: Nat, to: Nat) -> S.Value:
  S.binary(S.SignedGt{},p,S.calculate(S.Plus{},False{},p,S.word(at),S.word(n)),S.word(to))

def matches(buf: List<&2,Nat>, +at: Nat, to: Nat, +pat: List<&2,Nat>, +p: S.Policy) -> S.Value:
  +n = S.count(pat)
  S.choose(guard(p,at,n,to),S.bit(False{}),run(1n+n,bytes(buf,at,pat),S.word(0n),p))

type Task is Data:
  Specs{a: List<&2,List<&2,Nat>>, b: List<&2,List<&2,Nat>>}
  Pattern{buffer: List<&2,Nat>, offset: Nat, pattern: List<&2,Nat>}

def input(task: Task) -> Input:
  match task:
    case Specs{a,b}: words(a,b)
    case Pattern{buf,at,pat}: bytes(buf,at,pat)

def size(task: Task) -> Nat:
  match task:
    case Specs{a,b}: S.rows(a)
    case Pattern{buf,at,pat}: S.count(pat)

def field(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def equal(task: Task, +i: Nat) -> Bool:
  match task:
    case Specs{a,b}: Nat.is_eq(field(a,i),field(b,i))
    case Pattern{buf,at,pat}: Nat.is_eq(S.cell(buf,Nat.add(at,i)),S.cell(pat,i))

# Equality of the n requested positions, in order from i.
def all(n: Nat, +i: Nat, +task: Task) -> Bool:
  match n:
    case 0n: True{}
    case 1n+k: Bool.and(equal(task,i),all(k,1n+i,task))
