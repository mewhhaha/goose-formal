import Base
import ./Semantics.bend as S

# A four-entry search starting at either of the two integer banks.
def step(v: S.Value,p: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},p,v,S.word(1n))

def end(first: S.Value,p: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},p,first,S.word(4n))

def load(table: S.Value,v: S.Value) -> S.Value:
  S.apply(~S.column,table,S.apply(~S.pair,v,S.word(2n)))

def turn(t: S.Value,id: S.Value,width: S.Value,first: S.Value,+v: S.Value,+p: S.Policy,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},p,v,end(first,p)),
    S.choose(S.binary(S.Eq{},p,load(t,v),width),v,S.seq(step(v,p),tail)),id)

def run(n: Nat,+t: S.Value,+id: S.Value,+width: S.Value,+first: S.Value,+v: S.Value,+p: S.Policy) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: turn(t,id,width,first,v,p,run(k,t,id,width,first,step(v,p),p))

def scan(n: Nat,xs: List<&2,List<&2,Nat>>,id: Nat,width: Nat,first: Nat,i: Nat,p: S.Policy) -> S.Value:
  run(n,S.table(xs),S.word(id),S.word(width),S.word(first),S.word(i),p)

def field(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),2n)

def find(n: Nat,+xs: List<&2,List<&2,Nat>>,id: Nat,+width: Nat,+i: Nat) -> Nat:
  match n:
    case 0n: id
    case 1n+k:
      Bool.pick(Nat,Nat.is_eq(field(xs,i),width),i,find(k,xs,id,width,1n+i))
