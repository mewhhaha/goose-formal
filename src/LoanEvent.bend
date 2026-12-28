import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

# The value of the reference is the projection onto the two observed fields.
def owner(i: Nat,b: Bool) -> S.Atom:
  S.Field{7n,S.Word{i},S.Field{8n,S.Bit{b},S.EmptyRecord{}}}

def event(tag: Nat,id: Nat) -> Nat:
  B.word_or(64n,B.low(64n,B.shift(32n,S.bits64(tag))),B.low(32n,S.bits64(id)))

def result(write: Bool,+i: Nat,b: Bool,+xs: List<&2,List<&2,Nat>>,v: Nat) -> S.Atom:
  Bool.pick(S.Atom,write,
    S.Pair{owner(S.sum(64n,i,1n),b),S.Table{S.replaced(xs,i,0n,v)}},
    S.Pair{owner(i,True{}),S.Table{xs}})

def after(+i: Nat,b: Bool,+xs: List<&2,List<&2,Nat>>,tag: Nat,id: Nat) -> S.Atom:
  result(Cmp.is_lt(Z.compare(i,S.rows(xs))),i,b,xs,event(tag,id))
