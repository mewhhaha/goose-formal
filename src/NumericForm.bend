import Base
import ./Semantics.bend as S
import ./NumericRange.bend as NR

# The numeric type query, independent of the module that contains it.
def row(xs: List<&2,List<&2,Nat>>,id: Nat) -> S.Value:
  S.apply(~S.index,S.table(xs),S.word(id))

def first(v: S.Value,+p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.member(v,5n),S.word(1n)),S.word(0n)),
    S.word(6n),S.word(2n))

def body(+id: Nat,+v: S.Value,+p: S.Policy,tail: S.Value) -> S.Value:
  +f = first(v,p)
  S.choose(S.binary(S.SignedLt{},p,S.word(id),S.word(0n)),S.word(id),
  S.choose(S.binary(S.SignedLe{},p,S.word(id),S.word(11n)),S.word(id),
  S.seq(v,S.choose(S.binary(S.Eq{},p,S.member(v,0n),S.word(4n)),
    S.choose(S.binary(S.Eq{},p,S.member(v,2n),S.word(32n)),S.word(10n),S.word(11n)),
  S.choose(S.binary(S.Ne{},p,S.member(v,0n),S.word(3n)),S.word(id),
  S.choose(S.binary(S.Eq{},p,S.member(v,10n),S.word(1n)),S.word(5n),
    S.seq(f,S.seq(f,tail))))))))

def run(+xs: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy) -> S.Value:
  +v = row(xs,id)
  +f = first(v,p)
  body(id,v,p,NR.run(1n+S.rows(xs),S.table(xs),S.word(id),S.member(v,2n),f,f,p))
