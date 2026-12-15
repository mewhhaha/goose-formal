import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./Positive.bend as P

# A type memo stores id+1 above a payload of two-bit predicates.
# Slots beyond the payload still have a defined shift up to bit 62.
def extract(memo: Nat, count: Nat) -> Nat:
  B.masked(64n,S.signed_shift(memo,B.low(6n,count)),3n)

def pair(+memo: Nat, tag: Nat, count: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_ne(S.signed_shift(memo,16n),tag),0n,extract(memo,count))

def bits(xs: List<&2,List<&2,Nat>>, +id: Nat, +predicate: Nat) -> Nat:
  +i = S.bits64(id)
  +p = S.bits64(predicate)
  pair(S.cell(S.row_at(xs,i),23n),S.sum(64n,i,1n),S.sum(64n,p,p))

def answer(+n: Nat) -> S.Atom:
  Bool.pick(S.Atom,Nat.is_eq(B.masked(64n,n,1n),0n),S.Limit{True{},0n},S.Word{S.signed_shift(n,1n)})

def decode(+v: S.Value) -> S.Value:
  S.seq(v,S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},v,S.word(1n)),S.word(0n)),
    S.boundary(True{},0n),S.apply(~S.shr_signed,v,S.word(1n))))

def decoded(+empty: Bool, +n: Nat) ->
  {S.choose(S.bit(empty),S.boundary(True{},0n),S.word(n)) ==
    S.Good{Bool.pick(S.Atom,empty,S.Limit{True{},0n},S.Word{n})} : S.Value}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def use(+v: S.Value, +n: Nat, proof: {v == S.word(n) : S.Value}) ->
  {decode(v) == S.Good{answer(n)} : S.Value}:
  %Equal.sym(S.Value,v,S.word(n),proof) : {decode(_) == S.Good{answer(n)} : S.Value}
  decoded(Nat.is_eq(B.masked(64n,n,1n),0n),S.signed_shift(n,1n))

def read(+value: S.Value, tag: S.Value, count: S.Value) -> S.Value:
  S.seq(value,S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,value,S.word(16n)),tag),
    S.word(0n),S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.shr_signed,value,
      S.apply(~S.narrow,S.word(6n),count)),S.word(3n))))

def select(+miss: Bool, +n: Nat) ->
  {S.choose(S.bit(miss),S.word(0n),S.word(n)) == S.word(Bool.pick(Nat,miss,0n,n)) : S.Value}:
  match miss:
    case True{}:
      {==}
    case False{}:
      {==}

def permitted(a: Bool, b: Bool, +c: Bool, count: Nat) -> S.Value:
  S.choose(S.bit(a),S.choose(S.bit(b),S.choose(S.bit(c),
    S.binary(S.Lt{},S.Exact{},S.checked(c,count),S.word(64n)),S.bit(False{})),S.bit(False{})),S.bit(False{}))

def in_range(+small: Bool, +count: Nat, ok: T.Active(S.bit(small))) ->
  {S.within(small,S.word(count)) == S.word(count) : S.Value}:
  match small:
    case True{}:
      {==}
    case False{}:
      match ok:

def safe(+inside: Bool, +increment: Bool, +double: Bool, +memo: Nat, +tag: Nat, +count: Nat,
         ok: T.Active(permitted(inside,increment,double,count))) ->
  {read(S.within(inside,S.word(memo)),S.checked(increment,tag),
    S.checked_signed(S.Exact{},6n,S.checked(double,count))) == S.word(pair(memo,tag,count)) : S.Value}:
  match inside increment double:
    case True{} True{} True{}:
      +small = Bool.not(Z.high(6n,count))
      valid : T.Active(S.bit(small)) = %Equal.sym(Bool,small,Nat.is_lt(count,64n),Z.within(6n,count)) :
        T.Active(S.bit(_)) ok
      %Equal.sym(S.Value,S.within(small,S.word(count)),S.word(count),in_range(small,count,valid)) :
        {read(S.word(memo),S.word(tag),_) == S.word(pair(memo,tag,count)) : S.Value}
      select(Nat.is_ne(S.signed_shift(memo,16n),tag),extract(memo,count))
    case True{} True{} False{}:
      match ok:
    case True{} False{} _:
      match ok:
    case False{} _ _:
      match ok:

def proof(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat,
          ok: T.Active(permitted(Nat.is_lt(i,S.rows(xs)),S.safe(S.Plus{},63n,i,1n),
            S.safe(S.Plus{},63n,p,p),S.sum(64n,p,p)))) ->
  {read(S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),23n))),
     S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n)),
     S.checked_signed(S.Exact{},6n,S.calculate(S.Plus{},False{},S.Exact{},S.word(p),S.word(p)))) ==
   S.word(pair(S.cell(S.row_at(xs,i),23n),S.sum(64n,i,1n),S.sum(64n,p,p))) : S.Value}:
  safe(Nat.is_lt(i,S.rows(xs)),S.safe(S.Plus{},63n,i,1n),S.safe(S.Plus{},63n,p,p),
       S.cell(S.row_at(xs,i),23n),S.sum(64n,i,1n),S.sum(64n,p,p),ok)

def example(+inside: Bool, +i: Nat, yes: T.Active(S.bit(inside)),
            fit: Z.Below(Nat.add(i,1n),Z.weight(63n))) ->
  {permitted(inside,S.safe(S.Plus{},63n,i,1n),True{},0n) == S.bit(True{}) : S.Value}:
  match inside:
    case True{}:
      %P.safe(63n,i,1n,fit) :
        {permitted(True{},S.safe(S.Plus{},63n,i,1n),True{},0n) == permitted(True{},_,True{},0n) : S.Value}
      {==}
    case False{}:
      match yes:
