import Base
import ./Positive.bend as P
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def select(+miss: Bool, +n: Nat) ->
  {S.choose(S.bit(miss),S.word(0n),S.word(n)) == S.word(Bool.pick(Nat,miss,0n,n)) : S.Value}:
  match miss:
    case True{}:
      {==}
    case False{}:
      {==}

def enabled(a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(b),S.bit(False{}))

def safe(+inside: Bool, +fits: Bool, negative: Bool,
         +tag: Nat, +id: Nat, +flags: Nat, +shift: Nat,
         sign: {S.bit(Bool.not(Z.high(31n,id))) == S.bit(fits) : S.Value},
         ok: T.Active(enabled(inside,fits))) ->
  {S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(tag)),
    S.within(Bool.or(fits,negative),S.word(B.low(32n,id)))),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(flags)),
      S.word(shift)),S.word(3n))) ==
    S.word(Bool.pick(Nat,Nat.is_ne(tag,id),0n,B.masked(32n,B.high(shift,flags),3n))) : S.Value}:
  match inside fits:
    case True{} True{}:
      %Equal.sym(Nat,B.low(32n,id),id,B.recover(32n,id,P.extend(31n,id,P.below(31n,id,sign)))) :
        {S.choose(S.bit(Nat.is_ne(tag,_)),S.word(0n),S.word(B.masked(32n,B.high(shift,flags),3n))) ==
          S.word(Bool.pick(Nat,Nat.is_ne(tag,id),0n,B.masked(32n,B.high(shift,flags),3n))) : S.Value}
      select(Nat.is_ne(tag,id),B.masked(32n,B.high(shift,flags),3n))
    case True{} False{}:
      match ok:
    case False{} _:
      match ok:

def L.read(xs,id,shift,ok):
  +xs = xs
  +id = id
  +shift = shift
  +a = Nat.is_lt(id,S.rows(xs))
  +b = Bool.not(Z.high(31n,id))
  +row = S.row_at(xs,id)
  +lo = B.low(32n,id)
  safe(a,b,Nat.is_eq(B.extend(31n,32n,lo),id),
    S.cell(row,24n),id,S.cell(row,25n),B.low(5n,shift),{==},
    T.yes(G.eval(Requires.entry(),C.inputs(xs,id,shift),S.Exact{}),ok))

def Safety.total(xs,id,shift,ok):
  +xs = xs
  +id = id
  +shift = shift
  (S.Word{L.flags(S.row_at(xs,id),id,shift)},L.read(xs,id,shift,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,{==})))
