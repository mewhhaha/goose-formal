import Base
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

def enabled(a: Bool, b: Bool, c: Bool) -> S.Value:
  S.choose(S.bit(a),S.choose(S.bit(b),S.bit(c),S.bit(False{})),S.bit(False{}))

def safe(+inside: Bool, +fits: Bool, +small: Bool, negative: Bool,
         +tag: Nat, +id: Nat, +flags: Nat, +shift: Nat,
         ok: T.Active(enabled(inside,fits,small))) ->
  {S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(tag)),
    S.within(Bool.or(fits,negative),S.word(id))),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(flags)),
      S.apply(~S.narrow,S.word(5n),S.within(small,S.word(shift)))),S.word(3n))) ==
    S.word(Bool.pick(Nat,Nat.is_ne(tag,id),0n,B.masked(32n,B.high(B.low(5n,shift),flags),3n))) : S.Value}:
  match inside fits small:
    case True{} True{} True{}:
      select(Nat.is_ne(tag,id),B.masked(32n,B.high(B.low(5n,shift),flags),3n))
    case True{} True{} False{}:
      match ok:
    case True{} False{} _:
      match ok:
    case False{} _ _:
      match ok:

def test(+a: Bool, +b: Bool, +x: Nat, ok: T.Active(enabled(a,b,Nat.is_lt(x,32n)))) ->
  T.Active(enabled(a,b,Bool.not(Z.high(5n,x)))):
  %Equal.sym(Bool,Bool.not(Z.high(5n,x)),Nat.is_lt(x,32n),Z.within(5n,x)) : T.Active(enabled(a,b,_))
  ok

def L.read(xs,id,shift,ok):
  +xs = xs
  +id = id
  +shift = shift
  +a = Nat.is_lt(id,S.rows(xs))
  +b = Bool.not(Z.high(31n,id))
  +row = S.row_at(xs,id)
  +lo = B.low(32n,id)
  safe(a,b,Bool.not(Z.high(5n,shift)),Nat.is_eq(B.extend(31n,32n,lo),id),
    S.cell(row,24n),lo,S.cell(row,25n),shift,
    test(a,b,shift,T.yes(G.eval(Requires.entry(),C.inputs(xs,id,shift),S.Exact{}),ok)))

def Safety.total(xs,id,shift,ok):
  +xs = xs
  +id = id
  +shift = shift
  (S.Word{L.flags(S.row_at(xs,id),id,shift)},L.read(xs,id,shift,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,{==})))
