import Base
import ./Model.bend as Model
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Narrowing.bend as N
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def accept(+flag: Bool, +x: Nat, ok: T.Active(S.bit(flag))) ->
  {S.within(flag,S.word(x)) == S.word(x) : S.Value}:
  match flag:
    case True{}:
      {==}
    case False{}:
      match ok:

def cast(+x: Nat, ok: {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}) ->
  {S.cast32(S.Exact{},S.word(x)) == S.word(B.low(32n,x)) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(x)),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),N.signed32(x)) :
    {S.within(_,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}
  accept(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),B.low(32n,x),
    T.yes(S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)),ok))

def fits(+x: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)

def payload(t: S.Value) -> S.Value:
  +none = S.boundary(False{},32n)
  +zero = S.word(0n)
  +k = S.word(17n)
  S.apply(~S.row_cell,zero,S.apply(~S.row_cell,zero,S.apply(~S.row_cell,k,S.apply(~S.row_cell,t,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.Good{S.PendingRow{Nil{}}}))))))))))))))

def L.identifier(xs,t,ok):
  +t = t
  +xs = xs
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(t)),S.word(B.low(32n,t)),cast(t,ok)) :
    {S.apply(~S.pair,S.word(S.rows(xs)),S.apply(~S.push_row,S.table(xs),payload(_))) == S.Good{L.inserted(xs,17n,t)} : S.Value}
  {==}

def Safety.total(xs,t,ok):
  +xs = xs
  +t = t
  (L.inserted(xs,17n,t),L.identifier(xs,t,ok))

def Safety.satisfiable():
  (Nil{},(2n,{==}))

def forward(+flag: Bool, +result: S.Value, ok: T.Active(S.bit(flag))) ->
  {S.choose(S.bit(flag),result,S.Fault{}) == result : S.Value}:
  match flag:
    case True{}: {==}
    case False{}: match ok:

def Safety.calls(xs,t,ok):
  +t = t
  forward(fits(t),Model.run(xs,t),T.yes(S.bit(fits(t)),ok))
