import Base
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

def split(+a: Bool, +b: Bool, ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) ->
  {S.bit(a) == S.bit(True{}) : S.Value} & {S.bit(b) == S.bit(True{}) : S.Value}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: match ok:
    case False{} _: match ok:

def build(+xs: List<&2,List<&2,Nat>>, k: S.Value, t: S.Value) -> S.Value:
  +none = S.boundary(False{},32n)
  +zero = S.word(0n)
  row = S.apply(~S.row_cell,zero,S.apply(~S.row_cell,zero,S.apply(~S.row_cell,k,S.apply(~S.row_cell,t,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,S.apply(~S.row_cell,none,
    S.Good{S.PendingRow{Nil{}}}))))))))))))))
  S.apply(~S.pair,S.word(S.rows(xs)),S.apply(~S.push_row,S.table(xs),row))

def checked(+xs: List<&2,List<&2,Nat>>, +k: Nat, +t: Nat,
            valid: {S.bit(fits(k)) == S.bit(True{}) : S.Value} & {S.bit(fits(t)) == S.bit(True{}) : S.Value}) ->
  {build(xs,S.cast32(S.Exact{},S.word(k)),S.cast32(S.Exact{},S.word(t))) == S.Good{L.inserted(xs,k,t)} : S.Value}:
  (ka,ta) = valid
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(k)),S.word(B.low(32n,k)),cast(k,ka)) :
    {build(xs,_,S.cast32(S.Exact{},S.word(t))) == S.Good{L.inserted(xs,k,t)} : S.Value}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(t)),S.word(B.low(32n,t)),cast(t,ta)) :
    {build(xs,S.word(B.low(32n,k)),_) == S.Good{L.inserted(xs,k,t)} : S.Value}
  {==}

def L.append_node(xs,k,t,ok):
  +xs = xs
  +k = k
  +t = t
  checked(xs,k,t,split(fits(k),fits(t),T.yes(S.choose(S.bit(fits(k)),S.bit(fits(t)),S.bit(False{})),ok)))

def Safety.total(xs,k,t,ok):
  +xs = xs
  +k = k
  +t = t
  (L.inserted(xs,k,t),L.append_node(xs,k,t,ok))

def Safety.satisfiable():
  (Nil{},(1n,(2n,{==})))
