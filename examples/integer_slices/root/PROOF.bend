import Base
import ./Token.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Guard.bend as H
import ./LAWS.bend as L
import ./Safety.bend as Safety

def pick(lo: Cmp, hi: Cmp, inside: Bool, x: Nat) -> S.Value:
  active = S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)))
  S.choose(active,S.within(inside,S.word(x)),S.word(0n))

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(xs)
  pick(Z.compare(i,0n),Z.compare(i,n),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n))

def guarded(+lo: Cmp, +hi: Cmp, +inside: Bool, +x: Nat, ok: H.Covered(inside,lo,hi)) ->
  {pick(lo,hi,inside,x) == S.word(Bool.pick(Nat,Bool.and(Cmp.is_ge(lo),Cmp.is_lt(hi)),x,0n)) : S.Value}:
  match lo hi inside:
    case LT{} _ _: {==}
    case EQ{} LT{} False{}: match ok:
    case GT{} LT{} False{}: match ok:
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def direct(+yes: Bool, +wide: Nat, +i: Nat, +xs: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(yes),S.word(wide),load(xs,i)) == S.word(Bool.pick(Nat,yes,wide,L.lookup(xs,i))) : S.Value}:
  match yes:
    case True{}: {==}
    case False{}:
      +n = S.rows(xs)
      guarded(Z.compare(i,0n),Z.compare(i,n),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n),H.covered(i,n))

def checked(+yes: Bool, +wide: Nat, +i: Nat, +xs: List<&2,List<&2,Nat>>, +safe: Bool,
            ok: T.Active(S.bit(safe))) ->
  {S.choose(S.bit(yes),S.word(wide),S.bind(S.checked(safe,i),+v =>
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
      S.binary(S.SignedLt{},S.Exact{},v,S.length(S.table(xs)))),
      S.apply(~S.column,S.table(xs),S.apply(~S.pair,v,S.word(0n))),S.word(0n)))) ==
   S.word(Bool.pick(Nat,yes,wide,L.lookup(xs,i))) : S.Value}:
  match safe:
    case True{}: direct(yes,wide,i,xs)
    case False{}: match ok:

def L.root(enc,xs,ok):
  +enc = enc
  +wide = B.extend(31n,32n,enc)
  +safe = S.bound_safe(S.Minus{},63n,True{},1n,wide)
  checked(Cmp.is_ge(Z.compare32(enc,0n)),wide,S.bound_result(S.Minus{},64n,True{},1n,wide),xs,
    safe,T.yes(S.bit(safe),ok))

def Safety.total(enc,xs,ok):
  +enc = enc
  +xs = xs
  (S.Word{L.decode(enc,xs)},L.root(enc,xs,ok))

def Safety.satisfiable():
  (0n,(Nil{},{==}))
