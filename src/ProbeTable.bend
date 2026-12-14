import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Links.bend as L
import ./PathComplete.bend as D
import ./Positive.bend as P
import ./Residue.bend as N
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SignedOrder.bend as O

def parts(-T: Type, a: Bool, b: Bool, ok: A.Truth(Bool.and(a,b)),
          done: A.Truth(a) -> A.Truth(b) -> T) -> T:
  match a:
    case True{}:
      done(Unit{},ok)
    case False{}:
      match ok:

def clear(b: Bool, ok: A.Truth(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      match ok:

def Power(depth: Nat, n: Nat) -> Type:
  &k:Nat -> {n == Z.weight(k) : Nat} & Z.Below(k,depth)

def double(+depth: Nat, +n: Nat, even: A.Truth(Bool.not(B.odd(n))),
           rest: Power(depth,B.half(n))) -> Power(1n+depth,n):
  (+k,eq,bound) = rest
  (1n+k,%B.unwind(n) : {_ == Z.weight(1n+k) : Nat}
   %Equal.sym(Bool,B.odd(n),False{},clear(B.odd(n),even)) :
      {B.push(_,B.half(n)) == Z.weight(1n+k) : Nat}
   %eq : {Z.twice(B.half(n)) == Z.twice(_) : Nat}
   {==},bound)

def exponent(depth: Nat, +n: Nat, ok: A.Truth(S.power_of_two(depth,n))) -> Power(depth,n):
  match depth:
    case 0n:
      match ok:
    case 1n+ +d:
      D.or_case(Power(1n+d,n),Nat.is_eq(n,1n),Bool.and(Bool.not(B.odd(n)),S.power_of_two(d,B.half(n))),ok,
        one => (0n,Q.identical(n,1n,one),Unit{}),
        more => parts(Power(1n+d,n),Bool.not(B.odd(n)),S.power_of_two(d,B.half(n)),more,
          even => half => double(d,n,even,exponent(d,B.half(n),half))))

def positive(+k: Nat) -> Z.Below(Z.weight(k),Z.weight(1n+k)):
  %O.halves(k) : Z.Below(Z.weight(k),_)
  N.below(Z.weight(k),Nat.add(Z.weight(k),Z.weight(k)),
    %Equal.sym(Bool,Nat.is_lt(Z.weight(k),Nat.add(Z.weight(k),Z.weight(k))),True{},
      N.more(Z.weight(k),Z.mask(k))) : A.Truth(_)
    Unit{})

def wider(+k: Nat, +depth: Nat, space: (&d:Nat -> {Nat.add(d,1n+k) == depth : Nat})) ->
  Z.Below(Z.weight(k),Z.weight(depth)):
  (+d,eq) = space
  %eq : Z.Below(Z.weight(k),Z.weight(_))
  P.widen(d,1n+k,Z.weight(k),positive(k))

def small(+k: Nat, +depth: Nat, bound: Z.Below(k,depth)) ->
  Z.Below(Z.weight(k),Z.weight(depth)):
  wider(k,depth,F.gap(1n+k,depth,bound))

def sign(+k: Nat, +n: Nat, fit: Z.Below(n,Z.weight(k))) -> {Z.high(k,n) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(k,n),Nat.is_ge(n,Z.weight(k)),Z.sign_threshold(k,n)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(n,Z.weight(k)),LT{},O.less(n,Z.weight(k),fit)) :
    {Cmp.is_ge(_) == False{} : Bool}
  {==}

def get(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def Hole(+xs: List<&2,List<&2,Nat>>) -> Type:
  &h:Nat -> Z.Below(h,S.rows(xs)) & {get(xs,h) == 0n : Nat}

def lift(row: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, hole: Hole(xs)) -> Hole(row <> xs):
  (h,inside,empty) = hole
  (1n+h,inside,empty)

def vacancy(xs: List<&2,List<&2,Nat>>, ok: A.Truth(S.vacancy(xs))) -> Hole(xs):
  match xs:
    case Nil{}:
      match ok:
    case +row <> +more:
      D.or_case(Hole(row <> more),Nat.is_eq(S.cell(row,0n),0n),S.vacancy(more),ok,
        here => (0n,Unit{},Q.identical(S.cell(row,0n),0n,here)),
        rest => lift(row,more,vacancy(more,rest)))

def within(x: Nat, y: Nat, ok: A.Truth(Nat.is_le(x,y))) -> Z.Below(x,1n+y):
  match x y:
    case 0n _:
      Unit{}
    case 1n+t 0n:
      match ok:
    case 1n+i 1n+j:
      within(i,j,ok)

def Valid(+x: Nat, count: Nat) -> Type:
  {Z.high(31n,x) == False{} : Bool} & Z.Below(x,1n+count)

def reference(xs: List<&2,List<&2,Nat>>, +count: Nat, i: Nat, ok: A.Truth(S.references(xs,count)),
              inside: Z.Below(i,S.rows(xs))) -> Valid(get(xs,i),count):
  match xs i:
    case Nil{} +j:
      Empty.absurd(Valid(get([],j),count),B.impossible(j,inside))
    case +row <> +more 0n:
      +x = S.cell(row,0n)
      parts(Valid(x,count),Bool.not(Z.high(31n,x)),Bool.and(Nat.is_le(x,count),S.references(more,count)),ok,
        fit => both => (clear(Z.high(31n,x),fit),within(x,count,
          Pair.fst(A.Truth(Nat.is_le(x,count)),A.Truth(S.references(more,count)),
            Q.split(Nat.is_le(x,count),S.references(more,count),both)))))
    case +row <> +more 1n+ +j:
      +x = S.cell(row,0n)
      parts(Valid(get(more,j),count),Bool.not(Z.high(31n,x)),Bool.and(Nat.is_le(x,count),S.references(more,count)),ok,
        fit => both => reference(more,count,j,
          Pair.snd(A.Truth(Nat.is_le(x,count)),A.Truth(S.references(more,count)),
            Q.split(Nat.is_le(x,count),S.references(more,count),both)),inside))

def Shape(+xs: List<&2,List<&2,Nat>>, count: Nat) -> Type:
  Power(63n,S.rows(xs)) & Hole(xs) & A.Truth(S.references(xs,count))

def shape(+xs: List<&2,List<&2,Nat>>, +count: Nat,
          ok: {S.bit(S.ready(xs,count)) == S.bit(True{}) : S.Value}) -> Shape(xs,count):
  parts(Shape(xs,count),S.power_of_two(63n,S.rows(xs)),Bool.and(S.vacancy(xs),S.references(xs,count)),
    %Equal.sym(S.Value,S.bit(S.ready(xs,count)),S.bit(True{}),ok) : P.Assert(_)
    Unit{},power => rest =>
    parts(Shape(xs,count),S.vacancy(xs),S.references(xs,count),rest,hole => links =>
      (exponent(63n,S.rows(xs),power),vacancy(xs,hole),links)))
