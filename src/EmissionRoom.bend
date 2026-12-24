import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Fields.bend as F
import ./Emission.bend as X
import ./Leb.bend as D
import ./Narrowing.bend as N
import ./Parts.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAddress.bend as K
import ./SignedConst.bend as V
import ./SignedOp.bend as O
import ./Sleb.bend as T
import ./Token.bend as H

# The caller appends at most 22 bytes before it reads the length again:
# 11 for local.get, 10 and its opcode for the constant, without the
# final opcode. The stated bound of 23 covers that last byte as well.
def digits(+n: Nat, +s: Bool, +x: Nat) -> Z.Below(S.count(T.encode(n,s,x)),1n+n):
  match n:
    case 0n: Unit{}
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      D.space(i,C.word(7n,s,x),B.high(6n,x),T.encode(i,s,q),digits(i,s,q))

def pair_size(+two: Bool, +x: Nat) -> Z.Below(S.count(Bool.pick(List<&2,Nat>,two,O.pair(x),T.bytes(x))),11n):
  match two:
    case True{}: Unit{}
    case False{}: digits(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))

def number_size(+one: Bool, +x: Nat) -> Z.Below(S.count(Bool.pick(List<&2,Nat>,one,[B.low(7n,x)],O.bytes(x))),11n):
  match one:
    case True{}: Unit{}
    case False{}: pair_size(Bool.and(S.lower_bound(13n,x),Z.fits(13n,x)),x)

def constant_size(+x: Nat, +wide: Bool) -> Z.Below(S.count(K.bytes(x,wide)),12n):
  match wide:
    case True{}: number_size(Bool.and(S.lower_bound(6n,x),Z.fits(6n,x)),x)
    case False{}:
      +v = V.wide(x)
      number_size(Bool.and(S.lower_bound(6n,v),Z.fits(6n,v)),v)

def lengths(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {Nat.add(S.count(xs),S.count(ys)) == S.count(S.concat(xs,ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> +rest:
      %lengths(rest,ys) : {1n+Nat.add(S.count(rest),S.count(ys)) == 1n+_ : Nat}
      {==}

def turned(+x: Nat, +y: Nat, +k: Nat) -> {Nat.add(y,Nat.add(k,x)) == Nat.add(k,Nat.add(x,y)) : Nat}:
  %A.swap(Nat.add(k,x),y) : {_ == Nat.add(k,Nat.add(x,y)) : Nat}
  B.associate(k,x,y)

# Appending at most n bytes uses n bytes of the reserved length.
def grown(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +n: Nat, +k: Nat, +cap: Nat, short: Z.Below(S.count(ys),1n+n),
          room: Z.Below(Nat.add(n,Nat.add(k,S.count(xs))),cap)) -> Z.Below(Nat.add(k,S.count(S.concat(xs,ys))),cap):
  %lengths(xs,ys) : Z.Below(Nat.add(k,_),cap)
  %turned(S.count(xs),S.count(ys),k) : Z.Below(_,cap)
  F.reduce(S.count(ys),n,Nat.add(k,S.count(xs)),cap,short,room)

def negated(+h: Bool, no: {Bool.not(h) == True{} : Bool}) -> {h == False{} : Bool}:
  match h:
    case True{}: Equal.sym(Bool,False{},True{},no)
    case False{}: {==}

def below(x: Nat, y: Nat, range: Z.Below(x,y)) -> {Nat.is_lt(x,y) == True{} : Bool}:
  match x y:
    case _ 0n: match range:
    case 0n 1n+j: {==}
    case 1n+i 1n+j: below(i,j,range)

def twice(x: Nat, y: Nat, range: Z.Below(x,y)) -> Z.Below(x,y) & Z.Below(x,y):
  match x y:
    case _ 0n: match range:
    case 0n 1n+j: (Unit{},Unit{})
    case 1n+i 1n+j: twice(i,j,range)

# Keep the width a variable, so that no step expands the limit.
def fits_in(+k: Nat, +extra: Nat, +x: Nat, ranges: Z.Below(x,Z.weight(k)) & Z.Below(x,Z.weight(k))) ->
  {Nat.is_eq(B.extend(k,extra,B.low(1n+k,x)),x) == True{} : Bool}:
  (one,two) = ranges
  +h = Z.high(k,x)
  Equal.sym(Bool,True{},Nat.is_eq(B.extend(k,extra,B.low(1n+k,x)),x),N.restored(k,extra,x,False{},
    negated(h,Equal.trans(Bool,Bool.not(h),Nat.is_lt(x,Z.weight(k)),True{},Z.within(k,x),below(x,Z.weight(k),one))),two))

def fits_at(+k: Nat, +extra: Nat, +x: Nat, range: Z.Below(x,Z.weight(k))) ->
  {Nat.is_eq(B.extend(k,extra,B.low(1n+k,x)),x) == True{} : Bool}:
  fits_in(k,extra,x,twice(x,Z.weight(k),range))

def fits(+x: Nat, range: Z.Below(x,Z.weight(31n))) -> {E.fits(x) == True{} : Bool}:
  fits_at(31n,32n,x,range)

def access_size(+tag: Nat, +slot: Nat) -> Z.Below(S.count(X.instruction(tag,slot)),12n):
  D.size(10n,B.low(64n,slot))

def start(n: Nat, +x: Nat, +cap: Nat, room: Z.Below(Nat.add(n,x),cap)) -> Z.Below(x,cap):
  A.second_addend(n,x,cap,room)

def never(no: {False{} == True{} : Bool}) -> Empty:
  %no : Bool.pick(Type,_,Empty,Unit)
  Unit{}

def sure(b: Bool, ok: H.Active(S.bit(b))) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def inside(x: Nat, y: Nat, small: {Nat.is_lt(x,y) == True{} : Bool}) -> Z.Below(x,y):
  match x y:
    case 0n 0n: Empty.absurd(Empty,never(small))
    case 1n+i 0n: Empty.absurd(Empty,never(small))
    case 0n 1n+j: Unit{}
    case 1n+i 1n+j: inside(i,j,small)

# The length stays a variable here. Bend writes out the limit as soon as
# it compares it with a number that has a known part.
def short(+n: Nat, small: {Bool.not(Z.high(31n,n)) == True{} : Bool}) -> {Nat.is_lt(n,Z.weight(31n)) == True{} : Bool}:
  Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
    Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),small)

def holds(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  sure(b,H.yes(S.bit(b),ok))
