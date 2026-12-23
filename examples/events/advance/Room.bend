import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Fields.bend as F
import ./LAWS.bend as L
import ./Leb.bend as D
import ./Narrowing.bend as N
import ./Parts.bend as P
import ./Residue.bend as R
import ./Resize.bend as Z2
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAddress.bend as K
import ./SignedConst.bend as V
import ./SignedOp.bend as O
import ./Sleb.bend as T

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

def turned(+x: Nat, +y: Nat, +k: Nat) -> {Nat.add(y,Nat.add(k,x)) == Nat.add(k,Nat.add(x,y)) : Nat}:
  %A.swap(Nat.add(k,x),y) : {_ == Nat.add(k,Nat.add(x,y)) : Nat}
  B.associate(k,x,y)

# Appending at most n bytes uses n bytes of the reserved length.
def grown(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +n: Nat, +k: Nat, +cap: Nat, short: Z.Below(S.count(ys),1n+n),
          room: Z.Below(Nat.add(n,Nat.add(k,S.count(xs))),cap)) -> Z.Below(Nat.add(k,S.count(S.concat(xs,ys))),cap):
  %Z2.total(xs,ys) : Z.Below(Nat.add(k,_),cap)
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

def access_size(+tag: Nat, +slot: Nat) -> Z.Below(S.count(L.instruction(tag,slot)),12n):
  D.size(10n,B.low(64n,slot))

# The code length before the final access still fits an event's offset.
def summed(+code: List<&2,Nat>, +cursor: Nat, +amount: Nat, +wide: Bool, +cap: Nat, room: Z.Below(Nat.add(23n,S.count(code)),cap)) ->
  Z.Below(S.count(L.summed(code,cursor,amount,wide)),cap):
  +a = S.concat(code,L.instruction(32n,cursor))
  +b = S.concat(a,K.bytes(amount,wide))
  grown(b,[K.opcode(wide)],1n,0n,cap,Unit{},
    grown(a,K.bytes(amount,wide),11n,1n,cap,constant_size(amount,wide),
      grown(code,L.instruction(32n,cursor),11n,12n,cap,access_size(32n,cursor),room)))

def start(n: Nat, +x: Nat, +cap: Nat, room: Z.Below(Nat.add(n,x),cap)) -> Z.Below(x,cap):
  A.second_addend(n,x,cap,room)

def never(no: {False{} == True{} : Bool}) -> Empty:
  %no : Bool.pick(Type,_,Empty,Unit)
  Unit{}
