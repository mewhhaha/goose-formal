import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Bits.bend as B
import ./Positive.bend as P
import ./Bounds.bend as A
import ./Entry.bend as E

# Exhibit a concrete failing increment without expanding the signed
# maximum to a unary numeral in the kernel.
def closed(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n: Unit{}
    case 1n+i: closed(i)

def equal(n: Nat) -> {Nat.is_ge(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: equal(i)

def low(+bits: Nat,+x: Nat,fit: Z.Below(x,Z.weight(bits))) -> {Z.high(bits,x) == False{} : Bool}:
  +k = Z.weight(bits)
  %Equal.sym(Bool,Z.high(bits,x),Nat.is_ge(x,k),Z.sign_threshold(bits,x)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(x,k),LT{},O.less(x,k,fit)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def boundary(+k: Nat,+x: Nat,ends: {Nat.add(x,1n) == Z.weight(k) : Nat}) ->
  {Z.high(k,Nat.add(x,1n)) == True{} : Bool}:
  %Equal.sym(Nat,Nat.add(x,1n),Z.weight(k),ends) : {Z.high(k,_) == True{} : Bool}
  Equal.trans(Bool,Z.high(k,Z.weight(k)),Nat.is_ge(Z.weight(k),Z.weight(k)),True{},
    Z.sign_threshold(k,Z.weight(k)),equal(Z.weight(k)))

def edge(+k: Nat,+x: Nat,small: Z.Below(1n+x,Z.weight(k)),one: Z.Below(1n,Z.weight(k)),
         ends: {Nat.add(1n+x,1n) == Z.weight(k) : Nat}) ->
  {S.safe(S.Plus{},k,1n+x,1n) == False{} : Bool}:
  +test = S.test(S.Plus{},k,S.rank(k,1n+x),S.rank(k,1n))
  +sign = Z.high(k,Nat.add(1n+x,1n))
  %Equal.sym(Bool,Z.high(k,1n+x),False{},low(k,1n+x,small)) :
    {Bool.pick(Bool,Bool.or(_,Z.high(k,1n)),test,Bool.not(sign)) == False{} : Bool}
  %Equal.sym(Bool,Z.high(k,1n),False{},low(k,1n,one)) :
    {Bool.pick(Bool,Bool.or(False{},_),test,Bool.not(sign)) == False{} : Bool}
  %Equal.sym(Bool,sign,True{},boundary(k,1n+x,ends)) : {Bool.not(_) == False{} : Bool}
  {==}

def bounded(+k: Nat) ->
  {S.safe(S.Plus{},1n+k,B.low(2n+k,Z.mask(1n+k)),1n) == False{} : Bool}:
  +bits : Nat = 1n+k
  +x = Z.mask(bits)
  %Equal.sym(Nat,B.low(2n+k,x),x,B.recover(2n+k,x,P.extend(bits,x,closed(x)))) :
    {S.safe(S.Plus{},bits,_,1n) == False{} : Bool}
  edge(bits,Z.twice(Z.mask(k)),closed(x),Unit{},A.swap(x,1n))

def reduce(+k: Nat,+x: Nat,at: {1n+k == 63n : Nat},
           proof:{S.safe(S.Plus{},1n+k,B.low(2n+k,x),1n) == False{} : Bool}) ->
  {E.safe(x) == False{} : Bool}:
  %at : {S.safe(S.Plus{},_,B.low(1n+_,x),1n) == False{} : Bool}
  proof

def rejected() -> {E.safe(Z.mask(63n)) == False{} : Bool}:
  reduce(62n,Z.mask(63n),{==},bounded(62n))

def empty() -> {E.entry(Nil{},Nil{},Z.mask(63n)) == S.bit(False{}) : S.Value}:
  E.empty_overflow(Z.mask(63n),rejected())

def oversized(+xs: List<&2,Nat>,+y: Nat,ok: {S.count(xs) == 65n : Nat}) ->
  {E.entry(xs,[y],Z.mask(63n)) == S.bit(False{}) : S.Value}:
  E.oversized_overflow(xs,y,Z.mask(63n),ok,rejected())
