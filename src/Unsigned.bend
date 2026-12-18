import Base
import ./SignedOrder.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Divide.bend as Q
import ./Division.bend as D
import ./Quotient.bend as H
import ./Remainder.bend as R
import ./Positive.bend as P

# A zero unsigned divisor always traps. The two successful operations
# read the quotient and the residue of the same division.
law unsigned:
  for +residue: Bool
  for +x: Nat
  for +y: Nat
  {S.unsigned_divide(residue,x,y) ==
   R.value(D.machine(residue,True{},0n,False{},False{},x,y)) : S.Value}

def unsigned(residue,x,y):
  match residue y:
    case True{} 0n: {==}
    case False{} 0n: {==}
    case True{} 1n+m: {==}
    case False{} 1n+m: {==}

def word(v: S.Value) -> Nat:
  match v:
    case S.Good{S.Word{x}}: x
    case _: 0n

def equal(+x: Nat,+y: Nat,p: {S.word(x) == S.word(y) : S.Value}) -> {x == y : Nat}:
  %p : {x == word(_) : Nat}
  {==}

def signs(+k: Nat,+x: Nat,+m: Nat,+a: Bool,+b: Bool,
          p: {a == False{} : Bool},q: {b == False{} : Bool}) ->
  {R.value(D.source(True{},False{},0n,a,b,S.absolute_at(k,a,x),S.absolute_at(k,b,1n+m))) ==
   S.unsigned_divide(True{},x,1n+m) : S.Value}:
  +y : Nat = 1n+m
  %Equal.sym(Bool,a,False{},p) :
    {R.value(D.source(True{},False{},0n,_,b,S.absolute_at(k,_,x),S.absolute_at(k,b,y))) ==
     S.unsigned_divide(True{},x,y) : S.Value}
  %Equal.sym(Bool,b,False{},q) :
    {R.value(D.source(True{},False{},0n,False{},_,x,S.absolute_at(k,_,y))) ==
     S.unsigned_divide(True{},x,y) : S.Value}
  %Equal.sym(D.Answer,D.source(True{},False{},0n,False{},False{},x,y),
    D.machine(True{},True{},0n,False{},False{},x,y),H.direct(True{},m,0n,x)) :
    {R.value(_) == S.unsigned_divide(True{},x,y) : S.Value}
  {==}

def mod_value(+k: Nat,+x: Nat,+m: Nat,p: {Z.high(k,x) == False{} : Bool},
              q: {Z.high(k,1n+m) == False{} : Bool},small: Z.Below(1n+m,Z.weight(k))) ->
  {R.observed(k,x,1n+m) == S.unsigned_divide(True{},x,1n+m) : S.Value}:
  +y : Nat = 1n+m
  %Equal.sym(S.Value,R.observed(k,x,y),R.expected(k,x,Z.high(k,y),R.magnitude(k,y)),
    R.verified(k,x,y,P.extend(k,y,small))) :
    {_ == S.unsigned_divide(True{},x,y) : S.Value}
  signs(k,x,m,Z.high(k,x),Z.high(k,y),p,q)

def positive_at(+k: Nat,+x: Nat,+y: Nat,p: {Z.high(k,x) == False{} : Bool},
                q: {Z.high(k,y) == False{} : Bool},small: Z.Below(y,Z.weight(k))) ->
  {R.observed(k,x,y) == S.unsigned_divide(True{},x,y) : S.Value}:
  match y:
    case 0n: {==}
    case 1n++m: mod_value(k,x,m,p,q,small)

def split(+k: Nat,+y: Nat,p: {Z.high(k,y) == False{} : Bool}) ->
  {Z.high(k,y) == False{} : Bool} & Z.Below(y,Z.weight(k)):
  %p : {Z.high(k,y) == _ : Bool} & O.Half(_,Z.weight(k),y)
  ({==},O.sign(k,y))

def result_at(+k: Nat,+x: Nat,+y: Nat,p: {Z.high(k,x) == False{} : Bool},
              bounds: {Z.high(k,y) == False{} : Bool} & Z.Below(y,Z.weight(k))) ->
  {R.observed(k,x,y) == S.unsigned_divide(True{},x,y) : S.Value}:
  (q,small) = bounds
  positive_at(k,x,y,p,q,small)

def safe(+k: Nat,+x: Nat,+y: Nat,p: {Z.high(k,x) == False{} : Bool},q: {Z.high(k,y) == False{} : Bool}) ->
  {R.observed(k,x,y) == S.unsigned_divide(True{},x,y) : S.Value}:
  result_at(k,x,y,p,split(k,y,q))

def positive_mod(+x: Nat,+y: Nat,p: {Q.sign(x) == False{} : Bool},q: {Q.sign(y) == False{} : Bool}) ->
  {S.remainder(x,y) == S.unsigned_divide(True{},x,y) : S.Value}:
  %Equal.sym(Nat,S.adjust(S.rem_signed(x,y),y),R.correct(63n,S.rem_signed(x,y),Q.magnitude(y)),
    R.correction(S.rem_signed(x,y),y)) :
    {S.checked(Bool.not(Nat.is_eq(y,0n)),_) == S.unsigned_divide(True{},x,y) : S.Value}
  safe(63n,x,y,p,q)

def clear(+k: Nat,n: Nat) -> {S.signed_bits(1n+k,False{},n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+i: {==}

def divide(+k: Nat,+x: Nat,+y: Nat,+a: Bool,+b: Bool,
           p: {a == False{} : Bool},q: {b == False{} : Bool}) ->
  {S.signed_bits(1n+k,Bool.xor(a,b),Nat.div(S.absolute_at(k,a,x),S.absolute_at(k,b,y))) ==
   Nat.div(x,y) : Nat}:
  %Equal.sym(Bool,a,False{},p) :
    {S.signed_bits(1n+k,Bool.xor(_,b),Nat.div(S.absolute_at(k,_,x),S.absolute_at(k,b,y))) ==
     Nat.div(x,y) : Nat}
  %Equal.sym(Bool,b,False{},q) :
    {S.signed_bits(1n+k,Bool.xor(False{},_),Nat.div(x,S.absolute_at(k,_,y))) == Nat.div(x,y) : Nat}
  clear(k,Nat.div(x,y))

def positive_div(+x: Nat,+m: Nat,p: {Q.sign(x) == False{} : Bool},
                 q: {Q.sign(1n+m) == False{} : Bool}) ->
  {S.quotient(x,1n+m) == Nat.div(x,1n+m) : Nat}:
  match x:
    case 0n: {==}
    case 1n++i:
      divide(63n,1n+i,1n+m,Q.sign(1n+i),Q.sign(1n+m),p,q)

def signed(residue: Bool,+x: Nat,+d: Nat) -> Nat:
  match residue:
    case True{}: S.adjust(S.rem_signed(x,d),d)
    case False{}: S.quotient(x,d)

def checked(+x: Nat,+y: Nat,+b: Bool,
            eq: {S.checked(Bool.not(b),x) == S.checked(Bool.not(b),y) : S.Value},
            ok: {b == False{} : Bool}) ->
  {x == y : Nat}:
  equal(x,y,
    %ok : {S.checked(Bool.not(_),x) == S.checked(Bool.not(_),y) : S.Value}
    eq)

def result(+x: Nat,+y: Nat,p: {Q.sign(x) == False{} : Bool},
           q: {Q.sign(y) == False{} : Bool},ok: {Nat.is_eq(y,0n) == False{} : Bool}) ->
  {signed(True{},x,y) == S.unsigned_result(True{},x,y) : Nat}:
  checked(signed(True{},x,y),S.unsigned_result(True{},x,y),Nat.is_eq(y,0n),positive_mod(x,y,p,q),ok)

def positive(+residue: Bool,+x: Nat,+m: Nat,p: {Q.sign(x) == False{} : Bool},
             q: {Q.sign(1n+m) == False{} : Bool}) ->
  {signed(residue,x,1n+m) == S.unsigned_result(residue,x,1n+m) : Nat}:
  match residue:
    case True{}:
      result(x,1n+m,p,q,{==})
    case False{}: positive_div(x,m,p,q)

def pick(b: Bool,+x: Nat,+y: Nat,p: {x == y : Nat}) ->
  {Bool.pick(Nat,b,y,x) == y : Nat}:
  match b:
    case True{}: {==}
    case False{}: p

# A lower-bound comparison against a nonnegative literal implies
# that the dividend is nonnegative on the successful branch.
def branch(+s: Bool,+residue: Bool,+x: Nat,+m: Nat,+lo: Nat,p: {Q.sign(x) == s : Bool},
           q: {Q.sign(1n+m) == False{} : Bool}) ->
  {Bool.pick(Nat,Cmp.is_lt(Z.order(s,False{},x,lo)),S.unsigned_result(residue,x,1n+m),
             signed(residue,x,1n+m)) == S.unsigned_result(residue,x,1n+m) : Nat}:
  match s:
    case True{}: {==}
    case False{}:
      pick(Cmp.is_lt(Nat.cmp(x,lo)),signed(residue,x,1n+m),S.unsigned_result(residue,x,1n+m),
        positive(residue,x,m,p,q))

def guarded(+residue: Bool,+x: Nat,+m: Nat,+lo: Nat,h: {Q.sign(lo) == False{} : Bool},
            q: {Q.sign(1n+m) == False{} : Bool}) ->
  {Bool.pick(Nat,Cmp.is_lt(Z.compare(x,lo)),S.unsigned_result(residue,x,1n+m),
             signed(residue,x,1n+m)) == S.unsigned_result(residue,x,1n+m) : Nat}:
  %Equal.sym(Bool,Q.sign(lo),False{},h) :
    {Bool.pick(Nat,Cmp.is_lt(Z.order(Q.sign(x),_,x,lo)),S.unsigned_result(residue,x,1n+m),
               signed(residue,x,1n+m)) == S.unsigned_result(residue,x,1n+m) : Nat}
  branch(Q.sign(x),residue,x,m,lo,{==},q)
