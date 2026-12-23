import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# The eight bytes of a word, each shifted to its place and joined with OR,
# give the word back. The first law adds one field above n known bits.
def seedless(k: Nat, +x: Nat) -> {B.union(B.digits(k,0n),B.digits(k,x)) == B.digits(k,x) : List<&2,Bool>}:
  match k:
    case 0n: {==}
    case 1n+j:
      %seedless(j,B.half(x)) : {B.odd(x) <> B.union(B.digits(j,0n),B.digits(j,B.half(x))) == B.odd(x) <> _ : List<&2,Bool>}
      {==}

def plain(b: Bool) -> {Bool.or(b,False{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def merged(+w: Nat, +a: Nat, +b: Nat) -> Nat:
  B.value(B.union(B.digits(w,a),B.digits(w,b)))

law above:
  for +n: Nat
  for +r: Nat
  for +x: Nat
  for +y: Nat
  {merged(Nat.add(n,r),B.low(n,x),B.shift(n,y)) == B.join(n,B.low(n,x),B.low(r,y)) : Nat}

def above(n,r,x,y):
  match n:
    case 0n:
      %Equal.sym(List<&2,Bool>,B.union(B.digits(r,0n),B.digits(r,y)),B.digits(r,y),seedless(r,y)) :
        {B.value(_) == B.low(r,y) : Nat}
      {==}
    case 1n+k:
      +k = k
      +w = Nat.add(k,r)
      +lo = B.low(k,B.half(x))
      +up = B.shift(k,y)
      +bit = B.odd(x)
      +goal = Nat.add(B.push(bit,lo),Z.twice(B.shift(k,B.low(r,y))))
      %B.low_step(k,x) : {merged(1n+w,_,Z.twice(up)) == Nat.add(_,Z.twice(B.shift(k,B.low(r,y)))) : Nat}
      +a = B.push(bit,lo)
      %Equal.sym(Bool,B.odd(a),bit,M.low_bit(bit,lo)) :
        {B.value(Bool.or(_,B.odd(Z.twice(up))) <> B.union(B.digits(w,B.half(a)),B.digits(w,B.half(Z.twice(up))))) == goal : Nat}
      %Equal.sym(Nat,B.half(a),lo,M.rest(bit,lo)) :
        {B.value(Bool.or(bit,B.odd(Z.twice(up))) <> B.union(B.digits(w,_),B.digits(w,B.half(Z.twice(up))))) == goal : Nat}
      %Equal.sym(Bool,B.odd(Z.twice(up)),False{},B.even(up)) :
        {B.value(Bool.or(bit,_) <> B.union(B.digits(w,lo),B.digits(w,B.half(Z.twice(up))))) == goal : Nat}
      %Equal.sym(Nat,B.half(Z.twice(up)),up,B.halve(up)) :
        {B.value(Bool.or(bit,False{}) <> B.union(B.digits(w,lo),B.digits(w,_))) == goal : Nat}
      %Equal.sym(Bool,Bool.or(bit,False{}),bit,plain(bit)) :
        {B.value(_ <> B.union(B.digits(w,lo),B.digits(w,up))) == goal : Nat}
      %Equal.sym(Nat,B.value(bit <> B.union(B.digits(w,lo),B.digits(w,up))),B.push(bit,merged(w,lo,up)),
          B.prepend(bit,B.union(B.digits(w,lo),B.digits(w,up)))) : {_ == goal : Nat}
      %Equal.sym(Nat,merged(w,lo,up),B.join(k,lo,B.low(r,y)),above(k,r,B.half(x),y)) : {B.push(bit,_) == goal : Nat}
      Equal.sym(Nat,goal,B.push(bit,B.join(k,lo,B.low(r,y))),B.push_add(bit,lo,B.shift(k,B.low(r,y))))

def octet(x: Nat, +k: Nat) -> {S.octet(x,k) == B.low(8n,B.high(k,x)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+n: {==}

law gathered:
  for +n: Nat
  for +s: Nat
  for +x: Nat
  {B.word_or(Nat.add(n,Nat.add(8n,s)),B.low(n,x),
      B.low(Nat.add(n,Nat.add(8n,s)),B.shift(n,S.octet(x,n)))) == B.low(Nat.add(n,8n),x) : Nat}

def gathered(n,s,x):
  +r = Nat.add(8n,s)
  +w = Nat.add(n,r)
  +lo = B.low(n,x)
  +y = B.low(8n,B.high(n,x))
  +goal = B.low(Nat.add(n,8n),x)
  %Equal.sym(Nat,S.octet(x,n),y,octet(x,n)) : {B.word_or(w,lo,B.low(w,B.shift(n,_))) == goal : Nat}
  %Equal.sym(Nat,B.low(w,B.shift(n,y)),B.shift(n,B.low(r,y)),B.low_shift(n,r,y)) : {B.word_or(w,lo,_) == goal : Nat}
  %Equal.sym(Nat,B.low(r,y),y,M.retain(8n,s,B.high(n,x))) : {B.word_or(w,lo,B.shift(n,_)) == goal : Nat}
  %Equal.sym(Nat,B.word_or(w,lo,B.shift(n,y)),merged(w,lo,B.shift(n,y)),B.word_or_bits(w,lo,B.shift(n,y))) :
    {_ == goal : Nat}
  %Equal.sym(Nat,merged(w,lo,B.shift(n,y)),B.join(n,lo,B.low(r,y)),above(n,r,x,y)) : {_ == goal : Nat}
  %Equal.sym(Nat,B.low(r,y),y,M.retain(8n,s,B.high(n,x))) : {B.join(n,lo,_) == goal : Nat}
  B.split(n,8n,x)

# One trip of the loop in float_bits, for the byte that starts at bit n.
def add(+n: Nat, +word: Nat, +x: Nat) -> Nat:
  B.word_or(64n,word,B.low(64n,B.shift(n,S.octet(x,n))))

def trips(+x: Nat) -> Nat:
  add(56n,add(48n,add(40n,add(32n,add(24n,add(16n,add(8n,add(0n,0n,x),x),x),x),x),x),x),x)

law joined:
  for +x: Nat
  {trips(x) == B.low(64n,x) : Nat}

def joined(x):
  +goal = B.low(64n,x)
  %Equal.sym(Nat,add(0n,0n,x),B.low(8n,x),gathered(0n,56n,x)) :
    {add(56n,add(48n,add(40n,add(32n,add(24n,add(16n,add(8n,_,x),x),x),x),x),x),x) == goal : Nat}
  %Equal.sym(Nat,add(8n,B.low(8n,x),x),B.low(16n,x),gathered(8n,48n,x)) :
    {add(56n,add(48n,add(40n,add(32n,add(24n,add(16n,_,x),x),x),x),x),x) == goal : Nat}
  %Equal.sym(Nat,add(16n,B.low(16n,x),x),B.low(24n,x),gathered(16n,40n,x)) :
    {add(56n,add(48n,add(40n,add(32n,add(24n,_,x),x),x),x),x) == goal : Nat}
  %Equal.sym(Nat,add(24n,B.low(24n,x),x),B.low(32n,x),gathered(24n,32n,x)) :
    {add(56n,add(48n,add(40n,add(32n,_,x),x),x),x) == goal : Nat}
  %Equal.sym(Nat,add(32n,B.low(32n,x),x),B.low(40n,x),gathered(32n,24n,x)) :
    {add(56n,add(48n,add(40n,_,x),x),x) == goal : Nat}
  %Equal.sym(Nat,add(40n,B.low(40n,x),x),B.low(48n,x),gathered(40n,16n,x)) :
    {add(56n,add(48n,_,x),x) == goal : Nat}
  %Equal.sym(Nat,add(48n,B.low(48n,x),x),B.low(56n,x),gathered(48n,8n,x)) :
    {add(56n,_,x) == goal : Nat}
  %Equal.sym(Nat,add(56n,B.low(56n,x),x),B.low(64n,x),gathered(56n,0n,x)) :
    {_ == goal : Nat}
  {==}

# The source computes each shift count from the loop index. Keep the eight
# counts apart from the word, so that no trip repeats earlier arithmetic.
def count(+p: S.Policy, +i: Nat) -> S.Value:
  S.apply(~S.narrow,S.word(6n),S.checked_signed(p,6n,S.binary(S.SignedMul{False{}},p,S.word(i),S.word(8n))))

def trip(+p: S.Policy, +x: Nat, +i: Nat, +n: S.Value, +word: S.Value) -> S.Value:
  byte = S.widen_unsigned(S.apply(~S.index,S.float_bytes(S.f64(x)),S.word(i)))
  S.bind(S.binary(S.BitOr{64n},p,word,S.binary(S.ShiftLeft{64n},p,byte,n)),+v => v)

def chain(+p: S.Policy, +x: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, +e: S.Value, +f: S.Value, +g: S.Value, +h: S.Value) -> S.Value:
  trip(p,x,7n,h,trip(p,x,6n,g,trip(p,x,5n,f,trip(p,x,4n,e,trip(p,x,3n,d,trip(p,x,2n,c,trip(p,x,1n,b,trip(p,x,0n,a,S.word(0n)))))))))

def loop(+p: S.Policy, +x: Nat) -> S.Value:
  chain(p,x,count(p,0n),count(p,1n),count(p,2n),count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n))

def exact(+x: Nat) -> {loop(S.Exact{},x) == S.word(trips(x)) : S.Value}:
  +p : S.Policy = S.Exact{}
  +goal = S.word(trips(x))
  %Equal.sym(S.Value,count(p,0n),S.word(0n),{==}) :
    {chain(p,x,_,count(p,1n),count(p,2n),count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,1n),S.word(8n),{==}) :
    {chain(p,x,S.word(0n),_,count(p,2n),count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,2n),S.word(16n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),_,count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,3n),S.word(24n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),_,count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,4n),S.word(32n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),_,count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,5n),S.word(40n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),_,count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,6n),S.word(48n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),S.word(40n),_,count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,7n),S.word(56n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),S.word(40n),S.word(48n),_) == goal : S.Value}
  {==}

def modulo(+x: Nat, +m: Nat) -> {loop(S.Modulo{m},x) == S.word(trips(x)) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +goal = S.word(trips(x))
  %Equal.sym(S.Value,count(p,0n),S.word(0n),{==}) :
    {chain(p,x,_,count(p,1n),count(p,2n),count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,1n),S.word(8n),{==}) :
    {chain(p,x,S.word(0n),_,count(p,2n),count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,2n),S.word(16n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),_,count(p,3n),count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,3n),S.word(24n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),_,count(p,4n),count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,4n),S.word(32n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),_,count(p,5n),count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,5n),S.word(40n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),_,count(p,6n),count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,6n),S.word(48n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),S.word(40n),_,count(p,7n)) == goal : S.Value}
  %Equal.sym(S.Value,count(p,7n),S.word(56n),{==}) :
    {chain(p,x,S.word(0n),S.word(8n),S.word(16n),S.word(24n),S.word(32n),S.word(40n),S.word(48n),_) == goal : S.Value}
  {==}
