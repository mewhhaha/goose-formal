import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Links.bend as L
import ./Mask.bend as M
import ./Positive.bend as P
import ./ProbeTable.bend as T
import ./Residue.bend as N
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as H

def reset(k: Nat) -> {B.low(k,Z.weight(k)) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      +x = Z.weight(j)
      %B.low_step(j,Z.twice(x)) : {_ == 0n : Nat}
      %Equal.sym(Bool,B.odd(Z.twice(x)),False{},B.even(x)) :
        {B.push(_,B.low(j,B.half(Z.twice(x)))) == 0n : Nat}
      %Equal.sym(Nat,B.half(Z.twice(x)),x,B.halve(x)) : {Z.twice(B.low(j,_)) == 0n : Nat}
      %reset(j) : {Z.twice(B.low(j,x)) == Z.twice(_) : Nat}
      {==}

def same(x: Nat, y: Nat, a: Z.Below(x,1n+y), b: Z.Below(y,1n+x)) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+ +j:
      Empty.absurd({0n == 1n+j : Nat},B.impossible(j,b))
    case 1n+ +i 0n:
      Empty.absurd({1n+i == 0n : Nat},B.impossible(i,a))
    case 1n+ +i 1n+ +j:
      %same(i,j,a,b) : {1n+i == 1n+_ : Nat}
      {==}

def stay(+k: Nat, +i: Nat, small: Z.Below(i,Z.mask(k)) & Z.Below(i,Z.mask(k))) ->
  {B.low(k,1n+i) == N.tick(Z.mask(k),i) : Nat}:
  (p,q) = small
  %Equal.sym(Nat,N.tick(Z.mask(k),i),1n+i,F.forward(Z.mask(k),i,p)) : {B.low(k,1n+i) == _ : Nat}
  B.recover(k,1n+i,q)

def successor(+k: Nat, +i: Nat, inside: Z.Below(i,Z.weight(k))) ->
  {B.low(k,1n+i) == N.tick(Z.mask(k),i) : Nat}:
  +m = Z.mask(k)
  F.compare({B.low(k,1n+i) == N.tick(m,i) : Nat},1n+i,m,
    ok => stay(k,i,C.twice(i,m,ok)),
    end => %same(m,i,end,inside) : {B.low(k,1n+_) == N.tick(m,_) : Nat}
           %Equal.sym(Nat,N.tick(m,m),0n,N.reset(m)) : {B.low(k,1n+m) == _ : Nat}
           reset(k))

def masked(+k: Nat, +w: Nat, +i: Nat, inside: Z.Below(i,Z.weight(k)),
           extra: (&d:Nat -> {Nat.add(d,k) == w : Nat})) ->
  {B.masked(w,1n+i,Z.mask(k)) == N.tick(Z.mask(k),i) : Nat}:
  (+d,eq) = extra
  %eq : {B.masked(_,1n+i,Z.mask(k)) == N.tick(Z.mask(k),i) : Nat}
  %A.swap(k,d) : {B.masked(_,1n+i,Z.mask(k)) == N.tick(Z.mask(k),i) : Nat}
  %Equal.sym(Nat,B.masked(Nat.add(k,d),1n+i,Z.mask(k)),B.low(k,1n+i),M.low_mask(k,d,1n+i)) :
    {_ == N.tick(Z.mask(k),i) : Nat}
  successor(k,i,inside)

def increment(w: Nat, i: Nat) -> S.Value:
  S.calculate_at(w,S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))

def plus_one(+w: Nat, +i: Nat, fits: Z.Below(1n+i,Z.weight(w))) ->
  {increment(w,i) == S.word(1n+i) : S.Value}:
  %A.swap(i,1n) : {increment(w,i) == S.word(_) : S.Value}
  P.exact(w,i,1n,C.twice(Nat.add(i,1n),Z.weight(w),
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : Z.Below(_,Z.weight(w))
    fits))

def advance(+w: Nat, m: Nat, i: Nat) -> S.Value:
  S.binary(S.BitAnd{1n+w},S.Exact{},increment(w,i),S.word(m))

# Signed addition occurs before masking. Its largest result is the
# capacity, which is still strictly below the sign weight.
law step:
  for +w: Nat
  for +k: Nat
  for +i: Nat
  for capacity: Z.Below(k,w)
  for inside: Z.Below(i,Z.weight(k))
  {advance(w,Z.mask(k),i) == S.word(N.tick(Z.mask(k),i)) : S.Value}

def step(w,k,i,capacity,inside):
  +w = w
  +k = k
  +i = i
  +m = Z.mask(k)
  L.twice(Z.Below(k,w),{advance(w,m,i) == S.word(N.tick(m,i)) : S.Value},
    C.twice(k,w,capacity),p => q =>
    L.twice(Z.Below(i,Z.weight(k)),{advance(w,m,i) == S.word(N.tick(m,i)) : S.Value},
      C.twice(i,Z.weight(k),inside),a => b =>
      %Equal.sym(S.Value,increment(w,i),S.word(1n+i),plus_one(w,i,
        H.grow(1n+i,1n+Z.weight(k),Z.weight(w),a,T.small(k,w,p)))) :
        {S.binary(S.BitAnd{1n+w},S.Exact{},_,S.word(m)) == S.word(N.tick(m,i)) : S.Value}
      %masked(k,1n+w,i,b,F.gap(k,1n+w,A.weaken(k,1n+w,A.weaken(k,w,q)))) :
        {S.word(B.masked(1n+w,1n+i,m)) == S.word(_) : S.Value}
      {==}))
