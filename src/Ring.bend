import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Links.bend as L
import ./Refine.bend as R
import ./Residue.bend as N
import ./Signed.bend as Z

# The modulus is 1+m. tick advances one position, wrapping m to zero.
# The path includes both ends. d counts the edges, not the reads.
def Reach(d: Nat, +m: Nat, +i: Nat, h: Nat) -> Type:
  match d:
    case 0n:
      Z.Below(i,1n+m) & {i == h : Nat}
    case 1n+t:
      Z.Below(i,1n+m) & Reach(t,m,N.tick(m,i),h)

def Route(+m: Nat, i: Nat, h: Nat) -> Type:
  &d:Nat -> Z.Below(d,1n+m) & Reach(d,m,i,h)

def compare(-P: Type, x: Nat, y: Nat,
            before: Z.Below(x,1n+y) -> P, after: Z.Below(y,x) -> P) -> P:
  match x y:
    case 0n _:
      before(Unit{})
    case 1n+s 0n:
      after(Unit{})
    case 1n+s 1n+t:
      compare(P,s,t,before,after)

def later(+i: Nat, +j: Nat, proof: (&d:Nat -> {Nat.add(d,i) == j : Nat})) ->
  (&d:Nat -> {Nat.add(d,1n+i) == 1n+j : Nat}):
  (+d,eq) = proof
  (d,%eq : {Nat.add(d,1n+i) == 1n+_ : Nat}
   A.right_succ(d,i))

def gap(x: Nat, y: Nat, ok: Z.Below(x,1n+y)) ->
  (&d:Nat -> {Nat.add(d,x) == y : Nat}):
  match x y:
    case 0n +j:
      (j,A.right_zero(j))
    case 1n+i 0n:
      Empty.absurd((&d:Nat -> {Nat.add(d,1n+i) == 0n : Nat}),B.impossible(i,ok))
    case 1n+ +i 1n+ +j:
      later(i,j,gap(i,j,ok))

def forward(+m: Nat, +i: Nat, inside: Z.Below(i,m)) -> {N.tick(m,i) == 1n+i : Nat}:
  %N.smaller(i,m,inside) : {N.tick(m,i) == Bool.pick(Nat,_,1n+i,0n) : Nat}
  {==}

def step(+d: Nat, +i: Nat, +h: Nat, diff: {Nat.add(1n+d,i) == h : Nat}) ->
  {Nat.add(d,1n+i) == h : Nat}:
  %diff : {Nat.add(d,1n+i) == _ : Nat}
  A.right_succ(d,i)

def left(+d: Nat, +i: Nat, +h: Nat, +m: Nat, diff: {Nat.add(d,i) == h : Nat},
         bound: Z.Below(h,1n+m)) -> Z.Below(i,1n+m):
  A.second_addend(d,i,1n+m,%Equal.sym(Nat,Nat.add(d,i),h,diff) : Z.Below(_,1n+m)
    bound)

def push(+d: Nat, +m: Nat, +i: Nat, +h: Nat, smaller: Z.Below(i,m),
         rest: Reach(d,m,1n+i,h)) -> Reach(1n+d,m,i,h):
  L.twice(Z.Below(i,m),Reach(1n+d,m,i,h),C.twice(i,m,smaller),p => q =>
    (A.weaken(i,m,p),%Equal.sym(Nat,N.tick(m,i),1n+i,forward(m,i,q)) : Reach(d,m,_,h)
     rest))

def linear(d: Nat, +m: Nat, +i: Nat, +h: Nat,
           diff: {Nat.add(d,i) == h : Nat}, bound: Z.Below(h,1n+m)) -> Reach(d,m,i,h):
  match d:
    case 0n:
      %Equal.sym(Nat,i,h,diff) : Reach(0n,m,_,h)
      (bound,{==})
    case 1n+ +k:
      L.twice(Z.Below(h,1n+m),Reach(1n+k,m,i,h),C.twice(h,1n+m,bound),a => b =>
      L.twice({Nat.add(k,1n+i) == h : Nat},Reach(1n+k,m,i,h),
        R.duplicate(Nat,Nat.add(k,1n+i),h,step(k,i,h,diff)),p => q =>
        push(k,m,i,h,left(k,1n+i,h,m,p,a),linear(k,m,1n+i,h,q,b))))

def wrap(d: Nat, +m: Nat, +i: Nat, +h: Nat,
         diff: {Nat.add(d,i) == m : Nat}, bound: Z.Below(h,1n+m)) ->
  Reach(1n+Nat.add(d,h),m,i,h):
  match d:
    case 0n:
      %Equal.sym(Nat,i,m,diff) : Reach(1n+h,m,_,h)
      (N.self(m),%Equal.sym(Nat,N.tick(m,m),0n,N.reset(m)) : Reach(h,m,_,h)
       linear(h,m,0n,h,A.right_zero(h),bound))
    case 1n+ +k:
      L.twice({Nat.add(k,1n+i) == m : Nat},Reach(2n+Nat.add(k,h),m,i,h),
        R.duplicate(Nat,Nat.add(k,1n+i),m,step(k,i,m,diff)),p => q =>
        push(1n+Nat.add(k,h),m,i,h,left(k,1n+i,m,m,p,N.self(m)),wrap(k,m,1n+i,h,q,bound)))

def ahead(+m: Nat, +i: Nat, +h: Nat, bound: Z.Below(h,1n+m),
          distance: (&d:Nat -> {Nat.add(d,i) == h : Nat})) -> Route(m,i,h):
  (+d,diff) = distance
  L.twice(Z.Below(h,1n+m),Route(m,i,h),C.twice(h,1n+m,bound),a => b =>
    L.twice({Nat.add(d,i) == h : Nat},Route(m,i,h),R.duplicate(Nat,Nat.add(d,i),h,diff),p => q =>
      (d,A.first_addend(d,i,1n+m,%Equal.sym(Nat,Nat.add(d,i),h,p) : Z.Below(_,1n+m)
         a),linear(d,m,i,h,q,b))))

def behind(+m: Nat, +i: Nat, +h: Nat, bound: Z.Below(h,1n+m), smaller: Z.Below(h,i),
           distance: (&d:Nat -> {Nat.add(d,i) == m : Nat})) -> Route(m,i,h):
  (+d,diff) = distance
  L.twice({Nat.add(d,i) == m : Nat},Route(m,i,h),R.duplicate(Nat,Nat.add(d,i),m,diff),p => q =>
    (1n+Nat.add(d,h),%p : Z.Below(Nat.add(d,h),_)
      A.offset_below(d,h,i,smaller),wrap(d,m,i,h,q,bound)))

# Moving forward from any initial bucket reaches any specified hole
# before revisiting the initial bucket. No assumption on the hash.
law circuit:
  for +m: Nat
  for +i: Nat
  for +h: Nat
  for first: Z.Below(i,1n+m)
  for last: Z.Below(h,1n+m)
  Route(m,i,h)

def circuit(m,i,h,first,last):
  +m = m
  +i = i
  +h = h
  L.twice(Z.Below(h,1n+m),Route(m,i,h),C.twice(h,1n+m,last),a => b =>
    compare(Route(m,i,h),i,h,
      lo => ahead(m,i,h,a,gap(i,h,lo)),
      hi => behind(m,i,h,b,hi,gap(i,m,first))))
