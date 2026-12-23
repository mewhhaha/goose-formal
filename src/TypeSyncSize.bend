import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Residue.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./TypeIndex.bend as X
import ./TypeLinkResult.bend as R
import ./TypeSync.bend as Y
import ./TypeSyncResult.bend as K

def empty(k: Nat) -> {Z.high(k,0n) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+i: {==}

def halves(x: Nat) -> {Z.quotient(Z.twice(x),0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Nat,Z.quotient(Z.twice(p),1n),1n+Z.quotient(Z.twice(p),0n),Z.bump(Z.twice(p),0n)) : {_ == 1n+p : Nat}
      %Equal.sym(Nat,Z.quotient(Z.twice(p),0n),p,halves(p)) : {1n+_ == 1n+p : Nat}
      {==}

# Doubling a number moves its highest bit up by one.
def high(+k: Nat, x: Nat) -> {Z.high(1n+k,Z.twice(x)) == Z.high(k,x) : Bool}:
  match x:
    case 0n: Equal.sym(Bool,Z.high(k,0n),False{},empty(k))
    case 1n+ +p: %Equal.sym(Nat,Z.quotient(Z.twice(1n+p),0n),1n+p,halves(1n+p)) : {Z.high(k,_) == Z.high(k,1n+p) : Bool} {==}

def doubled(+k: Nat, +x: Nat, low: {Z.high(k,x) == False{} : Bool}) -> {Z.high(1n+k,Z.twice(x)) == False{} : Bool}:
  Equal.trans(Bool,Z.high(1n+k,Z.twice(x)),Z.high(k,x),False{},high(k,x),low)

def twice(+n: Nat) -> {Nat.mul(2n,n) == Z.twice(n) : Nat}:
  %Equal.sym(Nat,Nat.add(n,0n),n,A.right_zero(n)) : {Nat.add(n,_) == Z.twice(n) : Nat}
  O.double(n)

def wrapped(+n: Nat, +x: Nat, low: {Z.high(n,x) == False{} : Bool}) -> {Nat.mod(x,Z.weight(n)) == x : Nat}:
  Q.exact(Z.mask(n),x,E.below(n,x,low))

def multiplied(+k: Nat, +n: Nat, low: {Z.high(k,Z.twice(n)) == False{} : Bool}) -> {S.multiply(k,2n,n) == Z.twice(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Nat,Nat.mul(2n,1n+p),Z.twice(1n+p),twice(1n+p)) : {Nat.mod(_,Z.weight(k)) == Z.twice(1n+p) : Nat}
      wrapped(k,Z.twice(1n+p),low)

def bounded(+k: Nat, +p: Nat, low: {Z.high(k,1n+p) == False{} : Bool}, fits: {Z.high(k,Z.twice(1n+p)) == False{} : Bool}) ->
  {S.product_limit(k,Bool.xor(False{},Z.high(k,1n+p)),Nat.mul(2n,S.absolute(Z.high(k,1n+p),1n+p))) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(k,1n+p),False{},low) : {S.product_limit(k,Bool.xor(False{},_),Nat.mul(2n,S.absolute(_,1n+p))) == True{} : Bool}
  %Equal.sym(Nat,Nat.mul(2n,1n+p),Z.twice(1n+p),twice(1n+p)) : {Bool.not(Z.high(k,_)) == True{} : Bool}
  %Equal.sym(Bool,Z.high(k,Z.twice(1n+p)),False{},fits) : {Bool.not(_) == True{} : Bool}
  {==}

def fitted(+n: Nat, low: {Z.high(63n,n) == False{} : Bool}, fits: {Z.high(63n,Z.twice(n)) == False{} : Bool}) ->
  {S.product_fits(2n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +p: bounded(63n,p,low,fits)

# The checked product of the loop test is exact for few enough types.
def product(+n: Nat, low: {Z.high(63n,n) == False{} : Bool}, +fits: {Z.high(63n,Z.twice(n)) == False{} : Bool}) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.word(n)) == S.word(Z.twice(n)) : S.Value}:
  %Equal.sym(Nat,S.multiply(64n,2n,n),Z.twice(n),multiplied(64n,n,E.next(63n,Z.twice(n),fits))) :
    {S.checked(S.product_fits(2n,n),_) == S.word(Z.twice(n)) : S.Value}
  %Equal.sym(Bool,S.product_fits(2n,n),True{},fitted(n,low,fits)) : {S.checked(_,Z.twice(n)) == S.word(Z.twice(n)) : S.Value}
  {==}

# Two words without a sign bit compare like naturals.
def unsigned(+x: Nat, +y: Nat, left: {Z.high(63n,x) == False{} : Bool}, right: {Z.high(63n,y) == False{} : Bool}) ->
  {Z.compare(x,y) == Nat.cmp(x,y) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,x),False{},left) : {Z.order(_,Z.high(63n,y),x,y) == Nat.cmp(x,y) : Cmp}
  %Equal.sym(Bool,Z.high(63n,y),False{},right) : {Z.order(False{},_,x,y) == Nat.cmp(x,y) : Cmp}
  {==}

def shifted(+x: Nat, low: {Z.high(64n,Z.twice(x)) == False{} : Bool}) ->
  {S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)) == S.word(Z.twice(x)) : S.Value}:
  %Equal.sym(Nat,B.low(64n,Z.twice(x)),Z.twice(x),E.bits(64n,Z.twice(x),low)) : {S.word(_) == S.word(Z.twice(x)) : S.Value}
  {==}

def reached(y: Nat, +j: Nat) -> {Nat.add(Z.twice(y),j) == Nat.add(y,Nat.add(y,j)) : Nat}:
  match y:
    case 0n: {==}
    case 1n+ +w:
      %Equal.sym(Nat,Nat.add(w,1n+Nat.add(w,j)),1n+Nat.add(w,Nat.add(w,j)),A.right_succ(w,Nat.add(w,j))) : {2n+Nat.add(Z.twice(w),j) == 1n+_ : Nat}
      %reached(w,j) : {2n+Nat.add(Z.twice(w),j) == 2n+_ : Nat} {==}

def past(a: Nat, n: Nat, ok: {Nat.is_lt(a,n) == False{} : Bool}) -> {Nat.is_lt(1n+a,n) == False{} : Bool}:
  match a n:
    case _ 0n: {==}
    case 0n 1n+m: R.conflict({Nat.is_lt(0n,m) == False{} : Bool},Equal.sym(Bool,True{},False{},ok))
    case 1n+b 1n+m: past(b,m,ok)

def beyond(z: Nat, +a: Nat, +n: Nat, ok: {Nat.is_lt(a,n) == False{} : Bool}) -> {Nat.is_lt(Nat.add(z,a),n) == False{} : Bool}:
  match z:
    case 0n: ok
    case 1n+ +w: past(Nat.add(w,a),n,beyond(w,a,n,ok))

# One doubling makes up for one visit less.
def visit(+w: Nat, +j: Nat, +n: Nat, ok: {Nat.is_lt(Nat.add(1n+w,1n+j),n) == False{} : Bool}) ->
  {Nat.is_lt(Nat.add(Z.twice(1n+w),j),n) == False{} : Bool}:
  +y : Nat = 1n+w
  %Equal.sym(Nat,Nat.add(Z.twice(y),j),Nat.add(y,Nat.add(y,j)),reached(y,j)) : {Nat.is_lt(_,n) == False{} : Bool}
  %A.right_succ(w,Nat.add(y,j)) : {Nat.is_lt(_,n) == False{} : Bool}
  beyond(w,1n+Nat.add(y,j),n,%A.right_succ(y,j) : {Nat.is_lt(_,n) == False{} : Bool} ok)

def scaled(y: Nat, n: Nat) -> {Nat.is_lt(Z.twice(y),Z.twice(n)) == Nat.is_lt(y,n) : Bool}:
  match y n:
    case 0n 0n: {==}
    case 0n 1n+m: {==}
    case 1n+w 0n: {==}
    case 1n+w 1n+m: scaled(w,m)

def step(less: Bool, +stop: Nat, +go: Nat, +more: S.Value, next: {less == True{} : Bool} -> {more == S.word(go) : S.Value}) ->
  {S.choose(S.bit(less),more,S.word(stop)) == S.word(Bool.pick(Nat,less,go,stop)) : S.Value}:
  match less:
    case True{}: next({==})
    case False{}: {==}

def visited(+t: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +more: S.Value, +same: {S.rows(t) == n : Nat}, +few: {Z.high(30n,n) == False{} : Bool},
            +left: {Z.high(63n,x) == False{} : Bool}) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(x),S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.length(S.table(t)))),more,S.word(x)) ==
   S.choose(S.bit(Nat.is_lt(x,Z.twice(n))),more,S.word(x)) : S.Value}:
  +top = Z.twice(n)
  +goal = S.choose(S.bit(Nat.is_lt(x,top)),more,S.word(x))
  +right : {Z.high(63n,top) == False{} : Bool} = E.above(32n,31n,top,doubled(30n,n,few))
  %Equal.sym(Nat,S.rows(t),n,same) : {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(x),S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.word(_))),more,S.word(x)) == goal : S.Value}
  %Equal.sym(S.Value,S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.word(n)),S.word(top),product(n,E.above(33n,30n,n,few),right)) :
    {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(x),_),more,S.word(x)) == goal : S.Value}
  %Equal.sym(Cmp,Z.compare(x,top),Nat.cmp(x,top),unsigned(x,top,left,right)) : {S.choose(S.bit(Cmp.is_lt(_)),more,S.word(x)) == goal : S.Value}
  {==}

def stops(+n: Nat, +y: Nat, +enough: {Nat.is_lt(Nat.add(y,0n),n) == False{} : Bool}) ->
  {Nat.is_lt(Z.twice(y),Z.twice(n)) == False{} : Bool}:
  %Equal.sym(Bool,Nat.is_lt(Z.twice(y),Z.twice(n)),Nat.is_lt(y,n),scaled(y,n)) : {_ == False{} : Bool}
  %A.right_zero(y) : {Nat.is_lt(_,n) == False{} : Bool} enough

# The doubling loop stops by itself at the first size with two buckets
# for every type. It never leaves the range of an u32.
def sizes(k: Nat, +t: List<&2,List<&2,Nat>>, +n: Nat, +w: Nat, +same: {S.rows(t) == n : Nat}, +few: {Z.high(30n,n) == False{} : Bool},
          +fits: {Z.high(32n,Z.twice(1n+w)) == False{} : Bool}, +enough: {Nat.is_lt(Nat.add(1n+w,k),n) == False{} : Bool}) ->
  {X.sizes(1n+k,S.Exact{},S.table(t),S.word(Z.twice(1n+w))) == S.word(Y.capacity(k,n,Z.twice(1n+w))) : S.Value}:
  match k:
    case 0n:
      +x = Z.twice(1n+w)
      +more = S.chain(S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)), +v => X.sizes(0n,S.Exact{},S.table(t),v))
      %Equal.sym(S.Value,X.sizes(1n,S.Exact{},S.table(t),S.word(x)),S.choose(S.bit(Nat.is_lt(x,Z.twice(n))),more,S.word(x)),
        visited(t,n,x,more,same,few,E.above(31n,32n,x,fits))) : {_ == S.word(x) : S.Value}
      %Equal.sym(Bool,Nat.is_lt(x,Z.twice(n)),False{},stops(n,1n+w,enough)) : {S.choose(S.bit(_),more,S.word(x)) == S.word(x) : S.Value}
      {==}
    case 1n+ +j:
      +x = Z.twice(1n+w)
      +more = S.chain(S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)), +v => X.sizes(1n+j,S.Exact{},S.table(t),v))
      %Equal.sym(S.Value,X.sizes(2n+j,S.Exact{},S.table(t),S.word(x)),S.choose(S.bit(Nat.is_lt(x,Z.twice(n))),more,S.word(x)),
        visited(t,n,x,more,same,few,E.above(31n,32n,x,fits))) : {_ == S.word(Y.capacity(1n+j,n,x)) : S.Value}
      step(Nat.is_lt(x,Z.twice(n)),x,Y.capacity(j,n,Z.twice(x)),more,less =>
        +room : {Z.high(32n,Z.twice(x)) == False{} : Bool} = doubled(31n,x,K.shrunk(31n,x,Z.twice(n),less,doubled(30n,n,few)))
        %Equal.sym(S.Value,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)),S.word(Z.twice(x)),shifted(x,E.above(32n,32n,Z.twice(x),room))) :
          {S.chain(_, +v => X.sizes(1n+j,S.Exact{},S.table(t),v)) == S.word(Y.capacity(j,n,Z.twice(x))) : S.Value}
        sizes(j,t,n,1n+Z.twice(w),same,few,room,visit(w,j,n,enough)))

# The facts about the chosen capacity.
def Fits(+n: Nat, +c: Nat) -> Data:
  +Sigma<{Z.high(32n,c) == False{} : Bool}, _ => +Sigma<{Nat.is_lt(0n,c) == True{} : Bool}, _ => {Nat.is_lt(c,Z.twice(n)) == False{} : Bool}>>

def chosen(less: Bool, +n: Nat, +go: Nat, +stop: Nat, +same: {Nat.is_lt(stop,Z.twice(n)) == less : Bool},
           next: {less == True{} : Bool} -> Fits(n,go), last: {less == False{} : Bool} -> Fits(n,stop)) -> Fits(n,Bool.pick(Nat,less,go,stop)):
  match less:
    case True{}: next({==})
    case False{}: last({==})

def capacity(k: Nat, +n: Nat, +w: Nat, +few: {Z.high(30n,n) == False{} : Bool},
             +fits: {Z.high(32n,Z.twice(1n+w)) == False{} : Bool}, +enough: {Nat.is_lt(Nat.add(1n+w,k),n) == False{} : Bool}) ->
  Fits(n,Y.capacity(k,n,Z.twice(1n+w))):
  match k:
    case 0n: (fits,({==},stops(n,1n+w,enough)))
    case 1n+ +j:
      +x = Z.twice(1n+w)
      chosen(Nat.is_lt(x,Z.twice(n)),n,Y.capacity(j,n,Z.twice(x)),x,{==},
        less => capacity(j,n,1n+Z.twice(w),few,doubled(31n,x,K.shrunk(31n,x,Z.twice(n),less,doubled(30n,n,few))),visit(w,j,n,enough)),
        more => (fits,({==},more)))
