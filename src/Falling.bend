import Base
import ./Arithmetic.bend as D
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Positive.bend as P
import ./Recursion.bend as Rec
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# Facts about a number that a loop takes one from in some of its rounds. The
# number may become negative. Its distance to the least signed word is never
# below the rounds that are left, so no step can overflow.
def room(+k: Nat, +n: Nat, +x: Nat) -> Bool:
  Bool.and(Nat.is_le(n,S.rank(k,x)),Bool.not(Z.high(1n+k,x)))

# The width stays behind a name, because a check must not unfold its weight.
def Room(+n: Nat, +x: Nat) -> Data:
  +Sigma<Nat, k => +Sigma<{63n == k : Nat}, _ => Rec.Yes(room(k,n,x))>>

# Facts about an index that falls by one in every round. It is below the
# rounds that are left, and those are at most one more than the table has rows.
def falling(n: Nat, +x: Nat, +size: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +r: Bool.and(Nat.is_le(x,r),Nat.is_le(r,size))

def Falling(+n: Nat, +x: Nat, +size: Nat) -> Data:
  Rec.Yes(falling(n,x,size))

# The same facts behind the test that the index is above the end of the loop.
def above(+r: Nat, x: Nat, +size: Nat) -> Bool:
  match x:
    case 0n: False{}
    case 1n+ +w: falling(1n+r,1n+w,size)

def Above(+r: Nat, +x: Nat, +size: Nat) -> Data:
  Rec.Yes(above(r,x,size))

def Turn(inside: Cmp, +r: Nat, +x: Nat, +size: Nat) -> Data:
  match inside:
    case GT{}: Above(r,x,size)
    case _: Unit

def first(p: Bool, q: Bool, ok: Rec.Yes(Bool.and(p,q))) -> Rec.Yes(p):
  match p:
    case True{}: {==}
    case False{}: ok

def second(p: Bool, q: Bool, ok: Rec.Yes(Bool.and(p,q))) -> Rec.Yes(q):
  match p:
    case True{}: ok
    case False{}: Empty.absurd(Rec.Yes(q),Rec.never(ok))

def join(p: Bool, q: Bool, a: Rec.Yes(p), b: Rec.Yes(q)) -> Rec.Yes(Bool.and(p,q)):
  match p:
    case True{}: b
    case False{}: a

def below(x: Nat, y: Nat, ok: Rec.Yes(Nat.is_lt(x,y))) -> Z.Below(x,y):
  match x y:
    case 0n 0n: Rec.never(ok)
    case 1n+i 0n: Rec.never(ok)
    case 0n 1n+j: Unit{}
    case 1n+i 1n+j: below(i,j,ok)

def most(+x: Nat, +y: Nat, ok: Rec.Yes(Nat.is_le(x,y))) -> Z.Below(x,1n+y):
  below(x,1n+y,%Equal.sym(Bool,Nat.is_lt(x,1n+y),Nat.is_le(x,y),Z.closed(x,y)) : Rec.Yes(_) ok)

def least(+x: Nat, +y: Nat, fit: Z.Below(x,1n+y)) -> Rec.Yes(Nat.is_le(x,y)):
  T.le(x,y,fit)

def move(h: Nat, +w: Nat) -> {Nat.add(Nat.add(h,1n),w) == Nat.add(h,1n+w) : Nat}:
  match h:
    case 0n: {==}
    case 1n+i: %move(i,w) : {1n+Nat.add(Nat.add(i,1n),w) == 1n+_ : Nat} {==}

# With w the rank of the result, one more than w is the rank of x.
def equation(+k: Nat, +x: Nat, +w: Nat, one: Z.Below(1n,Z.weight(k)), eq: {1n+w == S.rank(k,x) : Nat}) ->
  M.Equation(S.Minus{},k,S.rank(k,x),S.rank(k,1n),w):
  +h = Z.weight(k)
  %eq : {Nat.add(S.rank(k,1n),w) == Nat.add(_,h) : Nat}
  %Equal.sym(Nat,S.rank(k,1n),Nat.add(h,1n),P.rank(k,1n,one)) : {Nat.add(_,w) == Nat.add(1n+w,h) : Nat}
  %A.swap(h,1n+w) : {Nat.add(Nat.add(h,1n),w) == _ : Nat}
  move(h,w)

def exact_in(+k: Nat, +x: Nat, +w: Nat, one: Z.Below(1n,Z.weight(k)), +eq: {1n+w == S.rank(k,x) : Nat},
             a: Z.Below(x,Z.weight(1n+k)), b: Z.Below(x,Z.weight(1n+k))) -> Rec.Yes(S.safe(S.Minus{},k,x,1n)):
  %M.correct(S.Minus{},k,x,1n,a) : Rec.Yes(_)
  M.complete(S.Minus{},k,S.rank(k,x),S.rank(k,1n),w,
    B.lower(w,Z.weight(1n+k),%Equal.sym(Nat,1n+w,S.rank(k,x),eq) : Z.Below(_,Z.weight(1n+k)) O.fits(k,x,b)),
    equation(k,x,w,one,eq))

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+i: i

def cancel(h: Nat, +a: Nat, +b: Nat, eq: {Nat.add(h,a) == Nat.add(h,b) : Nat}) -> {a == b : Nat}:
  match h:
    case 0n: eq
    case 1n+ +i:
      cancel(i,a,b,%eq : {Nat.add(i,a) == pred(_) : Nat} {==})

def fits(+x: Nat, +k: Nat, fit: Z.Below(x,Z.weight(k))) -> Rec.Yes(Bool.not(Z.high(k,x))):
  %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) : Rec.Yes(_)
  R.smaller(x,Z.weight(k),fit)

def narrow(+k: Nat, +x: Nat, ok: Rec.Yes(Bool.not(Z.high(k,x)))) -> Z.Below(x,Z.weight(k)):
  below(x,Z.weight(k),%Z.within(k,x) : Rec.Yes(_) ok)

def level(+k: Nat, +n: Nat, +x: Nat, ok: Rec.Yes(room(k,n,x))) -> Rec.Yes(Nat.is_le(n,S.rank(k,x))):
  first(Nat.is_le(n,S.rank(k,x)),Bool.not(Z.high(1n+k,x)),ok)

def word(+k: Nat, +n: Nat, +x: Nat, ok: Rec.Yes(room(k,n,x))) -> Z.Below(x,Z.weight(1n+k)):
  narrow(1n+k,x,second(Nat.is_le(n,S.rank(k,x)),Bool.not(Z.high(1n+k,x)),ok))

def kept(+k: Nat, +r: Nat, +x: Nat, +ok: Rec.Yes(room(k,1n+r,x))) -> Rec.Yes(room(k,r,x)):
  join(Nat.is_le(r,S.rank(k,x)),Bool.not(Z.high(1n+k,x)),
    least(r,S.rank(k,x),B.lower(r,1n+S.rank(k,x),most(1n+r,S.rank(k,x),level(k,1n+r,x,ok)))),
    fits(x,1n+k,word(k,1n+r,x,ok)))

# One less than the rank, which is not zero when a round is left.
def lesser(+r: Nat, u: Nat, ok: Rec.Yes(Nat.is_le(1n+r,u))) -> {1n+pred(u) == u : Nat}:
  match u:
    case 0n: Empty.absurd({1n+pred(0n) == 0n : Nat},Rec.never(ok))
    case 1n+ +w: {==}

def down(+k: Nat, +x: Nat) -> Nat:
  S.difference(1n+k,x,1n)

def exact(+k: Nat, +r: Nat, +x: Nat, one: Z.Below(1n,Z.weight(k)), +ok: Rec.Yes(room(k,1n+r,x))) ->
  Rec.Yes(S.safe(S.Minus{},k,x,1n)):
  exact_in(k,x,pred(S.rank(k,x)),one,lesser(r,S.rank(k,x),level(k,1n+r,x,ok)),word(k,1n+r,x,ok),word(k,1n+r,x,ok))

# The distance itself falls by one.
def fallen(+k: Nat, +x: Nat, +w: Nat, +u: Nat, one: Z.Below(1n,Z.weight(k)), +eq: {1n+w == S.rank(k,x) : Nat},
           result: M.Equation(S.Minus{},k,S.rank(k,x),S.rank(k,1n),u)) -> {u == w : Nat}:
  +h = Z.weight(k)
  %cancel(h,1n+u,1n+w,
    %Equal.sym(Nat,Nat.add(h,1n+w),Nat.add(1n+w,h),A.swap(h,1n+w)) : {Nat.add(h,1n+u) == _ : Nat}
    %move(h,u) : {_ == Nat.add(1n+w,h) : Nat}
    %P.rank(k,1n,one) : {Nat.add(_,u) == Nat.add(1n+w,h) : Nat}
    %Equal.sym(Nat,1n+w,S.rank(k,x),eq) : {Nat.add(S.rank(k,1n),u) == Nat.add(_,h) : Nat}
    result) : {u == pred(_) : Nat}
  {==}

def true(+b: Bool, ok: Rec.Yes(b)) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_)
  Unit{}

def stepped(+k: Nat, +r: Nat, +x: Nat, one: Z.Below(1n,Z.weight(k)) & Z.Below(1n,Z.weight(k)),
            big: Z.Below(1n,Z.weight(1n+k)), +ok: Rec.Yes(room(k,1n+r,x))) -> Rec.Yes(room(k,r,down(k,x))):
  (a,b) = one
  +u = S.rank(k,x)
  join(Nat.is_le(r,S.rank(k,down(k,x))),Bool.not(Z.high(1n+k,down(k,x))),
    %Equal.sym(Nat,S.rank(k,down(k,x)),pred(u),
      fallen(k,x,pred(u),S.rank(k,down(k,x)),a,lesser(r,u,level(k,1n+r,x,ok)),
        M.sound(S.Minus{},k,x,1n,word(k,1n+r,x,ok),big,true(S.safe(S.Minus{},k,x,1n),exact(k,r,x,b,ok))))) : Rec.Yes(Nat.is_le(r,_))
    %Equal.sym(Nat,1n+pred(u),u,lesser(r,u,level(k,1n+r,x,ok))) : Rec.Yes(Nat.is_le(1n+r,_))
    level(k,1n+r,x,ok),
    fits(down(k,x),1n+k,D.fits(S.Minus{},1n+k,x,1n,word(k,1n+r,x,ok))))

# A nonnegative word has room for as many rounds as a loop over a table takes.
def small(+k: Nat, +x: Nat, clear: {Z.high(k,x) == False{} : Bool}) -> Z.Below(x,Z.weight(k)):
  P.below(k,x,
    %Equal.sym(Bool,Z.high(k,x),False{},clear) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})

def roomy(+k: Nat, +n: Nat, +x: Nat, fit: Z.Below(n,Z.weight(k)), low: Z.Below(x,Z.weight(k)) & Z.Below(x,Z.weight(k))) ->
  Rec.Yes(room(k,1n+n,x)):
  (p,q) = low
  join(Nat.is_le(1n+n,S.rank(k,x)),Bool.not(Z.high(1n+k,x)),
    %Equal.sym(Nat,S.rank(k,x),Nat.add(Z.weight(k),x),P.rank(k,x,p)) : Rec.Yes(Nat.is_le(1n+n,_))
    least(1n+n,Nat.add(Z.weight(k),x),A.room(n,Z.weight(k),x,fit)),
    fits(x,1n+k,P.extend(k,x,q)))

def one(k: Nat, e: {63n == k : Nat}) -> Z.Below(1n,Z.weight(k)):
  %e : Z.Below(1n,Z.weight(_))
  Unit{}

# The entry of a loop, whose rounds are one more than the rows of a table.
def entry(+k: Nat, +e: {63n == k : Nat}, +size: Nat, +x: Nat,
          +rows: {Z.high(k,size) == False{} : Bool}, +clear: {Z.high(k,x) == False{} : Bool}) -> Room(1n+size,x):
  (k,e,roomy(k,size,x,small(k,size,rows),(small(k,x,clear),small(k,x,clear))))

def begin(+size: Nat, +x: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +clear: {Z.high(63n,x) == False{} : Bool}) ->
  Room(1n+size,x):
  entry(63n,{==},size,x,rows,clear)

def keep(+r: Nat, +x: Nat, ok: Room(1n+r,x)) -> Room(r,x):
  (+k,rest) = ok
  (e,p) = rest
  (k,e,kept(k,r,x,p))

def safe(+r: Nat, +x: Nat, ok: Room(1n+r,x)) -> {S.safe(S.Minus{},63n,x,1n) == True{} : Bool}:
  (+k,rest) = ok
  (+e,p) = rest
  %Equal.sym(Nat,63n,k,e) : {S.safe(S.Minus{},_,x,1n) == True{} : Bool}
  exact(k,r,x,one(k,e),p)

def step(+r: Nat, +x: Nat, ok: Room(1n+r,x)) -> Room(r,S.difference(64n,x,1n)):
  (+k,rest) = ok
  (+e,p) = rest
  %Equal.sym(Nat,63n,k,e) : Room(r,S.difference(1n+_,x,1n))
  (k,e,stepped(k,r,x,(one(k,e),one(k,e)),P.extend(k,1n,one(k,e)),p))

# The index of a loop starts at most at the length of its table.
def order(s: Bool, t: Bool, +x: Nat, +y: Nat, p: {s == False{} : Bool}, q: {t == False{} : Bool}) ->
  {Z.order(s,t,x,y) == Nat.cmp(x,y) : Cmp}:
  match s t:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}: Empty.absurd({Z.order(True{},False{},x,y) == Nat.cmp(x,y) : Cmp},Rec.never(Equal.sym(Bool,True{},False{},p)))
    case False{} True{}: Empty.absurd({Z.order(False{},True{},x,y) == Nat.cmp(x,y) : Cmp},Rec.never(Equal.sym(Bool,True{},False{},q)))

def plain(+x: Nat, +y: Nat, p: {Z.high(63n,x) == False{} : Bool}, q: {Z.high(63n,y) == False{} : Bool}) ->
  {Z.compare(x,y) == Nat.cmp(x,y) : Cmp}:
  order(Z.high(63n,x),Z.high(63n,y),x,y,p,q)

def same(+n: Nat) -> Rec.Yes(Nat.is_le(n,n)):
  T.le(n,n,R.self(n))

def start(+size: Nat, +x: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +clear: {Z.high(63n,x) == False{} : Bool},
          limit: {Cmp.is_le(Z.compare(x,size)) == True{} : Bool}) -> Falling(1n+size,x,size):
  join(Nat.is_le(x,size),Nat.is_le(size,size),
    %plain(x,size,clear,rows) : Rec.Yes(Cmp.is_le(_))
    limit,same(size))

# Behind the test, the index is not zero.
def later(c: Cmp, +r: Nat, +i: Nat, +size: Nat, ok: Rec.Yes(falling(1n+r,1n+i,size))) -> Turn(c,r,1n+i,size):
  match c:
    case GT{}: ok
    case LT{}: Unit{}
    case EQ{}: Unit{}

def beyond(x: Nat, t: Nat, +r: Nat, +size: Nat, ok: Rec.Yes(falling(1n+r,x,size))) -> Turn(Nat.cmp(x,t),r,x,size):
  match x t:
    case 0n 0n: Unit{}
    case 0n 1n+j: Unit{}
    case 1n+ +i 0n: ok
    case 1n+ +i 1n+j: later(Nat.cmp(i,j),r,i,size,ok)

def flat(b: Bool, ok: Rec.Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},Rec.never(ok))

# A number up to the length of a table is not negative either.
def positive(+k: Nat, +x: Nat, +y: Nat, +size: Nat, rows: {Z.high(k,size) == False{} : Bool},
             a: Rec.Yes(Nat.is_le(x,y)), b: Rec.Yes(Nat.is_le(y,size))) -> {Z.high(k,x) == False{} : Bool}:
  flat(Z.high(k,x),fits(x,k,
    T.grow(x,1n+size,Z.weight(k),T.grow(x,1n+y,1n+size,most(x,y,a),most(y,size,b)),small(k,size,rows))))

def turn(+r: Nat, +x: Nat, +t: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool},
         +low: {Z.high(63n,t) == False{} : Bool}, +ok: Falling(1n+r,x,size)) -> Turn(Z.compare(x,t),r,x,size):
  %Equal.sym(Cmp,Z.compare(x,t),Nat.cmp(x,t),plain(x,t,
    positive(63n,x,r,size,rows,first(Nat.is_le(x,r),Nat.is_le(r,size),ok),second(Nat.is_le(x,r),Nat.is_le(r,size),ok)),low)) :
    Turn(_,r,x,size)
  beyond(x,t,r,size,ok)

# One less than an index that is not zero.
def whole(n: Nat, +w: Nat) -> {S.difference(n,w,0n) == w : Nat}:
  match w:
    case 0n: {==}
    case 1n+i: {==}

def deeper(r: Nat, +w: Nat, +size: Nat, +ok: Rec.Yes(falling(1n+r,1n+w,size))) -> Rec.Yes(falling(r,w,size)):
  match r:
    case 0n: ok
    case 1n+ +q:
      join(Nat.is_le(w,q),Nat.is_le(q,size),first(Nat.is_le(w,q),Nat.is_le(1n+q,size),ok),
        least(q,size,B.lower(q,1n+size,most(1n+q,size,second(Nat.is_le(w,q),Nat.is_le(1n+q,size),ok)))))

def again(+r: Nat, x: Nat, +size: Nat, ok: Above(r,x,size)) -> Falling(r,S.difference(64n,x,1n),size):
  match x:
    case 0n: Empty.absurd(Falling(r,S.difference(64n,0n,1n),size),Rec.never(ok))
    case 1n+ +w:
      %Equal.sym(Nat,S.difference(64n,w,0n),w,whole(64n,w)) : Falling(r,_,size)
      deeper(r,w,size,ok)

def live(+r: Nat, x: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Above(r,x,size)) ->
  {S.safe(S.Minus{},63n,x,1n) == True{} : Bool}:
  match x:
    case 0n: Empty.absurd({S.safe(S.Minus{},63n,0n,1n) == True{} : Bool},Rec.never(ok))
    case 1n+ +w:
      safe(0n,1n+w,begin(0n,1n+w,{==},
        positive(63n,1n+w,r,size,rows,first(Nat.is_le(1n+w,r),Nat.is_le(r,size),ok),second(Nat.is_le(1n+w,r),Nat.is_le(r,size),ok))))

# The next index is a row of the table.
def inside(+r: Nat, x: Nat, +size: Nat, +ok: Above(r,x,size)) ->
  {Nat.is_lt(S.difference(64n,x,1n),size) == True{} : Bool}:
  match x:
    case 0n: Empty.absurd({Nat.is_lt(S.difference(64n,0n,1n),size) == True{} : Bool},Rec.never(ok))
    case 1n+ +w:
      %Equal.sym(Nat,S.difference(64n,w,0n),w,whole(64n,w)) : {Nat.is_lt(_,size) == True{} : Bool}
      R.smaller(w,size,T.grow(w,r,size,
        most(1n+w,r,first(Nat.is_le(1n+w,r),Nat.is_le(r,size),ok)),
        most(r,size,second(Nat.is_le(1n+w,r),Nat.is_le(r,size),ok))))

# An index that counts up to the length is compared as a signed word in some
# loops. Neither number is negative, so the order is the same.
def counted(+rest: Nat, +at: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool},
            +left: {Nat.add(at,rest) == size : Nat}) -> {Z.compare(at,size) == Nat.cmp(at,size) : Cmp}:
  plain(at,size,
    positive(63n,at,size,size,small,
      %left : Rec.Yes(Nat.is_le(at,_))
      M.weak(at,rest),
      same(size)),
    small)
