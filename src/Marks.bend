import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./BitmapMask.bend as K
import ./BitmapMath.bend as N
import ./MaskPacking.bend as P
import ./Residue.bend as R
import ./Bounds.bend as A
import ./ProbeStep.bend as U
import ./RowRange.bend as D
import ./Recursion.bend as Rec

# A recursive query that walks a graph can keep the rows on its path in the

# bits of one i64. Each nested call sets a bit that was clear, so the number

# of clear bits bounds the calls. No bit has to say more than that.

def clear(+w: Nat,+s: Nat,+b: Nat) -> Bool:
  Nat.is_eq(B.masked(w,s,b),0n)

def join(+w: Nat,+s: Nat,+b: Nat) -> Nat:
  B.value(B.union(B.digits(w,s),B.digits(w,b)))

# The bit of a row. A shift only reads the low six bits of its count.

def place(+w: Nat,+i: Nat) -> Nat:
  B.low(w,B.shift(B.low(6n,i),1n))

def zero(+w: Nat,+s: Nat,+b: Nat) ->
  {clear(w,s,b) == B.uniform(False{},B.intersect(B.digits(w,s),B.digits(w,b))) : Bool}:
  +xs = B.intersect(B.digits(w,s),B.digits(w,b))
  %K.zero(xs) : {clear(w,s,b) == _ : Bool}
  %B.and_digits(w,s,b) : {clear(w,s,b) == Nat.is_eq(_,0n) : Bool}
  {==}

def size(w: Nat,+s: Nat,+b: Nat) -> {B.width(B.union(B.digits(w,s),B.digits(w,b))) == w : Nat}:
  match w:
    case 0n: {==}
    case 1n+ +n:
      %size(n,B.half(s),B.half(b)) : {1n+B.width(B.union(B.digits(n,B.half(s)),B.digits(n,B.half(b)))) == 1n+_ : Nat}
      {==}

def joined(+w: Nat,+s: Nat,+b: Nat) -> {B.digits(w,join(w,s,b)) == B.union(B.digits(w,s),B.digits(w,b)) : List<&2,Bool>}:
  +xs = B.union(B.digits(w,s),B.digits(w,b))
  %size(w,s,b) : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
  P.digits_value(xs)

def lowered(+w: Nat,+x: Nat) -> {B.digits(w,B.low(w,x)) == B.digits(w,x) : List<&2,Bool>}:
  +xs = B.digits(w,x)
  %B.size(w,x) : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
  P.digits_value(xs)

# A bit that is clear after a union was clear before.

def fewer_bits(xs: List<&2,Bool>,bs: List<&2,Bool>,ys: List<&2,Bool>,ok: Rec.Yes(B.uniform(False{},B.intersect(B.union(xs,bs),ys)))) ->
  Rec.Yes(B.uniform(False{},B.intersect(xs,ys))):
  match xs bs ys:
    case Nil{} _ _: {==}
    case _ <> _ Nil{} _: ok
    case _ <> _ _ <> _ Nil{}: {==}
    case True{} <> xs True{} <> bs True{} <> ys: ok
    case True{} <> xs False{} <> bs True{} <> ys: ok
    case False{} <> xs True{} <> bs True{} <> ys: Empty.absurd(Rec.Yes(B.uniform(False{},B.intersect(xs,ys))),Rec.never(ok))
    case False{} <> xs False{} <> bs True{} <> ys: fewer_bits(xs,bs,ys,ok)
    case _ <> xs _ <> bs False{} <> ys: fewer_bits(xs,bs,ys,ok)

def set_bits(xs: List<&2,Bool>,bs: List<&2,Bool>,ok: Rec.Yes(B.uniform(False{},B.intersect(B.union(xs,bs),bs)))) ->
  Rec.Yes(B.uniform(False{},bs)):
  match xs bs:
    case _ Nil{}: {==}
    case Nil{} True{} <> _: ok
    case Nil{} False{} <> bs: set_bits(Nil{},bs,ok)
    case True{} <> _ True{} <> _: ok
    case False{} <> _ True{} <> _: ok
    case _ <> xs False{} <> bs: set_bits(xs,bs,ok)

def one(n: Nat,k: Nat,fit: Z.Below(k,n)) -> {B.uniform(False{},B.digits(n,B.shift(k,1n))) == False{} : Bool}:
  match n k:
    case 0n +j: Empty.absurd({B.uniform(False{},B.digits(0n,B.shift(j,1n))) == False{} : Bool},B.impossible(j,fit))
    case 1n+n 0n: {==}
    case 1n+ +n 1n+ +j:
      +x = B.shift(j,1n)
      %Equal.sym(Bool,B.odd(Z.twice(x)),False{},B.even(x)) :
        {B.uniform(False{},_ <> B.digits(n,B.half(Z.twice(x)))) == False{} : Bool}
      %Equal.sym(Nat,B.half(Z.twice(x)),x,B.halve(x)) : {B.uniform(False{},B.digits(n,_)) == False{} : Bool}
      one(n,j,fit)

def fewer(+w: Nat,+s: Nat,+b: Nat,+x: Nat,ok: Rec.Yes(clear(w,join(w,s,b),x))) -> Rec.Yes(clear(w,s,x)):
  %Equal.sym(Bool,clear(w,s,x),B.uniform(False{},B.intersect(B.digits(w,s),B.digits(w,x))),zero(w,s,x)) : Rec.Yes(_)
  fewer_bits(B.digits(w,s),B.digits(w,b),B.digits(w,x),
    %joined(w,s,b) : Rec.Yes(B.uniform(False{},B.intersect(_,B.digits(w,x))))
    %zero(w,join(w,s,b),x) : Rec.Yes(_)
    ok)

def taken(+w: Nat,+s: Nat,+k: Nat,fit: Z.Below(k,w),ok: Rec.Yes(clear(w,join(w,s,B.low(w,B.shift(k,1n))),B.low(w,B.shift(k,1n))))) -> Empty:
  +b = B.low(w,B.shift(k,1n))
  Rec.never(%one(w,k,fit) : Rec.Yes(_)
    %lowered(w,B.shift(k,1n)) : Rec.Yes(B.uniform(False{},_))
    set_bits(B.digits(w,s),B.digits(w,b),
      %joined(w,s,b) : Rec.Yes(B.uniform(False{},B.intersect(_,B.digits(w,b))))
      %zero(w,join(w,s,b),b) : Rec.Yes(_)
      ok))

# The clear bits below a limit.

def count(b: Bool,n: Nat) -> Nat:
  match b:
    case True{}: 1n+n
    case False{}: n

def free(k: Nat,+w: Nat,+s: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+ +j: count(clear(w,s,place(w,j)),free(j,w,s))

def upward(a: Nat,b: Nat,ok: Rec.Yes(Rec.within(a,b))) -> Rec.Yes(Rec.within(a,1n+b)):
  match a b:
    case 0n _: {==}
    case 1n+a 0n: Empty.absurd(Rec.Yes(Rec.within(a,0n)),Rec.never(ok))
    case 1n+a 1n+b: upward(a,b,ok)

def counted(a: Bool,b: Bool,+m: Nat,+n: Nat,imp: Rec.Yes(a) -> Rec.Yes(b),ok: Rec.Yes(Rec.within(m,n))) ->
  Rec.Yes(Rec.within(count(a,m),count(b,n))):
  match a b:
    case True{} True{}: ok
    case True{} False{}: Empty.absurd(Rec.Yes(Rec.within(1n+m,n)),Rec.never(imp({==})))
    case False{} True{}: upward(m,n,ok)
    case False{} False{}: ok

def under(a: Bool,b: Bool,+m: Nat,+n: Nat,imp: Rec.Yes(a) -> Rec.Yes(b),ok: Rec.Yes(Rec.within(1n+m,n))) ->
  Rec.Yes(Rec.within(1n+count(a,m),count(b,n))):
  match a b:
    case True{} True{}: ok
    case True{} False{}: Empty.absurd(Rec.Yes(Rec.within(2n+m,n)),Rec.never(imp({==})))
    case False{} True{}: upward(1n+m,n,ok)
    case False{} False{}: ok

def most(k: Nat,+w: Nat,+s: Nat) -> Rec.Yes(Rec.within(free(k,w,s),k)):
  match k:
    case 0n: {==}
    case 1n+ +j: counted(clear(w,s,place(w,j)),True{},free(j,w,s),j,_ => {==},most(j,w,s))

def kept(k: Nat,+w: Nat,+s: Nat,+b: Nat) -> Rec.Yes(Rec.within(free(k,w,join(w,s,b)),free(k,w,s))):
  match k:
    case 0n: {==}
    case 1n+ +j:
      counted(clear(w,join(w,s,b),place(w,j)),clear(w,s,place(w,j)),free(j,w,join(w,s,b)),free(j,w,s),
        ok => fewer(w,s,b,place(w,j),ok),kept(j,w,s,b))

type Side is Data:
  Lower{}
  Same{}
  Upper{}

def side(i: Nat,j: Nat) -> Side:
  match i j:
    case 0n 0n: Same{}
    case 0n 1n+_: Lower{}
    case 1n+_ 0n: Upper{}
    case 1n+i 1n+j: side(i,j)

def Known(s: Side,+i: Nat,+j: Nat) -> Data:
  match s:
    case Lower{}: Rec.Yes(Rec.within(1n+i,j))
    case Same{}: {j == i : Nat}
    case Upper{}: Rec.Yes(Rec.within(1n+j,i))

def raised(s: Side,+i: Nat,+j: Nat,ok: Known(s,i,j)) -> Known(s,1n+i,1n+j):
  match s:
    case Lower{}: ok
    case Same{}: %ok : {1n+j == 1n+_ : Nat} {==}
    case Upper{}: ok

def sided(i: Nat,j: Nat) -> Known(side(i,j),i,j):
  match i j:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ +i 1n+ +j: raised(side(i,j),i,j,sided(i,j))

def strict(a: Nat,b: Nat,p: Rec.Yes(Rec.within(1n+a,b)),q: Rec.Yes(Rec.within(b,a))) -> Empty:
  match a b:
    case _ 0n: Rec.never(p)
    case 0n 1n+_: Rec.never(q)
    case 1n+a 1n+b: strict(a,b,p,q)

# A call that marks a clear bit leaves one clear bit less.

def below(a: Nat,b: Nat,ok: Rec.Yes(Rec.within(1n+a,b))) -> Z.Below(a,b):
  match a b:
    case +a 0n: Empty.absurd(Z.Below(a,0n),Rec.never(ok))
    case 0n 1n+_: Unit{}
    case 1n+a 1n+b: below(a,b,ok)

def one_less(a: Bool,b: Bool,+m: Nat,+n: Nat,no: Rec.Yes(a) -> Empty,un: Rec.Yes(b),ok: Rec.Yes(Rec.within(m,n))) ->
  Rec.Yes(Rec.within(1n+count(a,m),count(b,n))):
  match a b:
    case True{} _: Empty.absurd(Rec.Yes(Rec.within(2n+m,count(b,n))),no({==}))
    case False{} True{}: ok
    case False{} False{}: Empty.absurd(Rec.Yes(Rec.within(1n+m,n)),Rec.never(un))

def spent_at(t: Side,+j: Nat,+w: Nat,+s: Nat,+i: Nat,+known: Known(t,i,j),+fit: Rec.Yes(Rec.within(1n+B.low(6n,i),w)),
             +lt: Rec.Yes(Rec.within(i,j)),+un: Rec.Yes(clear(w,s,place(w,i))),
             rec: Rec.Yes(Rec.within(1n+i,j)) -> Rec.Yes(Rec.within(1n+free(j,w,join(w,s,place(w,i))),free(j,w,s)))) ->
  Rec.Yes(Rec.within(1n+free(1n+j,w,join(w,s,place(w,i))),free(1n+j,w,s))):
  match t:
    case Lower{}:
      +b = place(w,i)
      under(clear(w,join(w,s,b),place(w,j)),clear(w,s,place(w,j)),free(j,w,join(w,s,b)),free(j,w,s),
        ok => fewer(w,s,b,place(w,j),ok),rec(known))
    case Upper{}:
      Empty.absurd(Rec.Yes(Rec.within(1n+free(1n+j,w,join(w,s,place(w,i))),free(1n+j,w,s))),strict(j,i,known,lt))
    case Same{}:
      %Equal.sym(Nat,j,i,known) : Rec.Yes(Rec.within(1n+free(1n+_,w,join(w,s,place(w,i))),free(1n+_,w,s)))
      one_less(clear(w,join(w,s,place(w,i)),place(w,i)),clear(w,s,place(w,i)),free(i,w,join(w,s,place(w,i))),free(i,w,s),
        ok => taken(w,s,B.low(6n,i),below(B.low(6n,i),w,fit),ok),un,kept(i,w,s,place(w,i)))

def spent(k: Nat,+w: Nat,+s: Nat,+i: Nat,+fit: Rec.Yes(Rec.within(1n+B.low(6n,i),w)),+lt: Rec.Yes(Rec.within(1n+i,k)),+un: Rec.Yes(clear(w,s,place(w,i)))) ->
  Rec.Yes(Rec.within(1n+free(k,w,join(w,s,place(w,i))),free(k,w,s))):
  match k:
    case 0n: Empty.absurd(Rec.Yes(Rec.within(1n+free(0n,w,join(w,s,place(w,i))),free(0n,w,s))),Rec.never(lt))
    case 1n+ +j: spent_at(side(i,j),j,w,s,i,sided(i,j),fit,lt,un,low => spent(j,w,s,i,fit,low,un))

# What a query of this kind asks of its table: every row that its loop can
# visit is there, and has a bit in the word.
def room(+limit: Nat,+rows: Nat) -> Bool:
  Bool.and(Nat.is_le(limit,64n),Nat.is_le(limit,rows))

def ordered(a: Nat,b: Nat,ok: Rec.Yes(Nat.is_le(a,b))) -> Rec.Yes(Rec.within(a,b)):
  match a b:
    case 0n _: {==}
    case 1n+a 0n: ok
    case 1n+a 1n+b: ordered(a,b,ok)

def narrow(+limit: Nat,+rows: Nat,on: Rec.Yes(room(limit,rows))) -> Rec.Yes(Rec.within(limit,64n)):
  ordered(limit,64n,Rec.left_of(Nat.is_le(limit,64n),Nat.is_le(limit,rows),on))

def inside(+limit: Nat,+rows: Nat,on: Rec.Yes(room(limit,rows))) -> Rec.Yes(Rec.within(limit,rows)):
  ordered(limit,rows,Rec.right_of(Nat.is_le(limit,64n),Nat.is_le(limit,rows),on))

def through(a: Nat,b: Nat,c: Nat,p: Rec.Yes(Rec.within(a,b)),q: Rec.Yes(Rec.within(b,c))) -> Rec.Yes(Rec.within(a,c)):
  match a b c:
    case 0n _ _: {==}
    case 1n+a 0n +c: Empty.absurd(Rec.Yes(Rec.within(1n+a,c)),Rec.never(p))
    case 1n+a 1n+b 0n: q
    case 1n+a 1n+b 1n+c: through(a,b,c,p,q)

# A number up to 64 is far below the sign of an i64.
def small(+n: Nat,ok: Rec.Yes(Rec.within(n,64n))) -> Z.Below(1n+n,Z.weight(63n)):
  N.widen_step(7n,63n,n,below(n,128n,through(1n+n,65n,128n,ok,{==})),Unit{})

def weaker(a: Nat,b: Nat,ok: Z.Below(1n+a,b)) -> Z.Below(a,b):
  match a b:
    case +a 0n: B.lower(a,0n,ok)
    case 0n 1n+_: Unit{}
    case 1n+a 1n+b: weaker(a,b,ok)

def above(a: Nat,b: Nat,ok: Z.Below(a,b)) -> Rec.Yes(Rec.within(1n+a,b)):
  match a b:
    case +a 0n: Empty.absurd(Rec.Yes(Rec.within(1n+a,0n)),B.impossible(a,ok))
    case 0n 1n+_: {==}
    case 1n+a 1n+b: above(a,b,ok)

def plain(+i: Nat,+limit: Nat,+low: Rec.Yes(Rec.within(limit,64n)),+at: Rec.Yes(Rec.within(i,limit))) ->
  {Z.compare(i,limit) == Nat.cmp(i,limit) : Cmp}:
  +w = Z.weight(63n)
  D.same(True{},i,limit,weaker(i,w,small(i,through(i,limit,64n,at,low))),weaker(limit,w,small(limit,low)))

def lesser(i: Nat,j: Nat,ok: Rec.Yes(Cmp.is_lt(Nat.cmp(i,j)))) -> Rec.Yes(Rec.within(1n+i,j)):
  match i j:
    case 0n 0n: ok
    case 0n 1n+_: {==}
    case 1n+i 0n: ok
    case 1n+i 1n+j: lesser(i,j,ok)

def before(+i: Nat,+limit: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,limit))

def next(+i: Nat) -> Nat:
  S.sum(64n,i,1n)

def when(a: Bool,+b: Bool,ok: @+on: Rec.Yes(a) -> Rec.Yes(b)) -> Rec.Yes(Rec.implies(a,b)):
  match a:
    case True{}: ok({==})
    case False{}: {==}

def reached(+i: Nat,+limit: Nat,+rows: Nat,+on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit)),lt: Rec.Yes(before(i,limit))) ->
  Rec.Yes(Rec.within(1n+i,limit)):
  lesser(i,limit,%plain(i,limit,narrow(limit,rows,on),at) : Rec.Yes(Cmp.is_lt(_)) lt)

# What holds in a round whose test succeeds: the row is there, its number
# fits the shift, and the next number does not overflow.
def row_there(+i: Nat,+limit: Nat,+rows: Nat,+on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit))) ->
  Rec.Yes(Rec.implies(before(i,limit),Nat.is_lt(i,rows))):
  when(before(i,limit),Nat.is_lt(i,rows),+lt => R.smaller(i,rows,
    below(i,rows,through(1n+i,limit,rows,reached(i,limit,rows,on,at,lt),inside(limit,rows,on)))))

def bit_there(+i: Nat,+limit: Nat,+rows: Nat,+on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit))) ->
  Rec.Yes(Rec.implies(before(i,limit),S.unsigned_fits(6n,S.word(i)))):
  when(before(i,limit),S.unsigned_fits(6n,S.word(i)),+lt =>
    %Equal.sym(Bool,Z.high(6n,i),False{},D.clear(6n,i,below(i,64n,through(1n+i,limit,64n,reached(i,limit,rows,on,at,lt),narrow(limit,rows,on))))) :
      Rec.Yes(Bool.not(_))
    {==})

def sure(+safe: Bool,+n: Nat,+out: Nat,ok: {S.checked(safe,n) == S.word(out) : S.Value}) -> Rec.Yes(safe):
  match safe:
    case True{}: {==}
    case False{}: Empty.absurd(Rec.Yes(False{}),Rec.never(%Equal.sym(S.Value,S.checked(False{},n),S.word(out),ok) : Rec.Yes(Rec.answered(_)) {==}))

def followed(+i: Nat,+limit: Nat,+rows: Nat,+on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit)),+lt: Rec.Yes(before(i,limit))) ->
  Z.Below(1n+i,Z.weight(63n)):
  small(i,through(i,limit,64n,at,narrow(limit,rows,on)))

def next_there(+i: Nat,+limit: Nat,+rows: Nat,+on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit))) ->
  Rec.Yes(Rec.implies(before(i,limit),S.safe(S.Plus{},63n,i,1n))):
  when(before(i,limit),S.safe(S.Plus{},63n,i,1n),+lt =>
    sure(S.safe(S.Plus{},63n,i,1n),next(i),1n+i,U.plus_one(63n,i,followed(i,limit,rows,on,at,lt))))

# The promises about the calls of a round. The goals stay closed.
def Round(+g: Bool,+f: Nat,+i: Nat,+limit: Nat,+rows: Nat,+spare: Bool) -> Bool:
  Rec.implies(room(limit,rows),Rec.implies(Rec.within(i,limit),Rec.implies(Rec.within(1n+limit,Nat.add(f,i)),Rec.implies(spare,g))))

def Entry(+g: Bool,+n: Nat,+limit: Nat,+rows: Nat,+seen: Nat) -> Bool:
  Rec.implies(room(limit,rows),Rec.implies(Rec.within(1n+free(limit,64n,seen),n),g))

def turned(f: Nat,+i: Nat) -> {Nat.add(f,1n+i) == Nat.add(1n+f,i) : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +n:
      %turned(n,i) : {1n+Nat.add(n,1n+i) == 1n+_ : Nat}
      {==}

def round_next(+g: Bool,+f: Nat,+i: Nat,+limit: Nat,+rows: Nat,+spare: Bool,
               +on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(1n+i,limit)),
               +left: Rec.Yes(Rec.within(1n+limit,Nat.add(1n+f,i))),+ok: Rec.Yes(spare),
               +owed: Rec.Yes(Round(g,f,1n+i,limit,rows,spare))) -> Rec.Yes(g):
  +a = Rec.implies(spare,g)
  +b = Rec.implies(Rec.within(1n+limit,Nat.add(f,1n+i)),a)
  Rec.meant(spare,g,ok,
    Rec.meant(Rec.within(1n+limit,Nat.add(f,1n+i)),a,%Equal.sym(Nat,Nat.add(f,1n+i),Nat.add(1n+f,i),turned(f,i)) : Rec.Yes(Rec.within(1n+limit,_)) left,
      Rec.meant(Rec.within(1n+i,limit),b,at,
        Rec.meant(room(limit,rows),Rec.implies(Rec.within(1n+i,limit),b),on,owed))))

def round_after(+g: Bool,+f: Nat,+i: Nat,+limit: Nat,+rows: Nat,+spare: Bool,
                +on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit)),
                +left: Rec.Yes(Rec.within(1n+limit,Nat.add(1n+f,i))),+ok: Rec.Yes(spare),
                +owed: Rec.Yes(Round(g,f,next(i),limit,rows,spare))) -> Rec.Yes(Rec.implies(before(i,limit),g)):
  when(before(i,limit),g,+lt => round_next(g,f,i,limit,rows,spare,on,reached(i,limit,rows,on,at,lt),left,ok,
    %D.incremented(i,followed(i,limit,rows,on,at,lt)) : Rec.Yes(Round(g,f,_,limit,rows,spare)) owed))

def call_after(+g: Bool,+n: Nat,+i: Nat,+limit: Nat,+rows: Nat,+seen: Nat,
               +on: Rec.Yes(room(limit,rows)),+at: Rec.Yes(Rec.within(i,limit)),
               +spare: Rec.Yes(Rec.within(1n+free(limit,64n,seen),1n+n)),
               +owed: Rec.Yes(Entry(g,n,limit,rows,B.disjoin(64n,seen,place(64n,i))))) ->
  Rec.Yes(Rec.implies(before(i,limit),Rec.implies(clear(64n,seen,place(64n,i)),g))):
  +b = place(64n,i)
  when(before(i,limit),Rec.implies(clear(64n,seen,b),g),+lt => when(clear(64n,seen,b),g,+un =>
    Rec.meant(Rec.within(1n+free(limit,64n,join(64n,seen,b)),n),g,
      through(1n+free(limit,64n,join(64n,seen,b)),free(limit,64n,seen),n,
        spent(limit,64n,seen,i,above(B.low(6n,i),64n,B.low_fits(6n,i)),reached(i,limit,rows,on,at,lt),un),spare),
      Rec.meant(room(limit,rows),Rec.implies(Rec.within(1n+free(limit,64n,join(64n,seen,b)),n),g),on,
        %B.word_or_bits(64n,seen,b) : Rec.Yes(Entry(g,n,limit,rows,_)) owed))))

# Enough calls at the start, whatever is marked.
def begun(+limit: Nat,+rows: Nat,+seen: Nat,+n: Nat,+on: Rec.Yes(room(limit,rows)),+enough: Rec.Yes(Rec.within(1n+rows,n))) ->
  Rec.Yes(Rec.within(1n+free(limit,64n,seen),n)):
  through(1n+free(limit,64n,seen),1n+rows,n,through(free(limit,64n,seen),limit,rows,most(limit,64n,seen),inside(limit,rows,on)),enough)

def filled(+limit: Nat,+all: Nat,ok: Rec.Yes(Rec.within(limit,all))) -> Rec.Yes(Rec.within(limit,Nat.add(all,0n))):
  %Equal.sym(Nat,Nat.add(all,0n),all,A.right_zero(all)) : Rec.Yes(Rec.within(limit,_)) ok

# The first round, which has one visit for each row and one for the end.
def first_round(+g: Bool,+all: Nat,+limit: Nat,+rows: Nat,+spare: Bool,+on: Rec.Yes(room(limit,rows)),
                +wide: Rec.Yes(Rec.within(1n+rows,all)),+ok: Rec.Yes(spare),+owed: Rec.Yes(Round(g,all,0n,limit,rows,spare))) -> Rec.Yes(g):
  +a = Rec.implies(spare,g)
  +b = Rec.implies(Rec.within(1n+limit,Nat.add(all,0n)),a)
  Rec.meant(spare,g,ok,
    Rec.meant(Rec.within(1n+limit,Nat.add(all,0n)),a,filled(1n+limit,all,through(1n+limit,1n+rows,all,inside(limit,rows,on),wide)),
      Rec.meant(room(limit,rows),b,on,owed)))

# Neither the calls nor the rounds can run out.
def no_calls(a: Bool,b: Bool,c: Bool,+g: Bool) -> Rec.Yes(Rec.implies(a,Rec.implies(b,Rec.implies(c,Rec.implies(False{},g))))):
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} _: {==}
    case False{} _ _: {==}

def no_entry(a: Bool,+g: Bool) -> Rec.Yes(Rec.implies(a,Rec.implies(False{},g))):
  match a:
    case True{}: {==}
    case False{}: {==}

def no_rounds(+g: Bool,+i: Nat,+limit: Nat,+rows: Nat,+spare: Bool) -> Rec.Yes(Round(g,0n,i,limit,rows,spare)):
  when(room(limit,rows),Rec.implies(Rec.within(i,limit),Rec.implies(Rec.within(1n+limit,i),Rec.implies(spare,g))),_ =>
    when(Rec.within(i,limit),Rec.implies(Rec.within(1n+limit,i),Rec.implies(spare,g)),+at =>
      when(Rec.within(1n+limit,i),Rec.implies(spare,g),+left => Empty.absurd(Rec.Yes(Rec.implies(spare,g)),strict(limit,i,left,at)))))

def granted(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def promised(+g: Bool,+f: Nat,+i: Nat,+limit: Nat,+rows: Nat,+spare: Bool,
             ok: @+on: Rec.Yes(room(limit,rows)) -> @+at: Rec.Yes(Rec.within(i,limit)) ->
                 @+left: Rec.Yes(Rec.within(1n+limit,Nat.add(f,i))) -> @+ok: Rec.Yes(spare) -> Rec.Yes(g)) ->
  Rec.Yes(Round(g,f,i,limit,rows,spare)):
  +c = Rec.implies(spare,g)
  +b = Rec.implies(Rec.within(1n+limit,Nat.add(f,i)),c)
  when(room(limit,rows),Rec.implies(Rec.within(i,limit),b),+on =>
    when(Rec.within(i,limit),b,+at => when(Rec.within(1n+limit,Nat.add(f,i)),c,+left =>
      when(spare,g,+fine => ok(on,at,left,fine)))))

def allowed(+g: Bool,+n: Nat,+limit: Nat,+rows: Nat,+seen: Nat,
            ok: @+on: Rec.Yes(room(limit,rows)) -> @+ok: Rec.Yes(Rec.within(1n+free(limit,64n,seen),n)) -> Rec.Yes(g)) ->
  Rec.Yes(Entry(g,n,limit,rows,seen)):
  when(room(limit,rows),Rec.implies(Rec.within(1n+free(limit,64n,seen),n),g),+on =>
    when(Rec.within(1n+free(limit,64n,seen),n),g,+fine => ok(on,fine)))
