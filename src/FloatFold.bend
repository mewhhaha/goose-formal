import Base
import ./Rounding.bend as R
import ./Signed.bend as Z

# x and y are the exact and first-rounded quotients in common
# integer units. mid is the midpoint between adjacent target values.
# An independent error bound must be smaller than the exact distance
# to mid. At an exact midpoint the wide format represents it exactly.
def Margin(+side: Cmp, +x: Nat, +y: Nat, +mid: Nat, +err: Nat) -> Type:
  match side:
    case LT{}: (Z.Below(Nat.add(err,x),mid) & Z.Below(y,1n+Nat.add(err,x)))
    case GT{}: (Z.Below(Nat.add(err,mid),x) & Z.Below(x,1n+Nat.add(err,y)))
    case EQ{}: ({x == mid : Nat} & {y == mid : Nat})

def strict(+a: Nat, +b: Nat, +limit: Nat, le: Z.Below(a,1n+b), lt: Z.Below(b,limit)) ->
  Z.Below(a,limit):
  match a b limit:
    case _ 0n 0n: match lt:
    case _ 1n+_ 0n: match lt:
    case 0n _ 1n+_: Unit{}
    case 1n+0n 0n 1n+_: match le:
    case 1n+1n+_ 0n 1n+_: match le:
    case 1n+i 1n+j 1n+k: strict(i,j,k,le,lt)

def through(+a: Nat, +b: Nat, +limit: Nat, lt: Z.Below(a,b), le: Z.Below(b,1n+limit)) ->
  Z.Below(a,limit):
  match a b limit:
    case 0n 0n _: match lt:
    case 1n+_ 0n _: match lt:
    case _ 1n+0n 0n: match le:
    case _ 1n+1n+_ 0n: match le:
    case 0n 1n+_ 1n+_: Unit{}
    case 1n+i 1n+j 1n+k: through(i,j,k,lt,le)

def relax(n: Nat, m: Nat, ok: Z.Below(n,m)) -> Z.Below(n,1n+m):
  match n m:
    case 0n 0n: match ok:
    case 1n+_ 0n: match ok:
    case 0n 1n+_: Unit{}
    case 1n+i 1n+j: relax(i,j,ok)

def self(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n: Unit{}
    case 1n+i: self(i)

def smaller(+k: Nat,+x: Nat) -> Z.Below(x,1n+Nat.add(k,x)):
  match k:
    case 0n: self(x)
    case 1n+j: relax(x,1n+Nat.add(j,x),smaller(j,x))

def cancel(k: Nat,a: Nat,b: Nat,ok: Z.Below(Nat.add(k,a),Nat.add(k,b))) -> Z.Below(a,b):
  match k:
    case 0n: ok
    case 1n+j: cancel(j,a,b,ok)

def below(+x: Nat, +mid: Nat, +odd: Bool, ok: Z.Below(x,mid)) ->
  {R.nearest(x,mid,odd) == False{} : Bool}:
  match x mid:
    case 0n 0n: match ok:
    case 1n+_ 0n: match ok:
    case 0n 1n+_: {==}
    case 1n+i 1n+j: below(i,j,odd,ok)

def above(+x: Nat, +mid: Nat, +odd: Bool, ok: Z.Below(mid,x)) ->
  {R.nearest(x,mid,odd) == True{} : Bool}:
  match x mid:
    case 0n 0n: match ok:
    case 0n 1n+_: match ok:
    case 1n+_ 0n: {==}
    case 1n+i 1n+j: above(i,j,odd,ok)

def repeat(+x: Nat,+y: Nat,p: Z.Below(x,y)) -> Z.Below(x,y) & Z.Below(x,y):
  match x y:
    case 0n 0n: match p:
    case 1n+_ 0n: match p:
    case 0n 1n+_: (Unit{},Unit{})
    case 1n+i 1n+j: repeat(i,j,p)

def low(+x: Nat,+y: Nat,+mid: Nat,+err: Nat,+odd: Bool,
        both: Z.Below(Nat.add(err,x),mid) & Z.Below(Nat.add(err,x),mid),
        near: Z.Below(y,1n+Nat.add(err,x))) ->
  {R.nearest(y,mid,odd) == R.nearest(x,mid,odd) : Bool}:
  (p,q) = both
  +top = Nat.add(err,x)
  Equal.trans(Bool,R.nearest(y,mid,odd),False{},R.nearest(x,mid,odd),
    below(y,mid,odd,strict(y,top,mid,near,p)),
    Equal.sym(Bool,R.nearest(x,mid,odd),False{},below(x,mid,odd,strict(x,top,mid,smaller(err,x),q))))

def high(+x: Nat,+y: Nat,+mid: Nat,+err: Nat,+odd: Bool,
         both: Z.Below(Nat.add(err,mid),x) & Z.Below(Nat.add(err,mid),x),
         near: Z.Below(x,1n+Nat.add(err,y))) ->
  {R.nearest(y,mid,odd) == R.nearest(x,mid,odd) : Bool}:
  (p,q) = both
  +base = Nat.add(err,mid)
  proof = through(base,x,Nat.add(err,y),p,near)
  Equal.trans(Bool,R.nearest(y,mid,odd),True{},R.nearest(x,mid,odd),
    above(y,mid,odd,cancel(err,mid,y,proof)),
    Equal.sym(Bool,R.nearest(x,mid,odd),True{},above(x,mid,odd,strict(mid,base,x,smaller(err,mid),q))))

def double_round(+side: Cmp,+x: Nat,+y: Nat,+mid: Nat,+err: Nat,+odd: Bool,
                 ok: Margin(side,x,y,mid,err)) ->
  {R.nearest(y,mid,odd) == R.nearest(x,mid,odd) : Bool}:
  match side:
    case LT{}:
      (far,near) = ok
      low(x,y,mid,err,odd,repeat(Nat.add(err,x),mid,far),near)
    case GT{}:
      (far,near) = ok
      high(x,y,mid,err,odd,repeat(Nat.add(err,mid),x,far),near)
    case EQ{}:
      (a,b) = ok
      %Equal.sym(Nat,y,mid,b) : {R.nearest(_,mid,odd) == R.nearest(x,mid,odd) : Bool}
      %Equal.sym(Nat,x,mid,a) : {R.nearest(mid,mid,odd) == R.nearest(_,mid,odd) : Bool}
      {==}

# Model the quotient after operand conversion. Finite includes both
# signed zeros. Its magnitude is the absolute binary64 encoding, whose
# unsigned order agrees with numerical order on nonnegative values.
type Float is Data:
  Finite{negative: Bool, magnitude: Nat}
  Infinity{negative: Bool}
  Nan{}

type Outcome is Data:
  Keep{}
  Store{negative: Bool, bits: Nat}

def ordered(q: Float) -> Bool:
  match q:
    case Nan{}: False{}
    case _: True{}

def above_lower(q: Float, limit: Nat) -> Bool:
  match q:
    case Finite{True{},m}: Nat.is_lt(m,limit)
    case Finite{False{},m}: True{}
    case Infinity{False{}}: True{}
    case _: False{}

def below_upper(q: Float, limit: Nat) -> Bool:
  match q:
    case Finite{False{},m}: Nat.is_lt(m,limit)
    case Finite{True{},m}: True{}
    case Infinity{True{}}: True{}
    case _: False{}

# Tests in opt_fold_binary for T_DIV. zero inspects the divisor
# after the optional demote/promote pair, including negative zero.
def guard(zero: Bool,+q: Float,+limit: Nat) -> Bool:
  Bool.and(Bool.not(zero),Bool.and(ordered(q),
    Bool.and(above_lower(q,limit),below_upper(q,limit))))

def eligible(zero: Bool,q: Float,limit: Nat) -> Bool:
  match zero q:
    case True{} _: False{}
    case False{} Finite{neg,m}: Nat.is_lt(m,limit)
    case False{} _: False{}

def end_test(+b: Bool) -> {Bool.and(b,True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def gate(+zero: Bool,+q: Float,+limit: Nat) ->
  {guard(zero,q,limit) == eligible(zero,q,limit) : Bool}:
  match zero q:
    case True{} _: {==}
    case False{} Finite{True{},m}: end_test(Nat.is_lt(m,limit))
    case False{} Finite{False{},m}: {==}
    case False{} Infinity{True{}}: {==}
    case False{} Infinity{False{}}: {==}
    case False{} Nan{}: {==}

# rank and its successor are adjacent nonnegative binary32 encodings,
# including zero/min-subnormal and max-finite/infinity. The sign of
# a finite quotient is carried unchanged on either side of the midpoint.
def store(take: Bool,q: Float,narrow: Bool,+rank: Nat,increment: Bool) -> Outcome:
  match take q narrow:
    case True{} Finite{sign,bits} False{}: Store{sign,bits}
    case True{} Finite{sign,bits} True{}: Store{sign,Bool.pick(Nat,increment,1n+rank,rank)}
    case _ _ _: Keep{}

def convert(+zero: Bool,+q: Float,+limit: Nat,+rank: Nat,+odd: Bool,+x: Nat,+y: Nat,+mid: Nat,
            +err: Nat,+side: Cmp, ok: Margin(side,x,y,mid,err)) ->
  {store(guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
   store(eligible(zero,q,limit),q,True{},rank,R.nearest(x,mid,odd)) : Outcome}:
  %gate(zero,q,limit) :
    {store(guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
     store(_,q,True{},rank,R.nearest(x,mid,odd)) : Outcome}
  %double_round(side,x,y,mid,err,odd,ok) :
    {store(guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
     store(guard(zero,q,limit),q,True{},rank,_) : Outcome}
  {==}

def wide(+zero: Bool,+q: Float,+limit: Nat) ->
  {store(guard(zero,q,limit),q,False{},0n,False{}) ==
   store(eligible(zero,q,limit),q,False{},0n,False{}) : Outcome}:
  %gate(zero,q,limit) :
    {store(guard(zero,q,limit),q,False{},0n,False{}) == store(_,q,False{},0n,False{}) : Outcome}
  {==}

def Agreement() -> Type:
  @+zero: Bool -> @+q: Float -> @+limit: Nat ->
  {store(guard(zero,q,limit),q,False{},0n,False{}) ==
   store(eligible(zero,q,limit),q,False{},0n,False{}) : Outcome} &
  (@+rank: Nat -> @+odd: Bool -> @+x: Nat -> @+y: Nat -> @+mid: Nat ->
   @+err: Nat -> @+side: Cmp -> Margin(side,x,y,mid,err) ->
   {store(guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
    store(eligible(zero,q,limit),q,True{},rank,R.nearest(x,mid,odd)) : Outcome})

def certify() -> Agreement():
  +zero => +q => +limit =>
    (wide(zero,q,limit),+rank => +odd => +x => +y => +mid => +err => +side => ok =>
      convert(zero,q,limit,rank,odd,x,y,mid,err,side,ok))
