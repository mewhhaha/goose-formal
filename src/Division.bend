import Base
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Arithmetic.bend as M

# The divisor is 1 + m. Both registers of the library's divmod
# recursion must describe the same input magnitude at every step.
def quotient(n: Nat, left: Nat, q: Nat, r: Nat) -> Nat:
  Nat.div.go(Nat.divmod.go(n,left,q,r))

def total(+m: Nat, q: Nat, r: Nat) -> Nat:
  Nat.add(r,Nat.mul(q,1n+m))

def advance(+m: Nat, +q: Nat) ->
  {1n+total(m,q,m) == total(m,1n+q,0n) : Nat}:
  {==}

def conserved(+n: Nat, +left: Nat, +q: Nat, +r: Nat, +m: Nat) -> Type:
  {Nat.add(n,total(m,q,r)) == total(m,quotient(n,left,q,r),R.rem(n,left,q,r)) : Nat}

def balance(+n: Nat, +left: Nat, +q: Nat, +r: Nat) ->
  conserved(n,left,q,r,Nat.add(r,left)):
  match n left:
    case 0n _: {==}
    case 1n+ +i 0n:
      %Equal.sym(Nat,Nat.add(r,0n),r,A.right_zero(r)) : conserved(1n+i,0n,q,r,_)
      %A.right_succ(i,total(r,q,r)) :
        {_ == total(r,quotient(i,r,1n+q,0n),R.rem(i,r,1n+q,0n)) : Nat}
      %Equal.sym(Nat,1n+total(r,q,r),total(r,1n+q,0n),advance(r,q)) :
        {Nat.add(i,_) == total(r,quotient(i,r,1n+q,0n),R.rem(i,r,1n+q,0n)) : Nat}
      balance(i,r,1n+q,0n)
    case 1n+ +i 1n+ +j:
      +m : Nat = 1n+Nat.add(r,j)
      %Equal.sym(Nat,Nat.add(r,1n+j),m,A.right_succ(r,j)) : conserved(1n+i,1n+j,q,r,_)
      %A.right_succ(i,total(m,q,r)) :
        {_ == total(m,quotient(i,j,q,1n+r),R.rem(i,j,q,1n+r)) : Nat}
      balance(i,j,q,1n+r)

law magnitude:
  for +n: Nat
  for +m: Nat
  {n == total(m,Nat.div(n,1n+m),Nat.mod(n,1n+m)) : Nat} &
  Z.Below(Nat.mod(n,1n+m),1n+m)

def magnitude(n,m):
  +n = n
  +m = m
  (%A.right_zero(n) : {_ == total(m,Nat.div(n,1n+m),Nat.mod(n,1n+m)) : Nat}
    balance(n,m,0n,0n),R.fits(m,n))

# Goose % is Euclidean. A negative dividend requires a correction only
# for a nonzero residue. The divisor's sign never affects the result.
def euclid(neg: Bool, m: Nat, r: Nat) -> Nat:
  match neg r:
    case False{} n: n
    case True{} 0n: 0n
    case True{} 1n+n: Nat.sub(m,n)

def Residue(neg: Bool, +m: Nat, +r: Nat, +out: Nat) -> Type:
  match neg r:
    case False{} n: {out == n : Nat}
    case True{} 0n: {out == 0n : Nat}
    case True{} 1n+n: {Nat.add(out,1n+n) == 1n+m : Nat}

def corrected(+neg: Bool, +m: Nat, +r: Nat, small: Z.Below(r,1n+m)) ->
  Z.Below(euclid(neg,m,r),1n+m) & Residue(neg,m,r,euclid(neg,m,r)):
  match neg r:
    case False{} n: (small,{==})
    case True{} 0n: (Unit{},{==})
    case True{} 1n+ +i:
      +d = Nat.sub(m,i)
      (M.remainder(m,i),
       %Equal.sym(Nat,Nat.add(d,1n+i),1n+Nat.add(d,i),A.right_succ(d,i)) : {_ == 1n+m : Nat}
       %M.restore(m,i,A.weaken(i,m,small)) : {1n+Nat.add(d,i) == 1n+_ : Nat}
       {==})

law bounded:
  for +neg: Bool
  for +x: Nat
  for +m: Nat
  Z.Below(euclid(neg,m,Nat.mod(x,1n+m)),1n+m) &
  Residue(neg,m,Nat.mod(x,1n+m),euclid(neg,m,Nat.mod(x,1n+m)))

def bounded(neg,x,m):
  +x = x
  +m = m
  corrected(neg,m,Nat.mod(x,1n+m),R.fits(m,x))

# Sign and magnitude after decoding the operands. A negative result
# stores the predecessor of its magnitude, so zero has only one form.
type Answer is Data:
  ZeroDivisor{}
  Overflow{}
  Nonnegative{n: Nat}
  Negative{tail: Nat}

def number(sign: Bool, n: Nat) -> Answer:
  match sign n:
    case False{} i: Nonnegative{i}
    case True{} 0n: Nonnegative{0n}
    case True{} 1n+i: Negative{i}

def div_signed(+limit: Nat, a: Bool, b: Bool, +x: Nat, m: Nat) -> Answer:
  match a b m:
    case False{} False{} n: Nonnegative{Nat.div(x,1n+n)}
    case False{} True{} n: number(True{},Nat.div(x,1n+n))
    case True{} False{} n: number(True{},Nat.div(x,1n+n))
    case True{} True{} 0n:
      Bool.pick(Answer,Nat.is_eq(x,limit),Overflow{},Nonnegative{Nat.div(x,1n)})
    case True{} True{} 1n+n: Nonnegative{Nat.div(x,2n+n)}

def source(mod: Bool, unsigned: Bool, limit: Nat, a: Bool, b: Bool, x: Nat, y: Nat) -> Answer:
  match mod unsigned y:
    case _ _ 0n: ZeroDivisor{}
    case False{} True{} 1n+m: Nonnegative{Nat.div(x,1n+m)}
    case False{} False{} 1n+m: div_signed(limit,a,b,x,m)
    case True{} True{} 1n+m: Nonnegative{Nat.mod(x,1n+m)}
    case True{} False{} 1n+ +m: Nonnegative{euclid(a,m,Nat.mod(x,1n+m))}

# Model rem_s followed by the emitted negative-result test and addition
# of the absolute divisor. Even the signed minimum divisor has a valid
# unsigned magnitude. Zero remainder never needs the addition.
def fix(raw: Answer, divisor: Nat) -> Answer:
  match raw:
    case Negative{r}: Nonnegative{Nat.sub(divisor,1n+r)}
    case Nonnegative{r}: Nonnegative{r}
    case ZeroDivisor{}: ZeroDivisor{}
    case Overflow{}: Overflow{}

def machine(mod: Bool, unsigned: Bool, limit: Nat, +a: Bool, +b: Bool, +x: Nat, y: Nat) -> Answer:
  match mod unsigned y:
    case _ _ 0n: ZeroDivisor{}
    case False{} True{} 1n+m: Nonnegative{quotient(x,m,0n,0n)}
    case False{} False{} 1n+ +m:
      +bad = Bool.and(Bool.and(a,b),Bool.and(Nat.is_eq(m,0n),Nat.is_eq(x,limit)))
      Bool.pick(Answer,bad,Overflow{},number(Bool.xor(a,b),quotient(x,m,0n,0n)))
    case True{} True{} 1n+m: Nonnegative{R.rem(x,m,0n,0n)}
    case True{} False{} 1n+ +m: fix(number(a,R.rem(x,m,0n,0n)),1n+m)

def adjusted(+a: Bool, +m: Nat, +r: Nat) ->
  {Nonnegative{euclid(a,m,r)} == fix(number(a,r),1n+m) : Answer}:
  match a r:
    case False{} _: {==}
    case True{} 0n: {==}
    case True{} 1n+i: {==}

def agree(+mod: Bool, +unsigned: Bool, +limit: Nat, +a: Bool, +b: Bool, +x: Nat, +y: Nat) ->
  {source(mod,unsigned,limit,a,b,x,y) == machine(mod,unsigned,limit,a,b,x,y) : Answer}:
  match mod unsigned a b y:
    case _ _ _ _ 0n: {==}
    case True{} True{} _ _ 1n+m: {==}
    case True{} False{} sign _ 1n+ +m: adjusted(sign,m,Nat.mod(x,1n+m))
    case False{} True{} _ _ 1n+m: {==}
    case False{} False{} False{} False{} 1n+m: {==}
    case False{} False{} False{} True{} 1n+m: {==}
    case False{} False{} True{} False{} 1n+m: {==}
    case False{} False{} True{} True{} 1n: {==}
    case False{} False{} True{} True{} 2n+m: {==}

def Agreement(+mod: Bool, +unsigned: Bool) -> Type:
  @+limit:Nat -> @+a:Bool -> @+b:Bool -> @+x:Nat -> @+y:Nat ->
  {source(mod,unsigned,limit,a,b,x,y) == machine(mod,unsigned,limit,a,b,x,y) : Answer}

law certify:
  for +mod: Bool
  for +unsigned: Bool
  Agreement(mod,unsigned)

def certify(mod,unsigned):
  +limit => +a => +b => +x => +y => agree(mod,unsigned,limit,a,b,x,y)
