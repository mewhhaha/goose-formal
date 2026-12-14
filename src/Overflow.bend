import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Bounds.bend as A
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Threshold.bend as T
import ./Edges.bend as E
import ./Comparison.bend as C
import ./Finite.bend as F

# The optimizer first checks whether the signed increment is positive.
# A negative increment checks the lower bound. Adding zero always fits.
def choose(+c: Cmp, upper: S.Value, lower: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(c)),upper,
    S.choose(S.bit(Cmp.is_lt(c)),lower,S.bit(True{})))

def below(+x: Nat, +y: Nat, p: {Nat.cmp(x,y) == LT{} : Cmp}) ->
  Z.Below(x,1n+y):
  M.at_most(x,y,
    %Equal.sym(Cmp,Nat.cmp(x,y),LT{},p) : A.Truth(Cmp.is_le(_))
    Unit{})

def above(+x: Nat, +y: Nat, p: {Nat.cmp(x,y) == GT{} : Cmp}) ->
  Z.Below(y,1n+x):
  M.at_most(y,x,
    %T.reverse(x,y) : A.Truth(_)
    %Equal.sym(Cmp,Nat.cmp(x,y),GT{},p) : A.Truth(Cmp.is_ge(_))
    Unit{})

def constant(+k: Nat, +u: Nat, +l: Nat, +r: Nat, fit: Z.Below(u,Z.weight(1n+k)),
             p: {Nat.cmp(l,r) == EQ{} : Cmp}) ->
  {T.test(k,u,l,r) == True{} : Bool}:
  %F.reflect(l,r,
    %Equal.sym(Cmp,Nat.cmp(l,r),EQ{},p) : F.Passed(Some{Cmp.is_eq(_)})
    Unit{}) : {T.test(k,u,l,_) == True{} : Bool}
  T.stationary(k,u,l,fit)

def zero(+op: S.Math, +k: Nat, +x: Nat, +v: Nat,
         eq: {Nat.cmp(E.left(op,k,v),E.right(op,k,v)) == EQ{} : Cmp}) ->
  {S.test(op,k,E.rank(k,x),v) == True{} : Bool}:
  +u = E.rank(k,x)
  %E.direct(op,k,u,v) : {_ == True{} : Bool}
  constant(k,u,E.left(op,k,v),E.right(op,k,v),O.fits(k,E.word(k,x),B.low_fits(1n+k,x)),eq)

def direction(+op: S.Math, +k: Nat, y: Nat) -> Cmp:
  +v = E.rank(k,y)
  Nat.cmp(E.left(op,k,v),E.right(op,k,v))

def decide(c: Cmp, +op: S.Math, +k: Nat, +x: Nat, +y: Nat,
           path: {direction(op,k,y) == c : Cmp}) ->
  {choose(c,E.comparison(False{},op,k,x,y),E.comparison(True{},op,k,x,y)) ==
   S.bit(S.test(op,k,E.rank(k,x),E.rank(k,y))) : S.Value}:
  match c:
    case LT{}:
      +v = E.rank(k,y)
      E.threshold(True{},op,k,x,y,below(E.left(op,k,v),E.right(op,k,v),path))
    case EQ{}:
      %zero(op,k,x,E.rank(k,y),path) : {S.bit(_) == S.bit(S.test(op,k,E.rank(k,x),E.rank(k,y))) : S.Value}
      {==}
    case GT{}:
      +v = E.rank(k,y)
      E.threshold(False{},op,k,x,y,above(E.left(op,k,v),E.right(op,k,v),path))

def turn(op: S.Math, c: Cmp) -> Cmp:
  match op:
    case S.Plus{}:
      c
    case S.Minus{}:
      C.reverse(c)

def oriented(op: S.Math, +k: Nat, +v: Nat) ->
  {Nat.cmp(E.left(op,k,v),E.right(op,k,v)) == turn(op,Nat.cmp(v,Z.weight(k))) : Cmp}:
  match op:
    case S.Plus{}:
      {==}
    case S.Minus{}:
      C.swap_unsigned(v,Z.weight(k))

def by_sign(+op: S.Math, +k: Nat, +y: Nat) ->
  {direction(op,k,y) == turn(op,O.order(k,E.word(k,y),0n)) : Cmp}:
  +b = E.word(k,y)
  +v = E.rank(k,y)
  %O.ordered(k,b,0n,B.low_fits(1n+k,y),Unit{}) : {direction(op,k,y) == turn(op,_) : Cmp}
  %Equal.sym(Nat,S.rank(k,0n),Z.weight(k),M.zero(k)) :
    {direction(op,k,y) == turn(op,Nat.cmp(v,_)) : Cmp}
  oriented(op,k,v)

def compact(+low: Bool, +op: S.Math, +k: Nat, x: Nat, y: Nat) -> S.Value:
  +other = E.inverse(op)
  +b = E.word(k,y)
  E.checked(low,k,E.word(k,x),S.bound_safe(other,k,low,k,b),S.bound_result(other,1n+k,low,k,b))

def convert(+low: Bool, +op: S.Math, +k: Nat, +x: Nat, +y: Nat,
            bound: {B.boundary(low,k) == E.edge(low,k) : Nat}) ->
  {compact(low,op,k,x,y) == E.comparison(low,op,k,x,y) : S.Value}:
  +a = E.word(k,x)
  +b = E.word(k,y)
  +other = E.inverse(op)
  +c = B.boundary(low,k)
  %bound : {compact(low,op,k,x,y) == E.checked(low,k,a,S.safe(other,k,_,b),S.result(other,1n+k,_,b)) : S.Value}
  %M.literal_safe(other,k,low,k,b) :
    {compact(low,op,k,x,y) == E.checked(low,k,a,_,S.result(other,1n+k,c,b)) : S.Value}
  %M.literal_result(other,1n+k,low,k,b) :
    {compact(low,op,k,x,y) == E.checked(low,k,a,S.bound_safe(other,k,low,k,b),_) : S.Value}
  {==}

def paths(op: S.Math, +c: Cmp, upper: S.Value, lower: S.Value) -> S.Value:
  match op:
    case S.Plus{}:
      choose(c,upper,lower)
    case S.Minus{}:
      S.choose(S.bit(Cmp.is_lt(c)),upper,
        S.choose(S.bit(Cmp.is_gt(c)),lower,S.bit(True{})))

def reorder(op: S.Math, c: Cmp, upper: S.Value, lower: S.Value) ->
  {paths(op,c,upper,lower) == choose(turn(op,c),upper,lower) : S.Value}:
  match op c:
    case S.Plus{} _:
      {==}
    case S.Minus{} LT{}:
      {==}
    case S.Minus{} EQ{}:
      {==}
    case S.Minus{} GT{}:
      {==}

def evaluated(+op: S.Math, +k: Nat, +x: Nat, +y: Nat) -> S.Value:
  paths(op,O.order(k,E.word(k,y),0n),compact(False{},op,k,x,y),compact(True{},op,k,x,y))

law interval:
  for +op: S.Math
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for min: {B.boundary(True{},k) == Z.weight(k) : Nat}
  {evaluated(op,k,x,y) == S.bit(S.test(op,k,E.rank(k,x),E.rank(k,y))) : S.Value}

def interval(op,k,x,y,min):
  +a = compact(False{},op,k,x,y)
  +b = compact(True{},op,k,x,y)
  +result = S.bit(S.test(op,k,E.rank(k,x),E.rank(k,y)))
  +c = O.order(k,E.word(k,y),0n)
  %Equal.sym(S.Value,paths(op,c,a,b),choose(turn(op,c),a,b),reorder(op,c,a,b)) :
    {_ == result : S.Value}
  %by_sign(op,k,y) : {choose(_,a,b) == result : S.Value}
  +d = direction(op,k,y)
  +max = E.comparison(False{},op,k,x,y)
  +lo = E.comparison(True{},op,k,x,y)
  %Equal.sym(S.Value,a,max,convert(False{},op,k,x,y,{==})) : {choose(d,_,b) == result : S.Value}
  %Equal.sym(S.Value,b,lo,convert(True{},op,k,x,y,min)) : {choose(d,max,_) == result : S.Value}
  decide(d,op,k,x,y,{==})

def compare(low: Bool, x: Nat, ok: Bool, z: Nat) -> S.Value:
  match low:
    case True{}:
      S.right(S.SignedGe{},S.Exact{},x,S.checked(ok,z))
    case False{}:
      S.right(S.SignedLe{},S.Exact{},x,S.checked(ok,z))

def comparison(low: Bool, x: Nat, ok: Bool, z: Nat) ->
  {compare(low,x,ok,z) == E.checked(low,63n,x,ok,z) : S.Value}:
  match low ok:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def arm(+low: Bool, +op: S.Math, x: Nat, y: Nat) -> S.Value:
  +other = E.inverse(op)
  +b = S.bits64(y)
  compare(low,S.bits64(x),S.bound_safe(other,63n,low,63n,b),S.bound_result(other,64n,low,63n,b))

def arm64(+low: Bool, +op: S.Math, +x: Nat, +y: Nat) ->
  {arm(low,op,x,y) == compact(low,op,63n,x,y) : S.Value}:
  +other = E.inverse(op)
  +b = S.bits64(y)
  comparison(low,S.bits64(x),S.bound_safe(other,63n,low,63n,b),S.bound_result(other,64n,low,63n,b))

def run(+op: S.Math, +x: Nat, +y: Nat) -> S.Value:
  paths(op,Z.compare(S.bits64(y),0n),arm(False{},op,x,y),arm(True{},op,x,y))

def arms(+op: S.Math, +x: Nat, +y: Nat) ->
  {run(op,x,y) == evaluated(op,63n,x,y) : S.Value}:
  +c = Z.compare(S.bits64(y),0n)
  +yes = arm(False{},op,x,y)
  %arm64(False{},op,x,y) :
    {run(op,x,y) == paths(op,c,_,compact(True{},op,63n,x,y)) : S.Value}
  %arm64(True{},op,x,y) :
    {run(op,x,y) == paths(op,c,yes,_) : S.Value}
  {==}

def minimum(+k: Nat, remaining: {1n == Nat.sub(64n,k) : Nat}) ->
  {B.boundary(True{},k) == Z.weight(k) : Nat}:
  %remaining : {B.shift(k,Z.mask(_)) == Z.weight(k) : Nat}
  B.unit_weight(k)

def observed(+op: S.Math, +k: Nat, +x: Nat, +y: Nat,
             remaining: {1n == Nat.sub(64n,k) : Nat},
             actual: S.Value, proof: {actual == evaluated(op,k,x,y) : S.Value}) ->
  {S.predicate(actual) == Some{S.test(op,k,E.rank(k,x),E.rank(k,y))} : Maybe<&2,Bool>}:
  %interval(op,k,x,y,minimum(k,remaining)) : {S.predicate(actual) == S.predicate(_) : Maybe<&2,Bool>}
  %proof : {S.predicate(actual) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

law correct:
  for +op: S.Math
  for +x: Nat
  for +y: Nat
  {S.predicate(run(op,x,y)) == Some{S.test(op,63n,E.rank(63n,x),E.rank(63n,y))} : Maybe<&2,Bool>}

def correct(op,x,y):
  observed(op,63n,x,y,{==},run(op,x,y),arms(op,x,y))
