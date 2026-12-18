import Base
import ./Decimal.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Residue.bend as R
import ./Unsigned.bend as U

type Digit is Data:
  Single{}
  Tens{}
  Units{}
  Sum{}

def bottom(op: Digit) -> Nat:
  match op:
    case Single{}: 0n
    case _: 10n

def top(op: Digit) -> Nat:
  match op:
    case Single{}: 10n
    case _: 100n

def offset(op: Digit,q: Nat) -> Nat:
  match op:
    case Sum{}: q
    case _: 48n

def operand(op: Digit,x: Nat,q: Nat,r: Nat) -> Nat:
  match op:
    case Single{}: x
    case Tens{}: q
    case _: r

def code(+op: Digit,x: Nat,+q: Nat,r: Nat) -> Nat:
  Nat.add(offset(op,q),operand(op,x,q,r))

def result(+op: Digit,+x: Nat) -> Nat:
  code(op,x,Nat.div(x,10n),Nat.mod(x,10n))

def write(op: Digit) -> Bool:
  match op:
    case Sum{}: False{}
    case _: True{}

def exact(op: Digit,p: S.Policy,x: Nat,q: S.Value,r: S.Value) -> S.Value:
  match op:
    case Single{}: S.calculate(S.Plus{},False{},p,S.word(48n),S.word(x))
    case Tens{}: S.calculate(S.Plus{},False{},p,S.word(48n),q)
    case Units{}: S.calculate(S.Plus{},False{},p,S.word(48n),r)
    case Sum{}: S.calculate(S.Plus{},False{},p,q,r)

def input(op: Digit,p: S.Policy,c: Bool,+x: Nat) -> S.Value:
  D.cast(c,exact(op,p,x,S.divide(False{},x,10n),S.remainder(x,10n)))

def word(+op: Digit,x: Nat,+q: Nat,r: Nat) -> S.Value:
  D.store(write(op),S.sum(64n,offset(op,q),operand(op,x,q,r)))

def output(op: Digit,+x: Nat) -> S.Value:
  word(op,x,S.unsigned_result(False{},x,10n),S.unsigned_result(True{},x,10n))

def sum(+p: S.Policy,+c: Bool,+w: Bool,+x: Nat,+y: Nat,fit: Z.Below(Nat.add(x,y),58n)) ->
  D.Joint(D.cast(c,S.calculate(S.Plus{},False{},p,S.word(x),S.word(y))),
          D.store(w,S.sum(64n,x,y)),Nat.add(x,y)):
  D.digits(p,c,w,x,y,C.twice(Nat.add(x,y),58n,fit))

def split(+op: Digit,+p: S.Policy,+c: Bool,+x: Nat,+q: Nat,+r: Nat,
          fit: Z.Below(q,10n) & Z.Below(r,10n), small: Z.Below(x,top(op))) ->
  D.Joint(D.cast(c,exact(op,p,x,S.word(q),S.word(r))),word(op,x,q,r),code(op,x,q,r)):
  match op:
    case Single{}: sum(p,c,True{},48n,x,D.ascii(x,small))
    case Tens{}:
      (a,b) = fit
      sum(p,c,True{},48n,q,D.ascii(q,a))
    case Units{}:
      (a,b) = fit
      sum(p,c,True{},48n,r,D.ascii(r,b))
    case Sum{}:
      (a,b) = fit
      sum(p,c,False{},q,r,D.pair(q,r,a,b))

def enough(+op: Digit,+x: Nat,small: Z.Below(x,top(op))) -> Z.Below(x,100n):
  match op:
    case Single{}: A.room(x,10n,90n,small)
    case Tens{}: small
    case Units{}: small
    case Sum{}: small

def ok(test: Bool,+x: Nat) ->
  {S.checked(Bool.not(Bool.and(test,False{})),x) == S.word(x) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def quotient(+test: Bool,+x: Nat,sign: {Z.high(63n,x) == False{} : Bool}) ->
  {S.checked(Bool.not(Bool.and(test,False{})),S.quotient(x,10n)) == S.word(Nat.div(x,10n)) : S.Value}:
  %Equal.sym(Nat,S.quotient(x,10n),Nat.div(x,10n),U.positive_div(x,9n,sign,{==})) :
    {S.checked(Bool.not(Bool.and(test,False{})),_) == S.word(Nat.div(x,10n)) : S.Value}
  ok(test,Nat.div(x,10n))

def active(+op: Digit,+p: S.Policy,+c: Bool,+x: Nat,
           small: Z.Below(x,top(op)) & Z.Below(x,top(op)),
           pos: {Z.high(63n,x) == False{} : Bool}, sign: {Z.high(63n,x) == False{} : Bool}) ->
  D.Joint(input(op,p,c,x),output(op,x),result(op,x)):
  (a,b) = small
  %Equal.sym(S.Value,S.divide(False{},x,10n),S.word(Nat.div(x,10n)),
    quotient(S.negative_equal(63n,x),x,pos)) :
    D.Joint(D.cast(c,exact(op,p,x,_,S.remainder(x,10n))),output(op,x),result(op,x))
  %Equal.sym(S.Value,S.remainder(x,10n),S.word(Nat.mod(x,10n)),U.positive_mod(x,10n,sign,{==})) :
    D.Joint(D.cast(c,exact(op,p,x,S.word(Nat.div(x,10n)),_)),output(op,x),result(op,x))
  split(op,p,c,x,Nat.div(x,10n),Nat.mod(x,10n),D.two(9n,x,enough(op,x,a)),b)

# The checked program uses a conjunction. Wasm exits first for x < lo
# and then for x >= hi, so the two guards have different shapes.
def original(lo: Cmp,hi: Cmp,v: S.Value) -> S.Value:
  S.choose(S.choose(S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)),S.bit(False{})),v,S.word(0n))

def compiled(lo: Cmp,hi: Cmp,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(lo)),S.word(0n),
    S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),v))

def expected(lo: Cmp,hi: Cmp,x: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_lt(lo),0n,Bool.pick(Nat,Cmp.is_ge(hi),0n,x))

def Route(+lo: Cmp,+hi: Cmp,+op: Digit,+p: S.Policy,+c: Bool,+x: Nat) -> Type:
  D.Joint(original(lo,hi,input(op,p,c,x)),compiled(lo,hi,output(op,x)),expected(lo,hi,result(op,x)))

def bound(+x: Nat,+n: Nat,h: {Nat.cmp(x,n) == LT{} : Cmp}) ->
  Z.Below(x,n) & Z.Below(x,n):
  C.twice(x,n,R.below(x,n,
    %Equal.sym(Cmp,Nat.cmp(x,n),LT{},h) : A.Truth(Cmp.is_lt(_))
    Unit{}))

def route(+lo: Cmp,+hi: Cmp,+op: Digit,+p: S.Policy,+c: Bool,+x: Nat,
          pos: {Z.high(63n,x) == False{} : Bool}, sign: {Z.high(63n,x) == False{} : Bool},
          upper: {Nat.cmp(x,top(op)) == hi : Cmp}) -> Route(lo,hi,op,p,c,x):
  match lo hi:
    case LT{} _: ({==},{==})
    case EQ{} EQ{}: ({==},{==})
    case EQ{} GT{}: ({==},{==})
    case GT{} EQ{}: ({==},{==})
    case GT{} GT{}: ({==},{==})
    case EQ{} LT{}: active(op,p,c,x,bound(x,top(op),upper),pos,sign)
    case GT{} LT{}: active(op,p,c,x,bound(x,top(op),upper),pos,sign)

def sign_case(+s: Bool,+op: Digit,+p: S.Policy,+c: Bool,+x: Nat,
              a: {Z.high(63n,x) == s : Bool}, b: {Z.high(63n,x) == s : Bool}) ->
  Route(Z.order(s,False{},x,bottom(op)),Z.order(s,False{},x,top(op)),op,p,c,x):
  match s:
    case True{}: ({==},{==})
    case False{}: route(Nat.cmp(x,bottom(op)),Nat.cmp(x,top(op)),op,p,c,x,a,b,{==})

def lower(op: Digit) -> {Z.high(63n,bottom(op)) == False{} : Bool}:
  match op:
    case Single{}: {==}
    case Tens{}: {==}
    case Units{}: {==}
    case Sum{}: {==}

def upper(op: Digit) -> {Z.high(63n,top(op)) == False{} : Bool}:
  match op:
    case Single{}: {==}
    case Tens{}: {==}
    case Units{}: {==}
    case Sum{}: {==}

def start(+op: Digit,+x: Nat) -> Cmp:
  Z.compare(x,bottom(op))

def stop(+op: Digit,+x: Nat) -> Cmp:
  Z.compare(x,top(op))

def source(+op: Digit,+x: Nat,p: S.Policy,c: Bool) -> S.Value:
  original(start(op,x),stop(op,x),input(op,p,c,x))

def machine(+op: Digit,+x: Nat) -> S.Value:
  compiled(start(op,x),stop(op,x),output(op,x))

def value(+op: Digit,+x: Nat) -> Nat:
  expected(start(op,x),stop(op,x),result(op,x))

law agreement:
  for +op: Digit
  for +x: Nat
  for +p: S.Policy
  for +c: Bool
  D.Joint(source(op,x,p,c),machine(op,x),value(op,x))

def agreement(op,x,p,c):
  +op = op
  +x = x
  +s = Z.high(63n,x)
  %Equal.sym(Bool,Z.high(63n,bottom(op)),False{},lower(op)) :
    Route(Z.order(s,_,x,bottom(op)),stop(op,x),op,p,c,x)
  %Equal.sym(Bool,Z.high(63n,top(op)),False{},upper(op)) :
    Route(Z.order(s,False{},x,bottom(op)),Z.order(s,_,x,top(op)),op,p,c,x)
  sign_case(s,op,p,c,x,{==},{==})

def witness(+a: S.Value,+b: S.Value,+n: Nat,ok: D.Joint(a,b,n)) ->
  (&v:S.Atom -> {a == S.Good{v} : S.Value}):
  (s,w) = ok
  (S.Word{n},s)

def same(+a: S.Value,+b: S.Value,+c: S.Value,+n: Nat,
         p: D.Joint(a,c,n),q: D.Joint(b,c,n)) -> {a == b : S.Value}:
  (x,y) = p
  (z,u) = q
  Equal.trans(S.Value,a,S.word(n),b,x,Equal.sym(S.Value,b,S.word(n),z))

def link(+a: S.Value,+b: S.Value,+n: Nat,p: D.Joint(a,b,n)) -> {b == a : S.Value}:
  (s,w) = p
  Equal.trans(S.Value,b,S.word(n),a,w,Equal.sym(S.Value,a,S.word(n),s))

def total(+op: Digit,+x: Nat) ->
  (&a:S.Atom -> {source(op,x,S.Exact{},write(op)) == S.Good{a} : S.Value}):
  witness(source(op,x,S.Exact{},write(op)),machine(op,x),value(op,x),
    agreement(op,x,S.Exact{},write(op)))

def returns(+op: Digit,+x: Nat) ->
  {source(op,x,S.Exact{},write(op)) == source(op,x,S.Exact{},False{}) : S.Value}:
  same(source(op,x,S.Exact{},write(op)),source(op,x,S.Exact{},False{}),
    machine(op,x),value(op,x),agreement(op,x,S.Exact{},write(op)),agreement(op,x,S.Exact{},False{}))

def execution(+op: Digit,+x: Nat,+m: Nat) ->
  {machine(op,x) == source(op,x,S.Modulo{m},write(op)) : S.Value}:
  link(source(op,x,S.Modulo{m},write(op)),machine(op,x),value(op,x),
    agreement(op,x,S.Modulo{m},write(op)))
