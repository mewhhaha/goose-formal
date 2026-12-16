import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Signed.bend as Z

type Op is Data:
  Both{}
  Either{}
  Different{}
  Invert{}

# The source evaluates the truth table at each digit of the declared
# width. Wasm operates on an entire i32 or i64 carrier.
def bit(op: Op, a: Bool, b: Bool) -> Bool:
  match op:
    case Both{}: Bool.and(b,a)
    case Either{}: Bool.or(a,b)
    case Different{}: Bool.xor(b,a)
    case Invert{}: Bool.not(a)

def source(+op: Op, width: Nat, +x: Nat, +y: Nat) -> Nat:
  match width:
    case 0n: 0n
    case 1n+n: B.push(bit(op,B.odd(x),B.odd(y)),source(op,n,B.half(x),B.half(y)))

def machine(op: Op, +width: Nat, +x: Nat, y: Nat) -> Nat:
  match op:
    case Both{}: B.masked(width,x,y)
    case Either{}: B.value(B.union(B.digits(width,x),B.digits(width,y)))
    case Different{}: B.exclusive_bits(width,x,y)
    case Invert{}: B.exclusive_bits(width,x,Z.mask(width))

def both(+n: Nat, +x: Nat, +y: Nat) ->
  {source(Both{},n,x,y) == B.value(B.intersect(B.digits(n,x),B.digits(n,y))) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +b = Bool.and(B.odd(y),B.odd(x))
      +tail = B.intersect(B.digits(k,B.half(x)),B.digits(k,B.half(y)))
      %Equal.sym(Nat,B.value(b <> tail),B.push(b,B.value(tail)),B.prepend(b,tail)) :
        {source(Both{},1n+k,x,y) == _ : Nat}
      %both(k,B.half(x),B.half(y)) : {source(Both{},1n+k,x,y) == B.push(b,_) : Nat}
      {==}

def either(+n: Nat, +x: Nat, +y: Nat) ->
  {source(Either{},n,x,y) == machine(Either{},n,x,y) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +b = Bool.or(B.odd(x),B.odd(y))
      +tail = B.union(B.digits(k,B.half(x)),B.digits(k,B.half(y)))
      %Equal.sym(Nat,B.value(b <> tail),B.push(b,B.value(tail)),B.prepend(b,tail)) :
        {source(Either{},1n+k,x,y) == _ : Nat}
      %either(k,B.half(x),B.half(y)) : {source(Either{},1n+k,x,y) == B.push(b,_) : Nat}
      {==}

def different(+n: Nat, +x: Nat, +y: Nat) ->
  {source(Different{},n,x,y) == machine(Different{},n,x,y) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %different(k,B.half(x),B.half(y)) :
        {source(Different{},1n+k,x,y) == B.push(Bool.xor(B.odd(y),B.odd(x)),_) : Nat}
      {==}

def flip(b: Bool) -> {Bool.not(b) == Bool.xor(True{},b) : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def inverted(+n: Nat, +x: Nat, +y: Nat) ->
  {source(Invert{},n,x,y) == machine(Invert{},n,x,y) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +lhs = source(Invert{},1n+k,x,y)
      +v = B.half(x)
      +m = Z.mask(k)
      %Equal.sym(Bool,B.odd(Z.mask(1n+k)),True{},M.one(m)) :
        {lhs == B.push(Bool.xor(_,B.odd(x)),B.exclusive_bits(k,v,B.half(Z.mask(1n+k)))) : Nat}
      %Equal.sym(Nat,B.half(Z.mask(1n+k)),m,M.next(m)) :
        {lhs == B.push(Bool.xor(True{},B.odd(x)),B.exclusive_bits(k,v,_)) : Nat}
      %flip(B.odd(x)) : {lhs == B.push(_,B.exclusive_bits(k,v,m)) : Nat}
      %inverted(k,v,B.half(y)) : {lhs == B.push(Bool.not(B.odd(x)),_) : Nat}
      {==}

def full(+op: Op, +n: Nat, +x: Nat, +y: Nat) ->
  {source(op,n,x,y) == machine(op,n,x,y) : Nat}:
  match op:
    case Both{}:
      %Equal.sym(Nat,B.masked(n,x,y),B.value(B.intersect(B.digits(n,x),B.digits(n,y))),B.and_digits(n,x,y)) :
        {source(Both{},n,x,y) == _ : Nat}
      both(n,x,y)
    case Either{}: either(n,x,y)
    case Different{}: different(n,x,y)
    case Invert{}: inverted(n,x,y)

def cut(+op: Op, +n: Nat, +extra: Nat, +x: Nat, +y: Nat) ->
  {B.low(n,source(op,Nat.add(n,extra),x,y)) == source(op,n,x,y) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +b = bit(op,B.odd(x),B.odd(y))
      +tail = source(op,Nat.add(k,extra),B.half(x),B.half(y))
      %Equal.sym(Nat,B.low(1n+k,B.push(b,tail)),B.push(b,B.low(k,tail)),M.kept_bit(k,b,tail)) :
        {_ == source(op,1n+k,x,y) : Nat}
      %cut(op,k,extra,B.half(x),B.half(y)) : {B.push(b,B.low(k,tail)) == B.push(b,_) : Nat}
      {==}

def Agreement(+op: Op, +width: Nat, +extra: Nat) -> Type:
  @+x:Nat -> @+y:Nat ->
  {B.low(width,machine(op,Nat.add(width,extra),x,y)) == source(op,width,x,y) : Nat}

law certify:
  for +op: Op
  for +width: Nat
  for +extra: Nat
  Agreement(op,width,extra)

def certify(op,width,extra):
  +op = op
  +width = width
  +extra = extra
  +x => +y =>
    %full(op,Nat.add(width,extra),x,y) :
      {B.low(width,_) == source(op,width,x,y) : Nat}
    cut(op,width,extra,x,y)
