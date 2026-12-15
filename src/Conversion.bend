import Base
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Complement.bend as C

# Values are x or -1-x. Widths count bits below the most significant
# bit, so a width parameter of 31 denotes an i32 or u32.
def Domain(unsigned: Bool, n: Nat, s: Bool, +x: Nat) -> Type:
  match unsigned:
    case True{}: {False{} == s : Bool} & Z.Below(x,Z.weight(1n+n))
    case False{}: Z.Below(x,Z.weight(n))

# Ordinary casts require representability. Explicit wrapping casts keep
# the low bits regardless of sign. The machine guard uses discarded bits.
def fits(unsigned: Bool, n: Nat, s: Bool, x: Nat) -> Bool:
  match unsigned:
    case True{}: Bool.and(Bool.not(s),Nat.is_lt(x,Z.weight(1n+n)))
    case False{}: Nat.is_lt(x,Z.weight(n))

def safe(unsigned: Bool, n: Nat, s: Bool, x: Nat) -> Bool:
  match unsigned:
    case True{}: Bool.and(Bool.not(s),Bool.not(Z.high(1n+n,x)))
    case False{}: Bool.not(Z.high(n,x))

def range(+unsigned: Bool, +n: Nat, +s: Bool, +x: Nat) ->
  {safe(unsigned,n,s,x) == fits(unsigned,n,s,x) : Bool}:
  match unsigned:
    case True{}:
      %Z.within(1n+n,x) : {safe(True{},n,s,x) == Bool.and(Bool.not(s),_) : Bool}
      {==}
    case False{}: Z.within(n,x)

type Op is Data:
  Cut{bits: Nat}
  Sign{top: Nat, extra: Nat}
  ZeroFill{bits: Nat, extra: Nat}

def convert(op: Op, bits: Nat) -> Nat:
  match op:
    case Cut{n}: B.low(n,bits)
    case Sign{top,k}: B.extend(top,k,bits)
    case ZeroFill{n,k}: B.fill(False{},n,k,bits)

def widening(u: Bool, top: Nat, k: Nat) -> Op:
  match u:
    case True{}: ZeroFill{1n+top,k}
    case False{}: Sign{top,k}

def extend_unsigned(+n: Nat, +k: Nat, +s: Bool, +x: Nat, valid: Domain(True{},n,s,x)) ->
  {B.fill(False{},1n+n,k,C.word(1n+n,s,x)) == C.word(Nat.add(1n+n,k),s,x) : Nat}:
  (+positive,fit) = valid
  %positive : {B.fill(False{},1n+n,k,C.word(1n+n,_,x)) == C.word(Nat.add(1n+n,k),_,x) : Nat}
  C.widen(1n+n,k,False{},x,fit)

def extend_signed(+n: Nat, +k: Nat, +s: Bool, +x: Nat,
                  valid: Domain(False{},n,s,x) & Domain(False{},n,s,x)) ->
  {B.extend(n,k,C.word(1n+n,s,x)) == C.word(Nat.add(1n+n,k),s,x) : Nat}:
  (a,b) = valid
  +bits = C.word(1n+n,s,x)
  %Equal.sym(Bool,Z.high(n,bits),s,C.sign(n,s,x,a)) :
    {B.fill(_,1n+n,k,bits) == C.word(Nat.add(1n+n,k),s,x) : Nat}
  C.widen(1n+n,k,s,x,C.grow(n,x,b))

def extend(+u: Bool, +n: Nat, +k: Nat, +s: Bool, +x: Nat, valid: Domain(u,n,s,x)) ->
  {convert(widening(u,n,k),C.word(1n+n,s,x)) == C.word(1n+Nat.add(n,k),s,x) : Nat}:
  match u:
    case True{}: extend_unsigned(n,k,s,x,valid)
    case False{}: extend_signed(n,k,s,x,C.twice(x,Z.weight(n),valid))

def checked(wrap: Bool, ok: Bool, value: Nat) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,Bool.or(wrap,ok),Some{value},None{})

def Agreement(+n: Nat, +m: Nat, +u: Bool, +v: Bool, +wrap: Bool, +op: Op) -> Type:
  @+s:Bool -> @+x:Nat -> Domain(u,n,s,x) ->
  {checked(wrap,safe(v,m,s,x),convert(op,C.word(1n+n,s,x))) ==
   checked(wrap,fits(v,m,s,x),C.word(1n+m,s,x)) : Maybe<&2,Nat>}

def wide(+n: Nat, +k: Nat, +u: Bool, +v: Bool, +wrap: Bool) ->
  Agreement(n,Nat.add(n,k),u,v,wrap,widening(u,n,k)):
  +s => +x => valid =>
    +m = Nat.add(n,k)
    +bits = convert(widening(u,n,k),C.word(1n+n,s,x))
    %range(v,m,s,x) :
      {checked(wrap,safe(v,m,s,x),bits) == checked(wrap,_,C.word(1n+m,s,x)) : Maybe<&2,Nat>}
    %extend(u,n,k,s,x,valid) :
      {checked(wrap,safe(v,m,s,x),bits) == checked(wrap,safe(v,m,s,x),_) : Maybe<&2,Nat>}
    {==}

def narrow(+m: Nat, +k: Nat, +u: Bool, +v: Bool, +wrap: Bool) ->
  Agreement(Nat.add(m,k),m,u,v,wrap,Cut{1n+m}):
  +s => +x => valid =>
    +bits = B.low(1n+m,C.word(Nat.add(1n+m,k),s,x))
    %range(v,m,s,x) :
      {checked(wrap,safe(v,m,s,x),bits) == checked(wrap,_,C.word(1n+m,s,x)) : Maybe<&2,Nat>}
    %C.lower(1n+m,k,s,x) :
      {checked(wrap,safe(v,m,s,x),bits) == checked(wrap,safe(v,m,s,x),_) : Maybe<&2,Nat>}
    {==}

# Keep powers of two symbolic during elaboration. Instantiating pad at
# zero gives the requested widths. A common positive pad also works.
def Wide(+top: Nat, +extra: Nat, +u: Bool, +v: Bool, +wrap: Bool) -> Type:
  @+pad:Nat -> Agreement(Nat.add(pad,top),Nat.add(Nat.add(pad,top),extra),
                         u,v,wrap,widening(u,Nat.add(pad,top),extra))

def Narrow(+top: Nat, +extra: Nat, +u: Bool, +v: Bool, +wrap: Bool) -> Type:
  @+pad:Nat -> Agreement(Nat.add(Nat.add(pad,top),extra),Nat.add(pad,top),
                         u,v,wrap,Cut{1n+Nat.add(pad,top)})

def prove_wide(+top: Nat, +extra: Nat, +u: Bool, +v: Bool, +wrap: Bool) ->
  Wide(top,extra,u,v,wrap):
  +pad => wide(Nat.add(pad,top),extra,u,v,wrap)

def prove_narrow(+top: Nat, +extra: Nat, +u: Bool, +v: Bool, +wrap: Bool) ->
  Narrow(top,extra,u,v,wrap):
  +pad => narrow(Nat.add(pad,top),extra,u,v,wrap)
