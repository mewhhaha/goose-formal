import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Hash.bend as H
import ./Positive.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# If the mask ends in zero, so does the result. If it ends in one,
# either low bit is possible. In both cases the upper bits stay ordered.
def digit(bit: Bool, keep: Bool, +x: Nat, +y: Nat, ok: Z.Below(x,1n+y)) ->
  Z.Below(B.push(Bool.and(bit,keep),x),1n+B.push(bit,y)):
  match bit keep:
    case False{} _:
      B.doubled(x,y,ok)
    case True{} True{}:
      B.doubled(x,y,ok)
    case True{} False{}:
      B.lower(Z.twice(x),2n+Z.twice(y),B.doubled(x,y,ok))

law at_most:
  for +n: Nat
  for +x: Nat
  for +mask: Nat
  Z.Below(B.masked(n,x,mask),1n+mask)

def at_most(n,x,mask):
  match n mask:
    case 0n _:
      Unit{}
    case 1n+i 0n:
      Unit{}
    case 1n+ +i 1n+ +t:
      +x = x
      +m : Nat = 1n+t
      %B.unwind(m) : Z.Below(B.masked(1n+i,x,m),1n+_)
      digit(B.odd(m),B.odd(x),B.masked(i,B.half(x),B.half(m)),B.half(m),
        at_most(i,B.half(x),B.half(m)))

def selected(+n: Nat, +x: Nat, +mask: Nat) ->
  Z.Below(K.select(n,x,mask),1n+mask):
  %B.and_digits(n,x,mask) : Z.Below(_,1n+mask)
  at_most(n,x,mask)

def previous(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+y:
      y

def Positive(k: Nat, +x: Nat) -> Type:
  {S.bit(Cmp.is_gt(Z.order(Z.high(k,x),False{},x,0n))) == S.bit(True{}) : S.Value}

def impossible(ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_)
  Unit{}

def signs(+s: Bool, +x: Nat, ok: {S.bit(Cmp.is_gt(Z.order(s,False{},1n+x,0n))) == S.bit(True{}) : S.Value}) ->
  {s == False{} : Bool} & {S.bit(Bool.not(s)) == S.bit(True{}) : S.Value}:
  match s:
    case True{}:
      Empty.absurd({True{} == False{} : Bool} &
        {S.bit(Bool.not(True{})) == S.bit(True{}) : S.Value},impossible(ok))
    case False{}:
      ({==},{==})

def allowed(+k: Nat, +x: Nat, ok: Z.Below(x,Z.weight(k))) -> K.Allowed(k,x):
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,h),Z.sign_threshold(k,x)) :
    {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
  %Equal.sym(Cmp,Nat.cmp(x,h),LT{},O.less(x,h,ok)) :
    {S.bit(Bool.not(Cmp.is_ge(_))) == S.bit(True{}) : S.Value}
  {==}

def same(n: Nat, +x: Nat) -> {S.difference(n,x,0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

# Subtracting one from a positive signed count cannot overflow and
# leaves a mask below the sign weight.
def safe(+k: Nat, +t: Nat, clear: {Z.high(2n+k,1n+t) == False{} : Bool}) ->
  {S.safe(S.Minus{},2n+k,1n+t,1n) == True{} : Bool}:
  +w : Nat = 2n+k
  %Equal.sym(Bool,Z.high(w,1n+t),False{},clear) :
    {Bool.or(Bool.not(Bool.or(_,Z.high(w,1n))),
      S.test(S.Minus{},w,S.rank(w,1n+t),S.rank(w,1n))) == True{} : Bool}
  {==}

def subtract(+k: Nat, +x: Nat) -> S.Value:
  S.operands(k,S.Minus{},False{},S.Exact{},Some{S.Plain{x}},Some{1n})

def predecessor(+k: Nat, +t: Nat, clear: {Z.high(2n+k,1n+t) == False{} : Bool}) ->
  {subtract(2n+k,1n+t) == S.word(t) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Minus{},2n+k,1n+t,1n),True{},safe(k,t,clear)) :
    {S.checked(_,S.difference(3n+k,t,0n)) == S.word(t) : S.Value}
  %same(3n+k,t) : {S.word(S.difference(3n+k,t,0n)) == S.word(_) : S.Value}
  {==}

def finish(+k: Nat, x: Nat, count: Nat) -> S.Value:
  S.checked_signed(S.Exact{},k,
    S.binary(S.BitAnd{1n+k},S.Exact{},S.word(x),subtract(k,count)))

def Correct(v: S.Value, +n: Nat, +value: Nat, +count: Nat) -> Type:
  {v == S.word(K.select(n,value,previous(count))) : S.Value} &
    Z.Below(K.select(n,value,previous(count)),count)

def successor(+k: Nat, +x: Nat, +value: Nat, +t: Nat, same_value: {x == value : Nat},
              bounds: {Z.high(2n+k,1n+t) == False{} : Bool} & K.Allowed(2n+k,1n+t)) ->
  Correct(finish(2n+k,x,1n+t),3n+k,value,1n+t):
  (clear,fit) = bounds
  +w : Nat = 2n+k
  before = allowed(w,t,B.lower(t,Z.weight(w),P.below(w,1n+t,fit)))
  (%Equal.sym(S.Value,subtract(w,1n+t),S.word(t),predecessor(k,t,clear)) :
    {S.checked_signed(S.Exact{},w,S.binary(S.BitAnd{1n+w},S.Exact{},S.word(x),_)) ==
      S.word(K.select(1n+w,value,t)) : S.Value}
   K.checked(w,x,t,value,same_value,before),
   selected(1n+w,value,t))

law index:
  for +k: Nat
  for +x: Nat
  for +value: Nat
  for +count: Nat
  for same_value: {x == value : Nat}
  for ok: Positive(2n+k,count)
  Correct(finish(2n+k,x,count),3n+k,value,count)

def index(k,x,value,count,same_value,ok):
  match count:
    case 0n:
      Empty.absurd(Correct(finish(2n+k,x,0n),3n+k,value,0n),impossible(ok))
    case 1n+ +t:
      +k = k
      successor(k,x,value,t,same_value,signs(Z.high(2n+k,1n+t),t,ok))

def witness(+v: S.Value, +n: Nat, +value: Nat, +count: Nat, proof: Correct(v,n,value,count)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (eq,bound) = proof
  K.witness(v,K.select(n,value,previous(count)),eq)

# The lifetime read cache includes a third product before the shift.
def triple(+n: Nat, l: List<&2,Bool>, r: List<&2,Bool>, q: List<&2,Bool>, s: Nat, x: Nat, y: Nat, z: Nat) -> Nat:
  H.finish(n,s,H.xor(n,K.joined(n,l,r,x,y),K.scale(n,q,z)))

def raw(+n: Nat, l: List<&2,Bool>, r: List<&2,Bool>, q: List<&2,Bool>, x: Nat, y: Nat, z: Nat) -> Nat:
  B.exclusive(n,K.initial(n,l,r,x,y),S.by_literal(n,z,q))

def three(+n: Nat, +l: List<&2,Bool>, +r: List<&2,Bool>, +q: List<&2,Bool>,
          +s: Nat, +x: Nat, +y: Nat, +z: Nat) ->
  {K.shift_xor(n,s,raw(n,l,r,q,x,y,z)) == triple(n,l,r,q,s,x,y,z) : Nat}:
  +a = K.joined(n,l,r,x,y)
  +b = K.scale(n,q,z)
  K.spread(n,s,raw(n,l,r,q,x,y,z),H.xor(n,a,b),
    K.combined(n,K.initial(n,l,r,x,y),S.by_literal(n,z,q),a,b,
      K.joins(n,l,r,x,y),K.scaled(n,q,z)))

def slot(+v: S.Value, +x: Nat, +value: Nat, +count: Nat, body: {v == finish(63n,x,count) : S.Value},
         algorithm: {x == value : Nat}, ok: Positive(63n,count)) -> Correct(v,64n,value,count):
  %Equal.sym(S.Value,v,finish(63n,x,count),body) : Correct(_,64n,value,count)
  index(61n,x,value,count,algorithm,ok)

# A signed AND needs no concluding unsigned-to-signed conversion.
def signed_mask(+k: Nat, x: Nat, count: Nat) -> S.Value:
  S.binary(S.BitAnd{1n+k},S.Exact{},S.word(x),subtract(k,count))

def masked_index(+k: Nat, +x: Nat, +t: Nat, clear: {Z.high(2n+k,1n+t) == False{} : Bool}) ->
  Correct(signed_mask(2n+k,x,1n+t),3n+k,x,1n+t):
  (%Equal.sym(S.Value,subtract(2n+k,1n+t),S.word(t),predecessor(k,t,clear)) :
    {S.binary(S.BitAnd{3n+k},S.Exact{},S.word(x),_) == S.word(K.select(3n+k,x,t)) : S.Value}
   K.selection(3n+k,x,t,x,{==}),
   selected(3n+k,x,t))

law direct:
  for +k: Nat
  for +x: Nat
  for +count: Nat
  for ok: Positive(2n+k,count)
  Correct(signed_mask(2n+k,x,count),3n+k,x,count)

def direct(k,x,count,ok):
  match count:
    case 0n:
      Empty.absurd(Correct(signed_mask(2n+k,x,0n),3n+k,x,0n),impossible(ok))
    case 1n+ +t:
      +k = k
      +n : Nat = 2n+k
      masked_index(k,x,t,Pair.fst({Z.high(n,1n+t) == False{} : Bool},K.Allowed(n,1n+t),
        signs(Z.high(n,1n+t),t,ok)))
