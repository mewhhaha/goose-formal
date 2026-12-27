import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Bounds.bend as A
import ./Arithmetic.bend as D
import ./DistanceIndex.bend as I

# When the right slice is longer, the negative difference is 2h-y
# with 0 < y < h. Keep this as h+(h-y) to expose the sign bit and rank
# without expanding a word-size numeral.
def cancel(x: Nat,y: Nat) -> {Nat.sub(Nat.add(x,y),x) == y : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i j: cancel(i,j)

def undo(+x: Nat,+y: Nat,+m: Nat,eq: {Nat.add(x,y) == m : Nat}) ->
  {Nat.sub(m,x) == y : Nat}:
  %eq : {Nat.sub(_,x) == y : Nat} cancel(x,y)

def padded(+h: Nat,y: Nat) -> Nat:
  Nat.add(h,Nat.sub(h,y))

def pair(+k: Nat,+y: Nat,fit: Z.Below(y,Z.weight(k))) ->
  {Nat.add(y,padded(Z.weight(k),y)) == Z.weight(1n+k) : Nat}:
  +h = Z.weight(k)
  %O.halves(k) : {Nat.add(y,padded(h,y)) == _ : Nat}
  %Equal.sym(Nat,Nat.add(y,padded(h,y)),Nat.add(h,Nat.add(y,Nat.sub(h,y))),M.swap_middle(y,h,Nat.sub(h,y))) :
    {_ == Nat.add(h,h) : Nat}
  %O.restore(h,y,A.weaken(y,h,fit)) : {Nat.add(h,Nat.add(y,Nat.sub(h,y))) == Nat.add(h,_) : Nat}
  {==}

def large(x: Nat,y: Nat) -> {Nat.is_ge(Nat.add(x,y),x) == True{} : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i j: large(i,j)

def sign(+k: Nat,+y: Nat) -> {Z.high(k,padded(Z.weight(k),y)) == True{} : Bool}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,padded(h,y)),Nat.is_ge(padded(h,y),h),Z.sign_threshold(k,padded(h,y))) :
    {_ == True{} : Bool}
  large(h,Nat.sub(h,y))

def rank(+k: Nat,+y: Nat) ->
  {S.rank(k,padded(Z.weight(k),y)) == Nat.sub(Z.weight(k),y) : Nat}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,padded(h,y)),True{},sign(k,y)) :
    {S.offset(_,h,padded(h,y)) == Nat.sub(h,y) : Nat}
  cancel(h,Nat.sub(h,y))

def equation(+k: Nat,+y: Nat,fit: Z.Below(y,Z.weight(k))) ->
  M.Equation(S.Minus{},k,S.rank(k,0n),S.rank(k,padded(Z.weight(k),y)),Nat.add(Z.weight(k),y)):
  +h = Z.weight(k)
  +d = padded(h,y)
  +r = Nat.sub(h,y)
  +w = Nat.add(h,y)
  %Equal.sym(Nat,S.rank(k,0n),h,M.zero(k)) : {Nat.add(S.rank(k,d),w) == Nat.add(_,h) : Nat}
  %Equal.sym(Nat,S.rank(k,d),r,rank(k,y)) : {Nat.add(_,w) == Nat.add(h,h) : Nat}
  %Equal.sym(Nat,Nat.add(r,w),Nat.add(h,Nat.add(r,y)),M.swap_middle(r,h,y)) :
    {_ == Nat.add(h,h) : Nat}
  %D.restore(h,y,A.weaken(y,h,fit)) : {Nat.add(h,Nat.add(r,y)) == Nat.add(h,_) : Nat}
  {==}

def safe(+k: Nat,+y: Nat,fit: Z.Below(y,Z.weight(k)) & Z.Below(y,Z.weight(k))) ->
  {S.safe(S.Minus{},k,0n,padded(Z.weight(k),y)) == True{} : Bool}:
  (p,q) = fit
  +h = Z.weight(k)
  +d = padded(h,y)
  %M.correct(S.Minus{},k,0n,d,Unit{}) : {_ == True{} : Bool}
  M.complete(S.Minus{},k,S.rank(k,0n),S.rank(k,d),Nat.add(h,y),
    %O.halves(k) : Z.Below(Nat.add(h,y),_) A.offset_below(h,y,h,p),equation(k,y,q))

def opposite(+k: Nat,+y: Nat,fit: Z.Below(y,Z.weight(k))) ->
  {S.difference(1n+k,0n,padded(Z.weight(k),y)) == y : Nat}:
  +d = padded(Z.weight(k),y)
  undo(d,y,Z.weight(1n+k),
    %A.swap(y,d) : {_ == Z.weight(1n+k) : Nat} pair(k,y,fit))

def negate(+x: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(x))

def absolute(+x: Nat) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(0n)),negate(x),S.word(x))

def zero_sign(k:Nat) -> {Z.high(k,0n) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+n: {==}

def opposite_value(+k:Nat,+x:Nat) -> S.Value:
  S.calculate_at(k,S.Minus{},False{},S.Exact{},S.word(0n),S.word(x))

def magnitude(+k:Nat,+x:Nat) -> S.Value:
  +c = Z.order(Z.high(k,x),Z.high(k,0n),x,0n)
  S.choose(S.bit(Cmp.is_lt(c)),opposite_value(k,x),S.word(x))

def opposite_small(+k:Nat,+x:Nat,+y:Nat,encoded:{x == padded(Z.weight(k),y) : Nat},
                   fit: Z.Below(y,Z.weight(k)) & Z.Below(y,Z.weight(k)) & Z.Below(y,Z.weight(k))) ->
  {magnitude(k,x) == S.word(y) : S.Value}:
  (p,(q,r)) = fit
  +d = padded(Z.weight(k),y)
  %Equal.sym(Nat,x,d,encoded) : {magnitude(k,_) == S.word(y) : S.Value}
  %Equal.sym(Bool,Z.high(k,d),True{},sign(k,y)) :
    {S.choose(S.bit(Cmp.is_lt(Z.order(_,Z.high(k,0n),d,0n))),opposite_value(k,d),S.word(d)) == S.word(y) : S.Value}
  %Equal.sym(Bool,Z.high(k,0n),False{},zero_sign(k)) :
    {S.choose(S.bit(Cmp.is_lt(Z.order(True{},_,d,0n))),opposite_value(k,d),S.word(d)) == S.word(y) : S.Value}
  %Equal.sym(Bool,S.safe(S.Minus{},k,0n,d),True{},safe(k,y,(p,q))) :
    {S.checked(_,S.difference(1n+k,0n,d)) == S.word(y) : S.Value}
  %opposite(k,y,r) : {S.word(S.difference(1n+k,0n,d)) == S.word(_) : S.Value}
  {==}

def absolute_at(+k:Nat,+x:Nat,+y:Nat,width:{k == 63n : Nat},answer:{magnitude(k,x) == S.word(y) : S.Value}) ->
  {absolute(x) == S.word(y) : S.Value}:
  %width : {magnitude(_,x) == S.word(y) : S.Value}
  answer

def reversed(+k:Nat,+x:Nat,fit: Z.Below(1n+x,Z.weight(k)) & Z.Below(1n+x,Z.weight(k)) &
              Z.Below(1n+x,Z.weight(k)) & Z.Below(1n+x,Z.weight(k))) ->
  {magnitude(k,S.difference(1n+k,0n,1n+x)) == S.word(1n+x) : S.Value}:
  (a,rest) = fit
  +y : Nat = 1n+x
  opposite_small(k,S.difference(1n+k,0n,y),y,
    undo(y,padded(Z.weight(k),y),Z.weight(1n+k),pair(k,y,a)),rest)

def negative(+x: Nat,ok: {Nat.is_lt(1n+x,65n) == True{} : Bool}) ->
  {absolute(S.difference(64n,0n,1n+x)) == S.word(1n+x) : S.Value}:
  +y : Nat = 1n+x
  +fit = I.widen(y,65n,131n,ok,{==})
  absolute_at(63n,S.difference(64n,0n,y),y,{==},
    reversed(63n,x,(I.word(y,fit),(I.word(y,fit),(I.word(y,fit),I.word(y,fit))))))

def above(+x:Nat,order:{Z.compare(x,0n) == GT{} : Cmp}) ->
  {absolute(x) == S.word(x) : S.Value}:
  %Equal.sym(Cmp,Z.compare(x,0n),GT{},order) :
    {S.choose(S.bit(Cmp.is_lt(_)),negate(x),S.word(x)) == S.word(x) : S.Value}
  {==}

def positive(+x: Nat,ok: {Nat.is_lt(1n+x,65n) == True{} : Bool}) ->
  {absolute(1n+x) == S.word(1n+x) : S.Value}:
  above(1n+x,I.order(1n+x,0n,I.widen(1n+x,65n,131n,ok,{==}),{==}))

def zero_left(+k:Nat,+j:Nat,low:{Z.high(k,1n+j) == False{} : Bool}) ->
  {S.safe(S.Minus{},k,0n,1n+j) == True{} : Bool}:
  +test = S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))
  %Equal.sym(Bool,Z.high(k,1n+j),False{},low) :
    {Bool.or(Bool.not(Bool.or(Z.high(k,0n),_)),test) == True{} : Bool}
  %Equal.sym(Bool,Z.high(k,0n),False{},zero_sign(k)) :
    {Bool.or(Bool.not(Bool.or(_,False{})),test) == True{} : Bool}
  {==}

def checked(+a: Nat,+b: Nat,fa: {Nat.is_lt(a,65n) == True{} : Bool},fb: {Nat.is_lt(b,65n) == True{} : Bool}) ->
  {S.safe(S.Minus{},63n,a,b) == True{} : Bool}:
  match a b:
    case _ 0n: {==}
    case 0n 1n++j: zero_left(63n,j,I.high(1n+j,I.widen(1n+j,65n,131n,fb,{==})))
    case 1n++i 1n++j: I.subtract(i,j,I.widen(1n+i,65n,131n,fa,{==}),I.widen(1n+j,65n,131n,fb,{==}))
