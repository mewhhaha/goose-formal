import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# Facts about replacing an array by a longer one whose new suffix
# repeats one row. The machine publishes the old length plus the number
# of missing elements. The source publishes the requested length.
def conflict(bad: {False{} == True{} : Bool}) -> Empty:
  %bad : Bool.pick(Type,_,Empty,Unit)
    Unit{}

def repeated(+k: Nat, +cells: List<&2,S.Cell>) -> {S.rows(S.repeated_cells(k,cells)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+n:
      +n = n
      %Equal.sym(Nat,S.rows(S.repeated_cells(n,cells)),n,repeated(n,cells)) : {1n+_ == 1n+n : Nat}
        {==}

def joined(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.rows(S.join_rows(xs,ys)) == Nat.add(S.rows(xs),S.rows(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      +t = t
      %joined(t,ys) : {1n+S.rows(S.join_rows(t,ys)) == 1n+_ : Nat}
        {==}

# The old length and the shortfall add up to the requested length.
def filled(n: Nat, t: Nat, more: {Nat.is_lt(n,t) == True{} : Bool}) ->
  {Nat.add(n,S.shortfall(n,t)) == t : Nat}:
  match n t:
    case 0n 0n: Empty.absurd({0n == 0n : Nat},conflict(more))
    case 0n 1n+j: {==}
    case 1n+i 0n: Empty.absurd({1n+Nat.add(i,0n) == 0n : Nat},conflict(more))
    case 1n+i 1n+j:
      +i = i
      +j = j
      %filled(i,j,more) : {1n+Nat.add(i,S.shortfall(i,j)) == 1n+_ : Nat}
        {==}

def flipped(a: Nat, b: Nat) -> {Nat.is_gt(b,a) == Nat.is_lt(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: flipped(i,j)

# A word with no bit at or above k has no higher bit either.
def next(k: Nat, x: Nat, low: {Z.high(k,x) == False{} : Bool}) -> {Z.high(1n+k,x) == False{} : Bool}:
  match k x:
    case _ 0n: {==}
    case 0n 1n+p: Empty.absurd({Z.high(1n,1n+p) == False{} : Bool},conflict(Equal.sym(Bool,True{},False{},low)))
    case 1n+j 1n+p: next(j,Nat.div(1n+p,2n),low)

def above(j: Nat, +k: Nat, +x: Nat, low: {Z.high(k,x) == False{} : Bool}) ->
  {Z.high(Nat.add(j,k),x) == False{} : Bool}:
  match j:
    case 0n: low
    case 1n+i:
      +i = i
      next(Nat.add(i,k),x,above(i,k,x,low))

def below(+k: Nat, +x: Nat, +low: {Z.high(k,x) == False{} : Bool}) -> Z.Below(x,Z.weight(k)):
  small : {Nat.is_lt(x,Z.weight(k)) == True{} : Bool} =
    %Z.within(k,x) : {_ == True{} : Bool}
    %Equal.sym(Bool,Z.high(k,x),False{},low) : {Bool.not(_) == True{} : Bool}
      {==}
  R.below(x,Z.weight(k),
    %Equal.sym(Bool,Nat.is_lt(x,Z.weight(k)),True{},small) : A.Truth(_)
      Unit{})

def bits(+k: Nat, +x: Nat, +low: {Z.high(k,x) == False{} : Bool}) -> {B.low(k,x) == x : Nat}:
  B.recover(k,x,below(k,x,low))

# An index past the last element has a successor beyond the old length.
def beyond(n: Nat, i: Nat, past: {Nat.is_lt(i,n) == False{} : Bool}) -> {Nat.is_lt(n,1n+i) == True{} : Bool}:
  match n i:
    case 0n _: {==}
    case 1n+m 0n: Empty.absurd({Nat.is_lt(m,0n) == True{} : Bool},conflict(Equal.sym(Bool,True{},False{},past)))
    case 1n+m 1n+j: beyond(m,j,past)

def last(i: Nat) -> {Nat.is_lt(i,1n+i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+j: last(j)

def reversed(n: Nat, i: Nat) -> {Nat.is_le(n,i) == Bool.not(Nat.is_lt(i,n)) : Bool}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+m 0n: {==}
    case 1n+m 1n+j: reversed(m,j)

# Adding one to a nonnegative signed word cannot wrap.
def successor(+k: Nat, +i: Nat, +sign: {Z.high(k,i) == False{} : Bool}) ->
  {S.sum(1n+k,i,1n) == 1n+i : Nat}:
  +h = Z.weight(k)
  room : Z.Below(1n+i,Nat.add(h,h)) =
    %Equal.sym(Nat,Nat.add(h,h),1n+Nat.add(h,Z.mask(k)),A.right_succ(h,Z.mask(k))) : Z.Below(1n+i,_)
      A.room(i,h,Z.mask(k),below(k,i,sign))
  %Equal.sym(Nat,S.sum(1n+k,i,1n),Nat.mod(Nat.add(i,1n),Z.weight(1n+k)),D.addition(1n+k,i,1n)) : {_ == 1n+i : Nat}
  %Equal.sym(Nat,Nat.add(i,1n),1n+Nat.add(i,0n),A.right_succ(i,0n)) : {Nat.mod(_,Z.weight(1n+k)) == 1n+i : Nat}
  %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : {Nat.mod(1n+_,Z.weight(1n+k)) == 1n+i : Nat}
    R.exact(Z.mask(1n+k),1n+i,%O.halves(k) : Z.Below(1n+i,_) room)

# A resize with one fill cell leaves the prefix intact and supplies
# the missing rows. The cell can be a word or an all-ones sentinel.
def filled_rows(fill: S.Cell, +ys: List<&2,List<&2,Nat>>, n: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(ys,S.repeated_cells(S.shortfall(S.rows(ys),n),[fill]))

def fit_one(+fill: S.Cell, +ys: List<&2,List<&2,Nat>>, +n: Nat,
           +small: {Z.high(32n,n) == False{} : Bool}, more: {Nat.is_lt(S.rows(ys),n) == True{} : Bool}) ->
  {S.fit_rows(ys,n,[fill]) == S.table(filled_rows(fill,ys,n)) : S.Value}:
  +out = S.table(filled_rows(fill,ys,n))
  +fit = B.low(32n,n)
  +end = S.choose(S.bit(Nat.is_gt(fit,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),fit),[fill]),S.table(S.kept_rows(fit,ys)))
  %Equal.sym(Bool,Z.high(63n,n),False{},above(31n,32n,n,small)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,n)),end)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,n),False{},small) : {S.within(Bool.not(_),end) == out : S.Value}
  %Equal.sym(Nat,fit,n,bits(32n,n,small)) :
    {S.choose(S.bit(Nat.is_gt(_,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),_),[fill]),S.table(S.kept_rows(_,ys))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_gt(n,S.rows(ys)),True{},
    Equal.trans(Bool,Nat.is_gt(n,S.rows(ys)),Nat.is_lt(S.rows(ys),n),True{},flipped(S.rows(ys),n),more)) :
    {S.choose(S.bit(_),out,S.table(S.kept_rows(n,ys))) == out : S.Value}
  {==}

def zero() -> List<&2,S.Cell>:
  [S.Scalar{0n}]

def zero_rows(ys: List<&2,List<&2,Nat>>, n: Nat) -> List<&2,List<&2,Nat>>:
  filled_rows(S.Scalar{0n},ys,n)

def fit_zero(+ys: List<&2,List<&2,Nat>>, +n: Nat,
           +small: {Z.high(32n,n) == False{} : Bool}, more: {Nat.is_lt(S.rows(ys),n) == True{} : Bool}) ->
  {S.fit_rows(ys,n,zero()) == S.table(zero_rows(ys,n)) : S.Value}:
  fit_one(S.Scalar{0n},ys,n,small,more)
