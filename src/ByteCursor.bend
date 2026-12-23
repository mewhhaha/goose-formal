import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Endian.bend as E
import ./Positive.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as T
import ./Wasm.bend as W

# Reads through an i64& cursor. The cursor is a signed word, the length
# is an arbitrary logical size, and the source guard is a signed
# comparison. The access itself is checked without a sign.

def never(-P: Type, x: Empty) -> P:
  match x:

def absurd(ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_)
  Unit{}

def sign(+high: Bool, +v: Nat,
         ok: {S.bit(Cmp.is_ge(Z.order(high,False{},v,0n))) == S.bit(True{}) : S.Value}) ->
  {high == False{} : Bool}:
  match high:
    case False{}:
      {==}
    case True{}:
      never({True{} == False{} : Bool},absurd(ok))

# The source rejects any access that is not strictly inside the slice.
def loaded(+xs: List<&2, Nat>, +i: Nat) -> S.Value:
  S.widen_unsigned(S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i)))

def fetched(xs: List<&2, Nat>, i: Nat) ->
  {loaded(xs,i) == S.choose(S.bit(Nat.is_lt(i,S.count(xs))),S.word(W.byte(xs,i)),S.Fault{}) : S.Value}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      {==}
    case h <> t 0n:
      %Equal.sym(Cmp,Nat.cmp(0n,1n+S.count(t)),LT{},{==}) :
        {S.widen_unsigned(S.within(Cmp.is_lt(_),S.word(h))) == S.choose(S.bit(Cmp.is_lt(_)),S.word(h),S.Fault{}) : S.Value}
      {==}
    case h <> t 1n+j:
      fetched(t,j)

def hit(xs: List<&2, Nat>, i: Nat, fit: Z.Below(i,S.count(xs))) ->
  {loaded(xs,i) == S.word(W.byte(xs,i)) : S.Value}:
  match xs i:
    case Nil{} 0n:
      match fit:
    case Nil{} 1n+j:
      match fit:
    case h <> t 0n:
      {==}
    case h <> t 1n+j:
      hit(t,j,fit)

def under(+v: Nat, +n: Nat, order: {Nat.cmp(v,n) == LT{} : Cmp}) -> Z.Below(v,n):
  R.below(v,n,
    %Equal.sym(Cmp,Nat.cmp(v,n),LT{},order) : A.Truth(Cmp.is_lt(_))
    Unit{})

def twice(+v: Nat, +n: Nat, order: {Nat.cmp(v,n) == LT{} : Cmp}) -> Z.Below(v,n) & Z.Below(v,n):
  C.twice(v,n,under(v,n,order))

def lengths(-F: Cmp -> Type, +k: Nat, +v: Nat, +n: Nat, +high: Bool, link: {Z.high(k,n) == high : Bool},
            large: F(GT{}), small: Z.Below(n,Z.weight(k)) -> F(Nat.cmp(v,n))) ->
  F(Z.order(False{},high,v,n)):
  match high:
    case True{}:
      large
    case False{}:
      small(P.below(k,n,
        %Equal.sym(Bool,Z.high(k,n),False{},link) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
        {==}))

# A logical length with its sign bit set compares below every valid
# position. Otherwise the length fits and the comparison is unsigned.
def length(-F: Cmp -> Type, +k: Nat, +v: Nat, +n: Nat, high: F(GT{}),
           small: Z.Below(n,Z.weight(k)) -> F(Nat.cmp(v,n))) -> F(Z.order(False{},Z.high(k,n),v,n)):
  lengths(F,k,v,n,Z.high(k,n),{==},high,small)

def advanced(+k: Nat, +v: Nat, +n: Nat, inside: Z.Below(v,n), fit: Z.Below(n,Z.weight(k))) ->
  Z.Below(Nat.add(v,1n),Z.weight(k)):
  %Equal.sym(Nat,Nat.add(v,1n),1n+v,A.swap(v,1n)) : Z.Below(_,Z.weight(k))
  T.grow(1n+v,1n+n,Z.weight(k),inside,fit)

# The checked increment cannot overflow after a successful comparison.
# Keep the width open here so that the sign weight stays symbolic.
def next(+k: Nat, +v: Nat, +n: Nat, inside: Z.Below(v,n), fit: Z.Below(n,Z.weight(k))) ->
  {S.checked(S.safe(S.Plus{},k,v,1n),S.sum(1n+k,v,1n)) == S.word(Nat.add(v,1n)) : S.Value}:
  P.exact(k,v,1n,C.twice(Nat.add(v,1n),Z.weight(k),advanced(k,v,n,inside,fit)))

# Four checked reads in little-endian order. Every join adds a byte
# just above the bits already gathered.
def four(a: Nat, b: Nat, c: Nat, d: Nat) -> Nat:
  B.join(24n,B.join(16n,B.join(8n,a,b),c),d)

# The specification reads base-256 digits, starting from the lowest.
def word(+xs: List<&2, Nat>, +v: Nat) -> Nat:
  E.decode([W.byte(xs,v),W.byte(xs,Nat.add(v,1n)),W.byte(xs,Nat.add(v,2n)),W.byte(xs,Nat.add(v,3n))])

def digits(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {four(a,b,c,d) == E.decode([a,b,c,d]) : Nat}:
  %E.four_bytes(a,b,c,d) : {four(a,b,c,d) == _ : Nat}
  B.regroup(16n,8n,B.join(8n,a,b),c,d)

def merge(+p: S.Policy, k: Nat, old: S.Value, x: S.Value) -> S.Value:
  S.binary(S.Join{k,True{}},p,old,x)

def merged(+p: S.Policy, a: S.Value, b: S.Value, c: S.Value, d: S.Value) -> S.Value:
  merge(p,24n,merge(p,16n,merge(p,8n,a,b),c),d)

# The last byte inside the slice puts all four inside.
def joined(xs: List<&2, Nat>, v: Nat, fit: Z.Below(Nat.add(v,3n),S.count(xs))) ->
  {merged(S.Exact{},loaded(xs,v),loaded(xs,Nat.add(v,1n)),loaded(xs,Nat.add(v,2n)),loaded(xs,Nat.add(v,3n))) ==
    S.word(word(xs,v)) : S.Value}:
  match xs v:
    case Nil{} 0n:
      match fit:
    case Nil{} 1n+j:
      match fit:
    case a <> Nil{} 0n:
      match fit:
    case a <> b <> Nil{} 0n:
      match fit:
    case a <> b <> c <> Nil{} 0n:
      match fit:
    case +a <> +b <> +c <> +d <> t 0n:
      %digits(a,b,c,d) : {S.word(four(a,b,c,d)) == S.word(_) : S.Value}
      {==}
    case h <> t 1n+j:
      joined(t,j,fit)

def both(+a: Bool, +b: Bool, ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}:
      ({==},{==})
    case True{} False{}:
      never({True{} == True{} : Bool} & {False{} == True{} : Bool},absurd(ok))
    case False{} _:
      never({False{} == True{} : Bool} & {b == True{} : Bool},absurd(ok))

def low(+high: Bool, ok: {Bool.not(high) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}:
      {==}
    case True{}:
      never({True{} == False{} : Bool},absurd(
        %ok : {S.bit(False{}) == S.bit(_) : S.Value}
        {==}))

def zero(k: Nat, slow: Bool, +sum: Bool) ->
  {Bool.pick(Bool,Bool.or(Z.high(k,0n),False{}),slow,sum) == sum : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+n:
      {==}

# For a nonnegative cursor and a small width the checked addition only
# asks whether the sum still has a clear sign bit.
def room(+k: Nat, +v: Nat, +j: Nat, first: {Z.high(k,v) == False{} : Bool},
         second: {Z.high(k,1n+j) == False{} : Bool}) ->
  {S.safe(S.Plus{},k,v,1n+j) == Bool.not(Z.high(k,Nat.add(v,1n+j))) : Bool}:
  match v:
    case 0n:
      %Equal.sym(Bool,Z.high(k,1n+j),False{},second) :
        {Bool.pick(Bool,Bool.or(Z.high(k,0n),_),S.test(S.Plus{},k,S.rank(k,0n),S.rank(k,1n+j)),
          Bool.not(Z.high(k,1n+j))) == Bool.not(Z.high(k,1n+j)) : Bool}
      zero(k,S.test(S.Plus{},k,S.rank(k,0n),S.rank(k,1n+j)),Bool.not(Z.high(k,1n+j)))
    case 1n+i:
      +sum = Bool.not(Z.high(k,Nat.add(1n+i,1n+j)))
      +slow = S.test(S.Plus{},k,S.rank(k,1n+i),S.rank(k,1n+j))
      %Equal.sym(Bool,Z.high(k,1n+i),False{},first) :
        {Bool.pick(Bool,Bool.or(_,Z.high(k,1n+j)),slow,sum) == sum : Bool}
      %Equal.sym(Bool,Z.high(k,1n+j),False{},second) :
        {Bool.pick(Bool,_,slow,sum) == sum : Bool}
      {==}

# Four bytes past a valid position, both as a value and as a bound.
def reach(+v: Nat, +n: Nat, order: {Nat.is_le(Nat.add(v,4n),n) == True{} : Bool}) ->
  Z.Below(Nat.add(v,3n),n):
  %A.right_succ(v,3n) : Z.Below(_,1n+n)
  R.below(Nat.add(v,4n),1n+n,
    %Equal.sym(Bool,Nat.is_lt(Nat.add(v,4n),1n+n),Nat.is_le(Nat.add(v,4n),n),Z.closed(Nat.add(v,4n),n)) : A.Truth(_)
    %Equal.sym(Bool,Nat.is_le(Nat.add(v,4n),n),True{},order) : A.Truth(_)
    Unit{})
