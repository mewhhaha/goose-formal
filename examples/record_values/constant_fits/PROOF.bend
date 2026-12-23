import Base
import ./Bits.bend as B
import ./Compiler.bend as T
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

# The two bounds and the two tests for u64, before any of them is known.
def form(e: Bool, n: Bool, w: Bool, lo: Bool, hi: Bool) -> Maybe<&2,Bool>:
  +wide = S.bit(w)
  S.predicate(S.choose(S.binary(S.And{},S.Exact{},S.bit(e),S.bit(n)),wide,
    S.binary(S.And{},S.Exact{},S.bit(lo),S.binary(S.Or{},S.Exact{},wide,S.bit(hi)))))

def plain(e: Bool, n: Bool, +w: Bool, lo: Bool, hi: Bool) -> Bool:
  Bool.pick(Bool,Bool.and(e,n),w,Bool.and(lo,Bool.or(w,hi)))

def settle(+e: Bool, +n: Bool, +w: Bool, +lo: Bool, +hi: Bool) ->
  {form(e,n,w,lo,hi) == Some{plain(e,n,w,lo,hi)} : Maybe<&2,Bool>}:
  match e n w lo:
    case True{} True{} _ _: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} _ False{}: {==}
    case False{} _ True{} True{}: {==}
    case False{} _ False{} True{}: {==}
    case False{} _ _ False{}: {==}

# Comparing with zero reads the sign.
def below(+s: Bool, +v: Nat) -> {Cmp.is_lt(Z.order(s,False{},v,0n)) == s : Bool}:
  match s v:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+p: {==}

def above(+s: Bool, +v: Nat) -> {Cmp.is_ge(Z.order(s,False{},v,0n)) == Bool.not(s) : Bool}:
  match s v:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+p: {==}

# A number with a bit at or above k + 1 has one at or above k.
def lower(+k: Nat, +x: Nat, up: {Z.high(1n+k,x) == True{} : Bool}) -> {Z.high(k,x) == True{} : Bool}:
  match k x:
    case _ 0n: up
    case 0n 1n+p: {==}
    case 1n+j 1n+p: lower(j,Nat.div(1n+p,2n),up)

def drop(+n: Nat, +k: Nat, +x: Nat, up: {Z.high(Nat.add(n,k),x) == True{} : Bool}) -> {Z.high(k,x) == True{} : Bool}:
  match n:
    case 0n: up
    case 1n++m: drop(m,k,x,lower(Nat.add(m,k),x,up))

# In each lemma e says that the constant is a u64, s that its top bit is
# set and h that it has a bit at or above the width of the target.
def Tops(s: Bool, h: Bool) -> Type:
  @up: {s == True{} : Bool} -> {h == True{} : Bool}

def signed(+e: Bool, +s: Bool, +d: Bool, +h: Bool, top: Tops(s,h)) ->
  {plain(e,s,False{},Bool.or(Bool.not(s),d),Bool.or(s,Bool.not(h))) ==
    Bool.pick(Bool,Bool.and(Bool.not(e),s),Bool.or(Bool.not(s),d),Bool.not(h)) : Bool}:
  match e s d:
    case True{} True{} _:
      %Equal.sym(Bool,h,True{},top({==})) : {False{} == Bool.not(_) : Bool}
      {==}
    case True{} False{} _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def unsigned(+e: Bool, +s: Bool, +h: Bool, top: Tops(s,h)) ->
  {plain(e,s,False{},Bool.not(s),Bool.or(s,Bool.not(h))) ==
    Bool.and(Bool.not(Bool.and(Bool.not(e),s)),Bool.not(h)) : Bool}:
  match e s:
    case True{} True{}:
      %Equal.sym(Bool,h,True{},top({==})) : {False{} == Bool.not(_) : Bool}
      {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def word(+e: Bool, +s: Bool, +hi: Bool) ->
  {plain(e,s,True{},Bool.not(s),hi) == Bool.not(Bool.and(Bool.not(e),s)) : Bool}:
  match e s:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Fits(+v: Nat, +own: Nat, +ty: Nat) -> Type:
  {Model.run(v,own,ty) == Some{L.holds(T.primitive(ty),L.negative(v,own),v)} : Maybe<&2,Bool>}

# Name the sign, then use the rule for the kind of target.
def conclude(+e: Bool, +v: Nat, +w: Bool, +lo: Bool, +hi: Bool, +out: Bool,
             rule: {plain(e,Z.high(63n,v),w,lo,hi) == out : Bool}) ->
  {form(e,Cmp.is_lt(Z.compare(v,0n)),w,lo,hi) == Some{out} : Maybe<&2,Bool>}:
  %Equal.sym(Bool,Cmp.is_lt(Z.order(Z.high(63n,v),False{},v,0n)),Z.high(63n,v),below(Z.high(63n,v),v)) :
    {form(e,_,w,lo,hi) == Some{out} : Maybe<&2,Bool>}
  %rule : {form(e,Z.high(63n,v),w,lo,hi) == Some{_} : Maybe<&2,Bool>}
  settle(e,Z.high(63n,v),w,lo,hi)

def deep(+k: Nat, +v: Nat) -> Bool:
  Z.high(Nat.sub(64n,k),1n+B.high(k,v))

def ranged(+k: Nat, +v: Nat, +own: Nat, top: Tops(Z.high(63n,v),Z.high(k,v))) ->
  {form(Nat.is_eq(own,9n),Cmp.is_lt(Z.compare(v,0n)),False{},S.lower_bound(k,v),Z.fits(k,v)) ==
    Some{L.between(k,L.negative(v,own),v)} : Maybe<&2,Bool>}:
  +e = Nat.is_eq(own,9n)
  +s = Z.high(63n,v)
  conclude(e,v,False{},S.lower_bound(k,v),Z.fits(k,v),L.between(k,L.negative(v,own),v),signed(e,s,deep(k,v),Z.high(k,v),top))

def counted(+n: Nat, +v: Nat, +own: Nat, top: Tops(Z.high(63n,v),Z.high(n,v))) ->
  {form(Nat.is_eq(own,9n),Cmp.is_lt(Z.compare(v,0n)),False{},Cmp.is_ge(Z.compare(v,0n)),Z.fits(n,v)) ==
    Some{Bool.and(Bool.not(L.negative(v,own)),Bool.not(Z.high(n,v)))} : Maybe<&2,Bool>}:
  +e = Nat.is_eq(own,9n)
  +s = Z.high(63n,v)
  +out = Bool.and(Bool.not(L.negative(v,own)),Bool.not(Z.high(n,v)))
  %Equal.sym(Bool,Cmp.is_ge(Z.order(s,False{},v,0n)),Bool.not(s),above(s,v)) :
    {form(e,Cmp.is_lt(Z.compare(v,0n)),False{},_,Z.fits(n,v)) == Some{out} : Maybe<&2,Bool>}
  conclude(e,v,False{},Bool.not(s),Z.fits(n,v),out,unsigned(e,s,Z.high(n,v),top))

def largest(+v: Nat, +own: Nat, +hi: Bool) ->
  {form(Nat.is_eq(own,9n),Cmp.is_lt(Z.compare(v,0n)),True{},Cmp.is_ge(Z.compare(v,0n)),hi) ==
    Some{Bool.not(L.negative(v,own))} : Maybe<&2,Bool>}:
  +e = Nat.is_eq(own,9n)
  +s = Z.high(63n,v)
  +out = Bool.not(L.negative(v,own))
  %Equal.sym(Bool,Cmp.is_ge(Z.order(s,False{},v,0n)),Bool.not(s),above(s,v)) :
    {form(e,Cmp.is_lt(Z.compare(v,0n)),True{},_,hi) == Some{out} : Maybe<&2,Bool>}
  conclude(e,v,True{},Bool.not(s),hi,out,word(e,s,hi))

# The two one-byte limits are compared as numbers.
def fits(+v: Nat, +own: Nat, +ty: Nat) -> Fits(v,own,ty):
  match ty:
    case 0n: ranged(63n,v,own,up => up)
    case 1n: ranged(63n,v,own,up => up)
    case 2n:
      %Z.closed_threshold(7n,v) :
        {form(Nat.is_eq(own,9n),Cmp.is_lt(Z.compare(v,0n)),False{},S.lower_bound(7n,v),_) == Some{L.between(7n,L.negative(v,own),v)} : Maybe<&2,Bool>}
      ranged(7n,v,own,up => drop(56n,7n,v,up))
    case 3n: ranged(15n,v,own,up => drop(48n,15n,v,up))
    case 4n: ranged(31n,v,own,up => drop(32n,31n,v,up))
    case 5n: ranged(63n,v,own,up => up)
    case 6n:
      %Z.closed_threshold(8n,v) :
        {form(Nat.is_eq(own,9n),Cmp.is_lt(Z.compare(v,0n)),False{},Cmp.is_ge(Z.compare(v,0n)),_) ==
          Some{Bool.and(Bool.not(L.negative(v,own)),Bool.not(Z.high(8n,v)))} : Maybe<&2,Bool>}
      counted(8n,v,own,up => drop(55n,8n,v,up))
    case 7n: counted(16n,v,own,up => drop(47n,16n,v,up))
    case 8n: counted(32n,v,own,up => drop(31n,32n,v,up))
    case 9n: largest(v,own,Z.fits(63n,v))
    case 10n: ranged(63n,v,own,up => up)
    case 11n: ranged(63n,v,own,up => up)
    case 12n+rest: ranged(63n,v,own,up => up)

def L.fits(v,own,ty):
  fits(v,own,ty)

def Safety.total(v,own,ty):
  (L.holds(T.primitive(ty),L.negative(v,own),v),L.fits(v,own,ty))
