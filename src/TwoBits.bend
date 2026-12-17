import Base
import ./Bits.bend as B
import ./MaskPacking.bend as P
import ./Signed.bend as Z

# Low bits come first. The last slot can be cut off by the word
# boundary. An unrestricted value can also set higher bits.
def second(n: Nat, +old: Nat, +v: Nat) -> List<&2,Bool>:
  match n:
    case 0n: Nil{}
    case 1n++m:
      B.odd(v) <> B.union(B.digits(m,B.half(old)),B.digits(m,B.half(v)))

def patch(n: Nat, k: Nat, +old: Nat, +v: Nat) -> List<&2,Bool>:
  match n k:
    case 0n _: Nil{}
    case 1n+m 0n: B.odd(v) <> second(m,B.half(old),B.half(v))
    case 1n+m 1n+t: B.odd(old) <> patch(m,t,B.half(old),v)

def ones(n: Nat) -> List<&2,Bool>:
  match n:
    case 0n: Nil{}
    case 1n+m: True{} <> ones(m)

def mix(+n: Nat, old: Nat, mask: List<&2,Bool>, bits: List<&2,Bool>) -> List<&2,Bool>:
  keep = B.truncate(n,B.xor(mask,ones(n)))
  B.union(B.truncate(n,B.intersect(B.digits(n,old),keep)),bits)

def shifted(+n: Nat, k: Nat, v: Nat) -> List<&2,Bool>:
  B.digits(n,B.low(n,B.shift(k,v)))

def raw(+n: Nat, +k: Nat, old: Nat, v: Nat) -> List<&2,Bool>:
  mix(n,old,shifted(n,k,3n),shifted(n,k,v))

def place(n: Nat, k: Nat, v: Nat) -> List<&2,Bool>:
  match n k:
    case 0n _: Nil{}
    case 1n+m 0n: B.digits(1n+m,v)
    case 1n+m 1n+t: False{} <> place(m,t,v)

def zero_extend(+n: Nat, +k: Nat, +x: Nat) ->
  {B.digits(n,B.shift(k,x)) == place(n,k,x) : List<&2,Bool>}:
  match n k:
    case 0n _: {==}
    case 1n+m 0n: {==}
    case 1n++m 1n++t:
      +v = B.shift(t,x)
      %B.even(v) : {B.digits(1n+m,Z.twice(v)) == _ <> place(m,t,x) : List<&2,Bool>}
      %zero_extend(m,t,x) : {B.digits(1n+m,Z.twice(v)) == B.odd(Z.twice(v)) <> _ : List<&2,Bool>}
      %B.halve(v) :
        {B.digits(1n+m,Z.twice(v)) == B.odd(Z.twice(v)) <> B.digits(m,_) : List<&2,Bool>}
      {==}

def align(+n: Nat, +k: Nat, +x: Nat) ->
  {shifted(n,k,x) == place(n,k,x) : List<&2,Bool>}:
  +v = B.shift(k,x)
  %zero_extend(n,k,x) : {shifted(n,k,x) == _ : List<&2,Bool>}
  %B.size(n,v) : {B.digits(_,B.low(n,v)) == B.digits(n,v) : List<&2,Bool>}
  P.digits_value(B.digits(n,v))

def beyond(+n: Nat, +old: Nat, +v: Nat) ->
  {mix(n,old,B.digits(n,0n),B.digits(n,v)) == B.union(B.digits(n,old),B.digits(n,v)) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      %beyond(m,B.half(old),B.half(v)) :
        {mix(1n+m,old,B.digits(1n+m,0n),B.digits(1n+m,v)) == Bool.or(B.odd(old),B.odd(v)) <> _ : List<&2,Bool>}
      {==}

def last(+n: Nat, +old: Nat, +v: Nat) ->
  {mix(n,old,B.digits(n,1n),B.digits(n,v)) == second(n,old,v) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      %beyond(m,B.half(old),B.half(v)) :
        {mix(1n+m,old,B.digits(1n+m,1n),B.digits(1n+m,v)) == B.odd(v) <> _ : List<&2,Bool>}
      {==}

def insert(+n: Nat, +k: Nat, +old: Nat, +v: Nat) ->
  {mix(n,old,place(n,k,3n),place(n,k,v)) == patch(n,k,old,v) : List<&2,Bool>}:
  match n k:
    case 0n _: {==}
    case 1n++m 0n:
      %last(m,B.half(old),B.half(v)) :
        {mix(1n+m,old,place(1n+m,0n,3n),place(1n+m,0n,v)) == B.odd(v) <> _ : List<&2,Bool>}
      {==}
    case 1n++m 1n++t:
      +a : List<&2,Bool> = False{} <> place(m,t,3n)
      +b : List<&2,Bool> = False{} <> place(m,t,v)
      %P.retain(B.odd(old)) : {mix(1n+m,old,a,b) == _ <> patch(m,t,B.half(old),v) : List<&2,Bool>}
      %insert(m,t,B.half(old),v) : {mix(1n+m,old,a,b) == Bool.or(B.odd(old),False{}) <> _ : List<&2,Bool>}
      {==}

law faithful:
  for +n: Nat
  for +k: Nat
  for +old: Nat
  for +v: Nat
  {raw(n,k,old,v) == patch(n,k,old,v) : List<&2,Bool>}

def faithful(n,k,old,v):
  +n = n
  +k = k
  +old = old
  +v = v
  %Equal.sym(List<&2,Bool>,shifted(n,k,3n),place(n,k,3n),align(n,k,3n)) :
    {mix(n,old,_,shifted(n,k,v)) == patch(n,k,old,v) : List<&2,Bool>}
  %Equal.sym(List<&2,Bool>,shifted(n,k,v),place(n,k,v),align(n,k,v)) :
    {mix(n,old,place(n,k,3n),_) == patch(n,k,old,v) : List<&2,Bool>}
  insert(n,k,old,v)

def small(+v: Nat, fits: Z.Below(v,4n)) -> {B.high(2n,v) == 0n : Nat}:
  match v:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n++t: Empty.absurd({B.high(2n,4n+t) == 0n : Nat},B.impossible(t,fits))

def preserve(+n: Nat, +x: Nat) ->
  {B.union(B.digits(n,x),B.digits(n,0n)) == B.digits(n,x) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      %P.retain(B.odd(x)) : {B.union(B.digits(1n+m,x),B.digits(1n+m,0n)) == _ <> B.digits(m,B.half(x)) : List<&2,Bool>}
      %preserve(m,B.half(x)) :
        {B.union(B.digits(1n+m,x),B.digits(1n+m,0n)) == Bool.or(B.odd(x),False{}) <> _ : List<&2,Bool>}
      {==}

# The unaffected bits are slices of the original word on both sides.
def slot(+k: Nat, extra: Nat, +old: Nat, +v: Nat) -> List<&2,Bool>:
  B.prefix_bits(k,old,B.odd(v) <> B.odd(B.half(v)) <> B.digits(extra,B.high(2n+k,old)))

law frame:
  for +k: Nat
  for +extra: Nat
  for +old: Nat
  for +v: Nat
  for fits: Z.Below(v,4n)
  {patch(Nat.add(k,2n+extra),k,old,v) == slot(k,extra,old,v) : List<&2,Bool>}

def frame(k,extra,old,v,fits):
  match k:
    case 0n:
      +high = B.high(2n,old)
      %preserve(extra,high) :
        {patch(2n+extra,0n,old,v) == B.odd(v) <> B.odd(B.half(v)) <> _ : List<&2,Bool>}
      %small(v,fits) :
        {patch(2n+extra,0n,old,v) == B.odd(v) <> B.odd(B.half(v)) <> B.union(B.digits(extra,high),B.digits(extra,_)) : List<&2,Bool>}
      {==}
    case 1n++t:
      %frame(t,extra,B.half(old),v,fits) :
        {patch(Nat.add(1n+t,2n+extra),1n+t,old,v) == B.odd(old) <> _ : List<&2,Bool>}
      {==}
