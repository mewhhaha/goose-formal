import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# Adjacent fields in a low-bit-first word. Keep the high zeros explicit.
def cat(lo: List<&2,Bool>, hi: List<&2,Bool>) -> List<&2,Bool>:
  match lo:
    case Nil{}: hi
    case b <> bs: b <> cat(bs,hi)

def pad(lo: List<&2,Bool>, n: Nat) -> List<&2,Bool>:
  cat(lo,B.zeros(n,Nil{}))

def merge_zero(+xs: List<&2,Bool>) ->
  {B.union(B.zeros(B.width(xs),Nil{}),xs) == xs : List<&2,Bool>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %merge_zero(rest) : {x <> B.union(B.zeros(B.width(rest),Nil{}),rest) == x <> _ : List<&2,Bool>}
      {==}

def retain(+x: Bool) -> {Bool.or(x,False{}) == x : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

law adjacent:
  for +lo: List<&2,Bool>
  for +hi: List<&2,Bool>
  {B.union(pad(lo,B.width(hi)),B.zeros(B.width(lo),hi)) == cat(lo,hi) : List<&2,Bool>}

def adjacent(lo,hi):
  match lo:
    case Nil{}: merge_zero(hi)
    case +x <> +xs:
      %retain(x) : {B.union(pad(x <> xs,B.width(hi)),B.zeros(1n+B.width(xs),hi)) == _ <> cat(xs,hi) : List<&2,Bool>}
      %adjacent(xs,hi) :
        {B.union(pad(x <> xs,B.width(hi)),B.zeros(1n+B.width(xs),hi)) == Bool.or(x,False{}) <> _ : List<&2,Bool>}
      {==}

law digits_value:
  for +xs: List<&2,Bool>
  {B.digits(B.width(xs),B.value(xs)) == xs : List<&2,Bool>}

def digits_value(xs):
  match xs:
    case Nil{}: {==}
    case False{} <> +rest:
      +v = B.value(rest)
      %B.even(v) : {B.digits(1n+B.width(rest),Z.twice(v)) == _ <> rest : List<&2,Bool>}
      %digits_value(rest) : {B.digits(1n+B.width(rest),Z.twice(v)) == B.odd(Z.twice(v)) <> _ : List<&2,Bool>}
      %B.halve(v) :
        {B.digits(1n+B.width(rest),Z.twice(v)) == B.odd(Z.twice(v)) <> B.digits(B.width(rest),_) : List<&2,Bool>}
      {==}
    case True{} <> +rest:
      +v = B.value(rest)
      %M.one(v) : {B.digits(1n+B.width(rest),1n+Z.twice(v)) == _ <> rest : List<&2,Bool>}
      %digits_value(rest) : {B.digits(1n+B.width(rest),1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> _ : List<&2,Bool>}
      %M.next(v) :
        {B.digits(1n+B.width(rest),1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> B.digits(B.width(rest),_) : List<&2,Bool>}
      {==}

def trunc(+xs: List<&2,Bool>) -> {B.truncate(B.width(xs),xs) == xs : List<&2,Bool>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %trunc(rest) : {x <> B.truncate(B.width(rest),rest) == x <> _ : List<&2,Bool>}
      {==}

# The compact case is used if a literal requires more than two signed
# LEB groups. Either representation encodes the same mask.
def atom(compact: Bool, bits: List<&2,Bool>) -> S.Atom:
  match compact:
    case True{}: S.Flags{bits}
    case False{}: S.Word{B.value(bits)}

def number(compact: Bool, bits: List<&2,Bool>) -> S.Value:
  S.Good{atom(compact,bits)}

def raw(compact: Bool, bits: List<&2,Bool>) -> List<&2,Bool>:
  match compact:
    case True{}: B.truncate(32n,bits)
    case False{}: B.digits(32n,B.value(bits))

def full(+c: Bool, +xs: List<&2,Bool>, len: {B.width(xs) == 32n : Nat}) ->
  {raw(c,xs) == xs : List<&2,Bool>}:
  match c:
    case True{}:
      %len : {B.truncate(_,xs) == xs : List<&2,Bool>}
      trunc(xs)
    case False{}:
      %len : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
      digits_value(xs)

def combine(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.BitOr{32n},S.Exact{},x,y)

def raw_or(+a: Bool, +b: Bool, +x: List<&2,Bool>, +y: List<&2,Bool>) ->
  {combine(number(a,x),number(b,y)) == number(Bool.or(a,b),B.union(raw(a,x),raw(b,y))) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def pack(+a: Bool, +b: Bool, +lo: List<&2,Bool>, +hi: List<&2,Bool>,
         size_x: {B.width(pad(lo,B.width(hi))) == 32n : Nat},
         size_y: {B.width(B.zeros(B.width(lo),hi)) == 32n : Nat}) ->
  {combine(number(a,pad(lo,B.width(hi))),number(b,B.zeros(B.width(lo),hi))) ==
   number(Bool.or(a,b),cat(lo,hi)) : S.Value}:
  +x = pad(lo,B.width(hi))
  +y = B.zeros(B.width(lo),hi)
  +op = combine(number(a,x),number(b,y))
  %adjacent(lo,hi) : {op == number(Bool.or(a,b),_) : S.Value}
  %full(a,x,size_x) : {op == number(Bool.or(a,b),B.union(_,y)) : S.Value}
  %full(b,y,size_y) : {op == number(Bool.or(a,b),B.union(raw(a,x),_)) : S.Value}
  raw_or(a,b,x,y)

# Left-shifting a field to its destination preserves every source bit
# precisely when the explicit padding fills the rest of the 32-bit word.
def pad_value(+xs: List<&2,Bool>, +k: Nat) -> {B.value(xs) == B.value(pad(xs,k)) : Nat}:
  match xs:
    case Nil{}: B.padded(k)
    case True{} <> +rest:
      %pad_value(rest,k) : {1n+Z.twice(B.value(rest)) == 1n+Z.twice(_) : Nat}
      {==}
    case False{} <> +rest:
      %pad_value(rest,k) : {Z.twice(B.value(rest)) == Z.twice(_) : Nat}
      {==}

def keep(+xs: List<&2,Bool>, fits: {B.width(xs) == 32n : Nat}) ->
  {B.low(32n,B.value(xs)) == B.value(xs) : Nat}:
  %full(False{},xs,fits) : {B.low(32n,B.value(xs)) == B.value(_) : Nat}
  {==}

def shift(x: S.Value, n: Nat) -> S.Value:
  S.binary(S.ShiftLeft{32n},S.Exact{},x,S.word(n))

def shifted(+xs: List<&2,Bool>, +n: Nat, +k: Nat,
            size: {B.width(B.zeros(n,pad(xs,k))) == 32n : Nat}) ->
  {shift(number(False{},xs),n) == number(False{},B.zeros(n,pad(xs,k))) : S.Value}:
  +ys = B.zeros(n,pad(xs,k))
  %Equal.sym(Nat,B.value(xs),B.value(pad(xs,k)),pad_value(xs,k)) : {S.word(B.low(32n,B.shift(n,_))) == number(False{},ys) : S.Value}
  %B.shifted(n,pad(xs,k)) : {S.word(B.low(32n,_)) == number(False{},ys) : S.Value}
  %keep(ys,size) : {S.word(B.low(32n,B.value(ys))) == S.word(_) : S.Value}
  {==}

def mark(+x: S.Value, b: Bool, mask: S.Value) -> S.Value:
  S.choose(S.bit(b),combine(x,mask),x)

def tag(current: Bool, next: Bool, on: Bool) -> Bool:
  Bool.or(current,Bool.and(next,on))

def unchanged(+a: Bool, +b: Bool) -> {a == tag(a,b,False{}) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def changed(+a: Bool, +b: Bool) -> {Bool.or(a,b) == tag(a,b,True{}) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def room(+k: Nat) -> {B.width(B.zeros(k,Nil{})) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+n:
      %room(n) : {1n+B.width(B.zeros(n,Nil{})) == 1n+_ : Nat}
      {==}

def put(+a: Bool, +b: Bool, +on: Bool, +lo: List<&2,Bool>, +k: Nat,
        size_x: {B.width(pad(lo,1n+k)) == 32n : Nat},
        size_y: {B.width(B.zeros(B.width(lo),True{} <> B.zeros(k,Nil{}))) == 32n : Nat}) ->
  {mark(number(a,pad(lo,1n+k)),on,number(b,B.zeros(B.width(lo),True{} <> B.zeros(k,Nil{})))) ==
   number(tag(a,b,on),cat(lo,on <> B.zeros(k,Nil{}))) : S.Value}:
  match on:
    case False{}:
      %unchanged(a,b) : {number(a,pad(lo,1n+k)) == number(_,pad(lo,1n+k)) : S.Value}
      {==}
    case True{}:
      +hi : List<&2,Bool> = True{} <> B.zeros(k,Nil{})
      %changed(a,b) :
        {combine(number(a,pad(lo,1n+k)),number(b,B.zeros(B.width(lo),hi))) ==
         number(_,cat(lo,hi)) : S.Value}
      %room(k) :
        {combine(number(a,pad(lo,1n+_)),number(b,B.zeros(B.width(lo),hi))) ==
         number(Bool.or(a,b),cat(lo,hi)) : S.Value}
      pack(a,b,lo,hi,
        %Equal.sym(Nat,B.width(B.zeros(k,Nil{})),k,room(k)) : {B.width(pad(lo,1n+_)) == 32n : Nat}
        size_x,size_y)

# Prove a let-bound expression once. The rest is checked with its
# canonical result even when the expression had symbolic branches.
def step(+value: S.Value, +out: S.Atom, +target: S.Value, -f: @+v:S.Value -> S.Value,
         ok: {value == S.Good{out} : S.Value}, next: {f(S.Good{out}) == target : S.Value}) ->
  {S.bind(value,f) == target : S.Value}:
  %Equal.sym(S.Value,value,S.Good{out},ok) : {S.bind(_,f) == target : S.Value}
  next

def mask(+i: Nat, k: Nat) -> S.Value:
  number(Nat.is_ge(i,13n),B.zeros(i,True{} <> B.zeros(k,Nil{})))

# i is the next free bit, space the number of unassigned bits including i.
def flags(space: Nat, +i: Nat, +v: S.Value, bits: List<&2,Bool>, end: @+v:S.Value -> S.Value) -> S.Value:
  match space bits:
    case _ Nil{}: end(v)
    case 0n b <> bs: S.Fault{}
    case 1n++k b <> bs:
      S.bind(mark(v,b,mask(i,k)),+x => flags(k,1n+i,x,bs,end))

def more(+a: Bool, +lo: List<&2,Bool>, +k: Nat, +on: Bool, +bits: List<&2,Bool>, +target: S.Value,
         -end: @+v:S.Value -> S.Value,
         size_x: {B.width(pad(lo,1n+k)) == 32n : Nat},
         size_y: {B.width(B.zeros(B.width(lo),True{} <> B.zeros(k,Nil{}))) == 32n : Nat},
         +i: Nat, +after: S.Atom,
         width: {B.width(lo) == i : Nat},
         value: {atom(tag(a,Nat.is_ge(B.width(lo),13n),on),cat(lo,on <> B.zeros(k,Nil{}))) == after : S.Atom},
         next: {flags(k,1n+i,S.Good{after},bits,end) == target : S.Value}) ->
  {flags(1n+k,i,number(a,pad(lo,1n+k)),on <> bits,end) == target : S.Value}:
  +old = number(a,pad(lo,1n+k))
  step(mark(old,on,mask(i,k)),after,target,+v => flags(k,1n+i,v,bits,end),
    %width : {mark(old,on,mask(_,k)) == S.Good{after} : S.Value}
    %value : {mark(old,on,mask(B.width(lo),k)) == S.Good{_} : S.Value}
    put(a,Nat.is_ge(B.width(lo),13n),on,lo,k,size_x,size_y),next)

def fields(+lo: List<&2,Bool>, +hi: List<&2,Bool>, +x: S.Value, +y: S.Value,
           size_x: {B.width(pad(lo,B.width(hi))) == 32n : Nat},
           size_y: {B.width(B.zeros(B.width(lo),hi)) == 32n : Nat},
           left: {x == number(False{},pad(lo,B.width(hi))) : S.Value},
           right: {y == number(False{},B.zeros(B.width(lo),hi)) : S.Value}) ->
  {combine(x,y) == number(False{},cat(lo,hi)) : S.Value}:
  +front = number(False{},pad(lo,B.width(hi)))
  +back = number(False{},B.zeros(B.width(lo),hi))
  +out = number(False{},cat(lo,hi))
  %Equal.sym(S.Value,x,front,left) : {combine(_,y) == out : S.Value}
  %Equal.sym(S.Value,y,back,right) : {combine(front,_) == out : S.Value}
  pack(False{},False{},lo,hi,size_x,size_y)
