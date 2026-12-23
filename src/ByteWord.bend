import Base
import ./Bits.bend as L
import ./ByteCursor.bend as B
import ./Complement.bend as C
import ./Positive.bend as P
import ./Refine.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# The source of cache_get_u32 on a cursor v, with every position sum
# named. A caller can inline this body and still use its result.
def out(x: Nat, +ok: Bool, at: Nat) -> S.Value:
  S.Good{S.Pair{S.Pair{S.Word{x},S.Bit{ok}},S.Word{at}}}

def move(+p: S.Policy, at: S.Value, k: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},p,at,S.word(k))

def at(+v: Nat, k: Nat) -> S.Value:
  move(S.Exact{},S.word(v),k)

def read(+xs: List<&2, Nat>, i: S.Value) -> S.Value:
  S.widen_unsigned(S.apply(~S.index,S.view(xs),i))

def finish(out: S.Value, +ok: Bool, at: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,out,S.bit(ok)),at)

def body(+p: S.Policy, +xs: List<&2, Nat>, +zero: S.Value, +one: S.Value, +two: S.Value, +three: S.Value,
         +four: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},p,four,S.length(S.view(xs))),finish(S.word(0n),False{},zero),
    S.bind(B.merged(p,read(xs,zero),read(xs,one),read(xs,two),read(xs,three)),+x =>
      S.bind(four,+next => finish(x,True{},next))))

# The callee on any position, including one returned by an earlier call.
def call(+p: S.Policy, +xs: List<&2, Nat>, +pos: S.Value) -> S.Value:
  S.seq(pos,body(p,xs,pos,move(p,pos,1n),move(p,pos,2n),move(p,pos,3n),move(p,pos,4n)))

def source(+xs: List<&2, Nat>, +v: Nat) -> S.Value:
  call(S.Exact{},xs,S.word(v))

def answer(+xs: List<&2, Nat>, +v: Nat, +ok: Bool) -> S.Value:
  out(Bool.pick(Nat,ok,B.word(xs,v),0n),ok,Bool.pick(Nat,ok,Nat.add(v,4n),v))

def fits(+xs: List<&2, Nat>, +v: Nat) -> Bool:
  Cmp.is_le(Z.compare(Nat.add(v,4n),S.count(xs)))

# Any smaller offset fits when four bytes fit in a signed word.
def sum(+k: Nat, +v: Nat, +j: Nat, small: Z.Below(j,5n), fit: Z.Below(Nat.add(v,4n),Z.weight(k))) ->
  {S.checked(S.safe(S.Plus{},k,v,j),S.sum(1n+k,v,j)) == S.word(Nat.add(v,j)) : S.Value}:
  P.exact(k,v,j,C.twice(Nat.add(v,j),Z.weight(k),P.factor(v,j,4n,Z.weight(k),small,fit)))

def closed(+xs: List<&2, Nat>, +v: Nat, +order: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(order)),out(0n,False{},v),
    S.bind(B.merged(S.Exact{},B.loaded(xs,v),B.loaded(xs,Nat.add(v,1n)),B.loaded(xs,Nat.add(v,2n)),B.loaded(xs,Nat.add(v,3n))),+x =>
      S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),S.word(Nat.add(v,4n)))))

def Answered(+xs: List<&2, Nat>, +v: Nat, +order: Cmp) -> Type:
  {closed(xs,v,order) == answer(xs,v,Cmp.is_le(order)) : S.Value}

def loads(+xs: List<&2, Nat>, +v: Nat, +order: Cmp, low: {Cmp.is_gt(order) == False{} : Bool},
          high: {Cmp.is_le(order) == True{} : Bool},
          value: {B.merged(S.Exact{},B.loaded(xs,v),B.loaded(xs,Nat.add(v,1n)),B.loaded(xs,Nat.add(v,2n)),B.loaded(xs,Nat.add(v,3n))) ==
            S.word(B.word(xs,v)) : S.Value}) -> Answered(xs,v,order):
  +y = B.merged(S.Exact{},B.loaded(xs,v),B.loaded(xs,Nat.add(v,1n)),B.loaded(xs,Nat.add(v,2n)),B.loaded(xs,Nat.add(v,3n)))
  +next = S.word(Nat.add(v,4n))
  %Equal.sym(Bool,Cmp.is_gt(order),False{},low) :
    {S.choose(S.bit(_),out(0n,False{},v),S.bind(y,+x => S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),next))) ==
      answer(xs,v,Cmp.is_le(order)) : S.Value}
  %Equal.sym(Bool,Cmp.is_le(order),True{},high) :
    {S.bind(y,+x => S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),next)) == answer(xs,v,_) : S.Value}
  %Equal.sym(S.Value,y,S.word(B.word(xs,v)),value) :
    {S.bind(_,+x => S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),next)) == answer(xs,v,True{}) : S.Value}
  {==}

def decide(+xs: List<&2, Nat>, +v: Nat, +order: Cmp,
           link: {Cmp.is_le(Nat.cmp(Nat.add(v,4n),S.count(xs))) == Cmp.is_le(order) : Bool}) -> Answered(xs,v,order):
  match order:
    case GT{}:
      {==}
    case LT{}:
      loads(xs,v,LT{},{==},{==},B.joined(xs,v,B.reach(v,S.count(xs),link)))
    case EQ{}:
      loads(xs,v,EQ{},{==},{==},B.joined(xs,v,B.reach(v,S.count(xs),link)))

# Rewrite the four sums, then the sign of the end position, and let the
# length decide between an unsigned comparison and an early return.
def compared(+xs: List<&2, Nat>, +v: Nat, high: {Z.high(63n,Nat.add(v,4n)) == False{} : Bool}) ->
  Answered(xs,v,Z.compare(Nat.add(v,4n),S.count(xs))):
  +e = Nat.add(v,4n)
  +n = S.count(xs)
  %Equal.sym(Bool,Z.high(63n,e),False{},high) : Answered(xs,v,Z.order(_,Z.high(63n,n),e,n))
  B.length(order => Answered(xs,v,order),63n,e,n,{==},fit => decide(xs,v,Nat.cmp(e,n),{==}))

def sums(+xs: List<&2, Nat>, +v: Nat, +out: S.Value,
         one: {at(v,1n) == S.word(Nat.add(v,1n)) : S.Value},
         two: {at(v,2n) == S.word(Nat.add(v,2n)) : S.Value},
         three: {at(v,3n) == S.word(Nat.add(v,3n)) : S.Value},
         four: {at(v,4n) == S.word(Nat.add(v,4n)) : S.Value},
         done: {closed(xs,v,Z.compare(Nat.add(v,4n),S.count(xs))) == out : S.Value}) ->
  {source(xs,v) == out : S.Value}:
  %Equal.sym(S.Value,at(v,1n),S.word(Nat.add(v,1n)),one) : {body(S.Exact{},xs,S.word(v),_,at(v,2n),at(v,3n),at(v,4n)) == out : S.Value}
  %Equal.sym(S.Value,at(v,2n),S.word(Nat.add(v,2n)),two) : {body(S.Exact{},xs,S.word(v),S.word(Nat.add(v,1n)),_,at(v,3n),at(v,4n)) == out : S.Value}
  %Equal.sym(S.Value,at(v,3n),S.word(Nat.add(v,3n)),three) :
    {body(S.Exact{},xs,S.word(v),S.word(Nat.add(v,1n)),S.word(Nat.add(v,2n)),_,at(v,4n)) == out : S.Value}
  %Equal.sym(S.Value,at(v,4n),S.word(Nat.add(v,4n)),four) :
    {body(S.Exact{},xs,S.word(v),S.word(Nat.add(v,1n)),S.word(Nat.add(v,2n)),S.word(Nat.add(v,3n)),_) == out : S.Value}
  done

def Clear(+v: Nat) -> Type:
  {Z.high(63n,Nat.add(v,4n)) == False{} : Bool}

def copy(+v: Nat, ok: Clear(v)) -> Clear(v) & Clear(v):
  R.duplicate(Bool,Z.high(63n,Nat.add(v,4n)),False{},ok)

def reached(+v: Nat, +j: Nat, small: Z.Below(j,5n), ok: Clear(v)) ->
  {at(v,j) == S.word(Nat.add(v,j)) : S.Value}:
  sum(63n,v,j,small,P.below(63n,Nat.add(v,4n),
    %Equal.sym(Bool,Z.high(63n,Nat.add(v,4n)),False{},ok) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==}))

def spread(+xs: List<&2, Nat>, +v: Nat, last: Clear(v), first: Clear(v) & Clear(v), second: Clear(v) & Clear(v)) ->
  {source(xs,v) == answer(xs,v,fits(xs,v)) : S.Value}:
  (a,b) = first
  (c,d) = second
  sums(xs,v,answer(xs,v,fits(xs,v)),reached(v,1n,Unit{},a),reached(v,2n,Unit{},b),
    reached(v,3n,Unit{},c),reached(v,4n,Unit{},d),compared(xs,v,last))

def split(+xs: List<&2, Nat>, +v: Nat, last: Clear(v), rest: Clear(v) & Clear(v)) ->
  {source(xs,v) == answer(xs,v,fits(xs,v)) : S.Value}:
  (a,b) = rest
  spread(xs,v,last,copy(v,a),copy(v,b))

def start(+xs: List<&2, Nat>, +v: Nat, ok: Clear(v) & Clear(v)) ->
  {source(xs,v) == answer(xs,v,fits(xs,v)) : S.Value}:
  (a,b) = ok
  split(xs,v,a,copy(v,b))

def correct(+xs: List<&2, Nat>, +v: Nat, ok: Clear(v)) ->
  {source(xs,v) == answer(xs,v,fits(xs,v)) : S.Value}:
  start(xs,v,copy(v,ok))

def positive(+v: Nat, ok: {Cmp.is_ge(Z.compare(v,0n)) == True{} : Bool}) -> {Z.high(63n,v) == False{} : Bool}:
  B.sign(Z.high(63n,v),v,
    %Equal.sym(Bool,Cmp.is_ge(Z.compare(v,0n)),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value}
    {==})

def clear(+v: Nat, +j: Nat, small: {Z.high(63n,1n+j) == False{} : Bool},
          ok: {Cmp.is_ge(Z.compare(v,0n)) == True{} : Bool} & {S.safe(S.Plus{},63n,v,1n+j) == True{} : Bool}) ->
  {Z.high(63n,Nat.add(v,1n+j)) == False{} : Bool}:
  (sign,safe) = ok
  B.low(Z.high(63n,Nat.add(v,1n+j)),
    %B.room(63n,v,j,positive(v,sign),small) : {_ == True{} : Bool}
    safe)

# The entry condition keeps the end position a nonnegative word.
def Admitted(+v: Nat, +size: Nat) -> Type:
  {S.choose(S.bit(Cmp.is_ge(Z.compare(v,0n))),S.bit(S.safe(S.Plus{},63n,v,size)),S.bit(False{})) ==
    S.bit(True{}) : S.Value}

def entry(+v: Nat, ok: Admitted(v,4n)) -> Clear(v):
  clear(v,3n,{==},B.both(Cmp.is_ge(Z.compare(v,0n)),S.safe(S.Plus{},63n,v,4n),ok))

def shorter(+k: Nat, +v: Nat, +j: Nat, +size: Nat, small: Z.Below(j,1n+size),
            ok: {Z.high(k,Nat.add(v,size)) == False{} : Bool}) -> {Z.high(k,Nat.add(v,j)) == False{} : Bool}:
  +w = Z.weight(k)
  B.low(Z.high(k,Nat.add(v,j)),
    %Equal.sym(Bool,Bool.not(Z.high(k,Nat.add(v,j))),Nat.is_lt(Nat.add(v,j),w),Z.within(k,Nat.add(v,j))) :
      {_ == True{} : Bool}
    N.smaller(Nat.add(v,j),w,P.factor(v,j,size,w,small,P.below(k,Nat.add(v,size),
      %Equal.sym(Bool,Z.high(k,Nat.add(v,size)),False{},ok) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
      {==}))))

def halves(+v: Nat, ok: {Z.high(63n,Nat.add(v,8n)) == False{} : Bool} & {Z.high(63n,Nat.add(v,8n)) == False{} : Bool}) ->
  Clear(v) & Clear(Nat.add(v,4n)):
  (a,b) = ok
  (shorter(63n,v,4n,8n,Unit{},a),
    %Equal.sym(Nat,Nat.add(Nat.add(v,4n),4n),Nat.add(v,8n),L.associate(v,4n,4n)) : {Z.high(63n,_) == False{} : Bool}
    b)

# Eight more bytes leave room for two reads in a row.
def wide(+v: Nat, ok: Admitted(v,8n)) -> Clear(v) & Clear(Nat.add(v,4n)):
  halves(v,R.duplicate(Bool,Z.high(63n,Nat.add(v,8n)),False{},
    clear(v,7n,{==},B.both(Cmp.is_ge(Z.compare(v,0n)),S.safe(S.Plus{},63n,v,8n),ok))))

# The entry condition of the four-byte read, as each caller checks it.
def ready(+v: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(v,0n))),S.bit(S.safe(S.Plus{},63n,v,4n)),S.bit(False{}))

def least(v: Nat) -> {Cmp.is_ge(Nat.cmp(v,0n)) == True{} : Bool}:
  match v:
    case 0n: {==}
    case 1n+n: {==}

def unsigned(+v: Nat, +high: Bool, ok: {high == False{} : Bool}) -> {Cmp.is_ge(Z.order(high,False{},v,0n)) == True{} : Bool}:
  %Equal.sym(Bool,high,False{},ok) : {Cmp.is_ge(Z.order(_,False{},v,0n)) == True{} : Bool}
  least(v)

def unmoved(v: Nat) -> {Nat.add(v,0n) == v : Nat}:
  match v:
    case 0n: {==}
    case 1n+n:
      %unmoved(n) : {1n+Nat.add(n,0n) == 1n+_ : Nat}
      {==}

def nonnegative(+v: Nat, ok: Clear(v)) -> {Z.high(63n,v) == False{} : Bool}:
  %unmoved(v) : {Z.high(63n,_) == False{} : Bool}
  shorter(63n,v,0n,4n,Unit{},ok)

def admitted(+v: Nat, first: Clear(v), second: Clear(v)) -> {ready(v) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(v,0n)),True{},unsigned(v,Z.high(63n,v),nonnegative(v,first))) :
    {S.choose(S.bit(_),S.bit(S.safe(S.Plus{},63n,v,4n)),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,v,4n),True{},P.safe(63n,v,4n,P.below(63n,Nat.add(v,4n),
      %Equal.sym(Bool,Z.high(63n,Nat.add(v,4n)),False{},second) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
      {==}))) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}
