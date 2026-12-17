import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./MaskPacking.bend as P
import ./Positive.bend as Positive
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TwoBits.bend as D

# A single set bit with k low bits and extra higher bits.
def mask(k: Nat, extra: Nat) -> List<&2,Bool>:
  B.zeros(k,True{} <> B.digits(extra,0n))

def hit(+k: Nat, +extra: Nat, x: Nat) -> Bool:
  selected = B.intersect(B.digits(Nat.add(k,1n+extra),x),mask(k,extra))
  Bool.not(B.matches(selected,0n))

def empty(+n: Nat, +x: Nat) ->
  {B.matches(B.intersect(B.digits(n,x),B.digits(n,0n)),0n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+m: empty(m,B.half(x))

def head(+b: Bool, +tail: List<&2,Bool>, zero: {B.matches(tail,0n) == True{} : Bool}) ->
  {Bool.not(B.matches(b <> tail,0n)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool,B.matches(tail,0n),True{},zero) :
        {Bool.not(_) == False{} : Bool}
      {==}

law observe:
  for +k: Nat
  for +extra: Nat
  for +x: Nat
  {hit(k,extra,x) == B.test(k,x) : Bool}

def observe(k,extra,x):
  match k:
    case 0n:
      +extra = extra
      +x = x
      head(B.odd(x),B.intersect(B.digits(extra,B.half(x)),B.digits(extra,0n)),empty(extra,B.half(x)))
    case 1n+t: observe(t,extra,B.half(x))

def raise_bit(+k: Nat, +extra: Nat, +x: Nat) -> List<&2,Bool>:
  B.union(B.digits(Nat.add(k,1n+extra),x),mask(k,extra))

def marked(+k: Nat, extra: Nat, +x: Nat) -> List<&2,Bool>:
  B.prefix_bits(k,x,True{} <> B.digits(extra,B.high(1n+k,x)))

def raised(+x: Bool) -> {Bool.or(x,True{}) == True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

# The selected bit becomes one. Both remaining slices come from x.
law frame:
  for +k: Nat
  for +extra: Nat
  for +x: Nat
  {raise_bit(k,extra,x) == marked(k,extra,x) : List<&2,Bool>}

def frame(k,extra,x):
  match k:
    case 0n:
      +extra = extra
      +x = x
      %raised(B.odd(x)) : {raise_bit(0n,extra,x) == _ <> B.digits(extra,B.half(x)) : List<&2,Bool>}
      %D.preserve(extra,B.half(x)) :
        {raise_bit(0n,extra,x) == Bool.or(B.odd(x),True{}) <> _ : List<&2,Bool>}
      {==}
    case 1n++t:
      +extra = extra
      +x = x
      %P.retain(B.odd(x)) : {raise_bit(1n+t,extra,x) == _ <> marked(t,extra,B.half(x)) : List<&2,Bool>}
      %frame(t,extra,B.half(x)) :
        {raise_bit(1n+t,extra,x) == Bool.or(B.odd(x),False{}) <> _ : List<&2,Bool>}
      {==}

def tag(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def flags(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

def valid(+xs: List<&2,List<&2,Nat>>, +id: Nat, k: Nat) -> Bool:
  Bool.and(Nat.is_eq(tag(xs,id),id),B.test(k,flags(xs,id)))

def test(k: Nat, x: Nat) -> Bool:
  Bool.not(B.matches(B.intersect(B.digits(32n,x),B.truncate(32n,B.unit64(k))),0n))

def check(k: Nat, +inside: Bool, tag: Nat, x: Nat, id: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(tag)),id),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},S.within(inside,S.word(x)),S.power(k)),
      S.word(0n)))

def present(+same: Bool, +bit: Bool) ->
  {S.predicate(S.choose(S.bit(same),S.bit(bit),S.bit(False{}))) == Some{Bool.and(same,bit)} : Maybe<&2,Bool>}:
  match same:
    case True{}: {==}
    case False{}: {==}

def exact(+k: Nat, +inside: Bool, +fits: Bool, negative: Bool, +tag: Nat, +x: Nat, +i: Nat,
    same: {test(k,x) == B.test(k,x) : Bool},
    sign: {S.bit(Bool.not(Z.high(31n,i))) == S.bit(fits) : S.Value},
    ok: T.Active(S.choose(S.bit(inside),S.bit(fits),S.bit(False{})))) ->
  {S.predicate(check(k,inside,tag,x,S.within(Bool.or(fits,negative),S.word(B.low(32n,i))))) ==
   Some{Bool.and(Nat.is_eq(tag,i),B.test(k,x))} : Maybe<&2,Bool>}:
  match inside fits:
    case True{} True{}:
      %Equal.sym(Nat,B.low(32n,i),i,B.recover(32n,i,Positive.extend(31n,i,Positive.below(31n,i,sign)))) :
        {S.predicate(check(k,True{},tag,x,S.word(_))) == Some{Bool.and(Nat.is_eq(tag,i),B.test(k,x))} : Maybe<&2,Bool>}
      %same : {S.predicate(check(k,True{},tag,x,S.word(i))) == Some{Bool.and(Nat.is_eq(tag,i),_)} : Maybe<&2,Bool>}
      present(Nat.is_eq(tag,i),test(k,x))
    case False{} _: match ok:
    case True{} False{}: match ok:

def reads(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat,
    same: {test(k,flags(xs,i)) == B.test(k,flags(xs,i)) : Bool},
    ok: {S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),S.bit(Bool.not(Z.high(31n,i))),S.bit(False{})) ==
         S.bit(True{}) : S.Value}) ->
  {S.predicate(check(k,Nat.is_lt(i,S.rows(xs)),tag(xs,i),flags(xs,i),S.cast32(S.Exact{},S.word(i)))) ==
   Some{valid(xs,i,k)} : Maybe<&2,Bool>}:
  +fits = Bool.not(Z.high(31n,i))
  exact(k,Nat.is_lt(i,S.rows(xs)),fits,Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i),
    tag(xs,i),flags(xs,i),i,same,{==},
    T.yes(S.choose(S.bit(Nat.is_lt(i,S.rows(xs))),S.bit(fits),S.bit(False{})),ok))

def read_machine(+order: Cmp, id: Nat, tag: Nat, x: Nat, k: Nat) -> S.Value:
  L.guarded(order,S.choose(S.bit(Nat.is_eq(tag,id)),
    S.choose(S.bit(Cmp.is_lt(order)),S.bit(test(k,x)),S.Fault{}),S.bit(False{})))

def read_execution(+order: Cmp, +id: Nat, +tag: Nat, +x: Nat, +k: Nat) ->
  {read_machine(order,id,tag,x,k) == check(k,Cmp.is_lt(order),tag,x,S.word(id)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def owner(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Table{xs},S.EmptyRecord{}}

def marked_word(k: Nat, x: Nat) -> Nat:
  B.value(B.union(B.digits(32n,x),B.truncate(32n,B.unit64(k))))

def after(+xs: List<&2,List<&2,Nat>>, +id: Nat, k: Nat, extra: Nat) -> S.Atom:
  owner(S.replaced(xs,id,1n,B.value(marked(k,extra,flags(xs,id)))))

def write(+xs: List<&2,List<&2,Nat>>, +id: Nat, k: Nat, inside: Bool) -> S.Value:
  v = S.binary(S.BitOr{32n},S.Exact{},S.within(inside,S.word(flags(xs,id))),S.power(k))
  change = S.apply(~S.pair,S.word(id),S.apply(~S.pair,S.word(1n),v))
  S.update(S.apply(~S.revise,S.table(xs),change),S.Good{owner(xs)},0n)

def updated(+xs: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat,
    ok: {Nat.is_lt(id,S.rows(xs)) == True{} : Bool}) ->
  {write(xs,id,k,True{}) == S.Good{owner(S.replaced(xs,id,1n,marked_word(k,flags(xs,id))))} : S.Value}:
  +v = marked_word(k,flags(xs,id))
  %L.allowed(xs,id,1n,v,ok) :
    {S.update(S.set_row(xs,id,1n,v),S.Good{owner(xs)},0n) == S.update(_,S.Good{owner(xs)},0n) : S.Value}
  {==}

def writes(+xs: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat, +extra: Nat,
    same: {marked_word(k,flags(xs,id)) == B.value(marked(k,extra,flags(xs,id))) : Nat},
    ok: {S.bit(Nat.is_lt(id,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {write(xs,id,k,Nat.is_lt(id,S.rows(xs))) == S.Good{after(xs,id,k,extra)} : S.Value}:
  +inside = Nat.is_lt(id,S.rows(xs))
  +in_range = T.enabled(True{},inside,T.yes(S.bit(inside),ok))
  %same : {write(xs,id,k,inside) == S.Good{owner(S.replaced(xs,id,1n,_))} : S.Value}
  %Equal.sym(Bool,inside,True{},in_range) :
    {write(xs,id,k,_) == S.Good{owner(S.replaced(xs,id,1n,marked_word(k,flags(xs,id))))} : S.Value}
  updated(xs,id,k,in_range)

def write_execution(+xs: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat, +order: Cmp,
    eq: {Nat.cmp(id,S.rows(xs)) == order : Cmp}) ->
  {S.put(0n,L.guarded(order,S.table(S.replaced(xs,id,1n,marked_word(k,flags(xs,id))))),S.blank()) ==
    write(xs,id,k,Cmp.is_lt(order)) : S.Value}:
  match order:
    case LT{}:
      Equal.sym(S.Value,write(xs,id,k,True{}),S.Good{owner(S.replaced(xs,id,1n,marked_word(k,flags(xs,id))))},
        updated(xs,id,k,%Equal.sym(Cmp,Nat.cmp(id,S.rows(xs)),LT{},eq) : {Cmp.is_lt(_) == True{} : Bool} {==}))
    case EQ{}: {==}
    case GT{}: {==}
