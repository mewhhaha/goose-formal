import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./DecimalStep.bend as D
import ./Guard.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Literal.bend as I
import ./Positive.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# x > (2^k - 1) - y holds exactly when x + y needs the sign bit. The width
# stays open in the lemmas, so 2^63 is never expanded.
def exceeds(+k: Nat, +x: Nat, +y: Nat, fit: Z.Below(y,Z.weight(k))) ->
  {Nat.is_gt(x,Nat.sub(Z.mask(k),y)) == Z.high(k,Nat.add(x,y)) : Bool}:
  +m = Z.mask(k)
  +room = Nat.sub(m,y)
  %Equal.sym(Bool,Nat.is_gt(x,room),Bool.not(Nat.is_le(x,room)),D.not_above(Nat.cmp(x,room))) :
    {_ == Z.high(k,Nat.add(x,y)) : Bool}
  %D.negated(Z.high(k,Nat.add(x,y))) : {Bool.not(Nat.is_le(x,room)) == _ : Bool}
  %Equal.sym(Bool,Bool.not(Z.high(k,Nat.add(x,y))),Nat.is_lt(Nat.add(x,y),Z.weight(k)),Z.within(k,Nat.add(x,y))) :
    {Bool.not(Nat.is_le(x,room)) == Bool.not(_) : Bool}
  %Equal.sym(Bool,Nat.is_lt(Nat.add(x,y),1n+m),Nat.is_le(Nat.add(x,y),m),Z.closed(Nat.add(x,y),m)) :
    {Bool.not(Nat.is_le(x,room)) == Bool.not(_) : Bool}
  %A.swap(y,x) : {Bool.not(Nat.is_le(x,room)) == Bool.not(Nat.is_le(_,m)) : Bool}
  %I.cancel(y,x,room) : {Bool.not(_) == Bool.not(Nat.is_le(Nat.add(y,x),m)) : Bool}
  %Equal.sym(Nat,Nat.add(y,room),m,O.restore(m,y,fit)) :
    {Bool.not(Nat.is_le(Nat.add(y,x),_)) == Bool.not(Nat.is_le(Nat.add(y,x),m)) : Bool}
  {==}

def over(+k: Nat, +x: Nat, +y: Nat, +sixty: {k == 63n : Nat}, a: D.Clear(63n,x), +b: D.Clear(k,y)) ->
  {D.above(x,D.limit(k,y)) == S.bit(Z.high(k,Nat.add(x,y))) : S.Value}:
  +room = Nat.sub(Z.mask(k),y)
  %Equal.sym(S.Value,D.limit(k,y),S.word(room),D.bounded(k,y,(b,b))) :
    {D.above(x,_) == S.bit(Z.high(k,Nat.add(x,y))) : S.Value}
  %Equal.sym(S.Value,D.above(x,S.word(room)),S.bit(Nat.is_gt(x,room)),D.compared(x,room,a,
      %sixty : D.Clear(_,room)
      D.under(k,room,D.below_top(k,y)))) :
    {_ == S.bit(Z.high(k,Nat.add(x,y))) : S.Value}
  %exceeds(k,x,y,D.small(k,y,b)) : {S.bit(Nat.is_gt(x,room)) == S.bit(_) : S.Value}
  {==}

def plus(x: S.Value, y: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},x,y)

def exact(+k: Nat, +x: Nat, +y: Nat, +clear: D.Clear(k,Nat.add(x,y))) ->
  {S.checked(S.safe(S.Plus{},k,x,y),S.sum(1n+k,x,y)) == S.word(Nat.add(x,y)) : S.Value}:
  P.exact(k,x,y,(D.small(k,Nat.add(x,y),clear),D.small(k,Nat.add(x,y),clear)))

def kept(v: S.Value) -> S.Value:
  S.apply(~S.pair,S.bit(True{}),v)

def accepted(h: Bool, +x: Nat, +y: Nat, +eq: {Z.high(63n,Nat.add(x,y)) == h : Bool}, +event: S.Value) ->
  {S.choose(S.bit(h),event,kept(plus(S.word(x),S.word(y)))) ==
   S.choose(S.bit(h),event,kept(S.word(Nat.add(x,y)))) : S.Value}:
  match h:
    case True{}: {==}
    case False{}:
      %Equal.sym(S.Value,plus(S.word(x),S.word(y)),S.word(Nat.add(x,y)),exact(63n,x,y,eq)) :
        {kept(_) == kept(S.word(Nat.add(x,y))) : S.Value}
      {==}

def guard(p: S.Value, q: S.Value, r: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},p,q),r)

def split(h: Bool, i: Bool, +x: Nat, +y: Nat, +a: {Z.high(63n,x) == h : Bool}, +b: {Z.high(63n,y) == i : Bool},
          +event: S.Value) ->
  {S.choose(guard(S.bit(h),S.bit(i),D.above(x,D.limit(63n,y))),event,kept(plus(S.word(x),S.word(y)))) ==
   S.choose(S.bit(Bool.or(h,Bool.or(i,Z.high(63n,Nat.add(x,y))))),event,kept(S.word(Nat.add(x,y)))) : S.Value}:
  match h i:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      %Equal.sym(S.Value,D.above(x,D.limit(63n,y)),S.bit(Z.high(63n,Nat.add(x,y))),over(63n,x,y,{==},a,b)) :
        {S.choose(guard(S.bit(False{}),S.bit(False{}),_),event,kept(plus(S.word(x),S.word(y)))) ==
         S.choose(S.bit(Z.high(63n,Nat.add(x,y))),event,kept(S.word(Nat.add(x,y)))) : S.Value}
      accepted(Z.high(63n,Nat.add(x,y)),x,y,{==},event)

def negative(h: Bool, x: Nat) -> {Cmp.is_lt(Z.order(h,False{},x,0n)) == h : Bool}:
  match h x:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+i: {==}

def computed(+x: Nat, +y: Nat, +event: S.Value) ->
  {S.choose(guard(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.bit(Cmp.is_lt(Z.compare(y,0n))),D.above(x,D.limit(63n,y))),
     event,kept(plus(S.word(x),S.word(y)))) ==
   S.choose(S.bit(L.refused(x,y)),event,kept(S.word(Nat.add(x,y)))) : S.Value}:
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(x,0n)),Z.high(63n,x),negative(Z.high(63n,x),x)) :
    {S.choose(guard(S.bit(_),S.bit(Cmp.is_lt(Z.compare(y,0n))),D.above(x,D.limit(63n,y))),
       event,kept(plus(S.word(x),S.word(y)))) ==
     S.choose(S.bit(L.refused(x,y)),event,kept(S.word(Nat.add(x,y)))) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(y,0n)),Z.high(63n,y),negative(Z.high(63n,y),y)) :
    {S.choose(guard(S.bit(Z.high(63n,x)),S.bit(_),D.above(x,D.limit(63n,y))),
       event,kept(plus(S.word(x),S.word(y)))) ==
     S.choose(S.bit(L.refused(x,y)),event,kept(S.word(Nat.add(x,y)))) : S.Value}
  split(Z.high(63n,x),Z.high(63n,y),x,y,{==},{==},event)

# The report itself. The signed bounds admit only rows that exist.
def none() -> S.Value:
  S.boundary(True{},0n)

def chosen(+lo: Cmp, +hi: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)),S.bit(False{}))

def named(+lo: Cmp, +hi: Cmp, item: S.Value) -> S.Value:
  S.choose(chosen(lo,hi),S.widen32(item),none())

def told(v: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.apply(~S.pair,v,S.view(L.message())),S.bit(True{})),S.word(0n))

def raw(+lo: Cmp, +hi: Cmp, +inside: Bool, +c: Nat) -> S.Value:
  +v = named(lo,hi,S.within(inside,S.word(c)))
  S.apply(~S.pair,S.seq(v,S.apply(~S.pair,S.apply(~S.pair,v,S.view(L.message())),S.bit(True{}))),S.word(0n))

def reported(+lo: Cmp, +hi: Cmp, +inside: Bool, ok: H.Covered(inside,lo,hi), +c: Nat) ->
  {raw(lo,hi,inside,c) == told(named(lo,hi,S.word(c))) : S.Value}:
  match lo hi inside:
    case LT{} _ _: {==}
    case _ LT{} True{}: {==}
    case EQ{} LT{} False{}: match ok:
    case GT{} LT{} False{}: match ok:
    case _ EQ{} _: {==}
    case _ GT{} _: {==}

def event(token: S.Atom) -> S.Atom:
  S.Pair{S.Pair{S.Pair{token,S.View{0n,33n,L.message()}},S.Bit{True{}}},S.Word{0n}}

def present(+lo: Cmp, +hi: Cmp, +c: Nat) -> (&v:S.Atom -> {told(named(lo,hi,S.word(c))) == S.Good{v} : S.Value}):
  match lo hi:
    case LT{} _: (event(S.Limit{True{},0n}),{==})
    case EQ{} LT{}: (event(S.Word{B.extend(31n,32n,c)}),{==})
    case GT{} LT{}: (event(S.Word{B.extend(31n,32n,c)}),{==})
    case EQ{} EQ{}: (event(S.Limit{True{},0n}),{==})
    case GT{} EQ{}: (event(S.Limit{True{},0n}),{==})
    case EQ{} GT{}: (event(S.Limit{True{},0n}),{==})
    case GT{} GT{}: (event(S.Limit{True{},0n}),{==})

def L.sum(p0, p1, p2, p3):
  +p0 = p0
  +n = S.bits64(p1)
  +x = S.bits64(p2)
  +y = S.bits64(p3)
  +lo = Z.compare(n,0n)
  +hi = Z.compare(n,S.rows(p0))
  +inside = Nat.is_lt(n,S.rows(p0))
  +c = S.cell(S.row_at(p0,n),3n)
  +event = told(named(lo,hi,S.word(c)))
  %Equal.sym(S.Value,raw(lo,hi,inside,c),event,reported(lo,hi,inside,H.covered(n,S.rows(p0)),c)) :
    {S.choose(guard(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.bit(Cmp.is_lt(Z.compare(y,0n))),D.above(x,D.limit(63n,y))),
       _,kept(plus(S.word(x),S.word(y)))) == L.summed(p0,n,x,y) : S.Value}
  computed(x,y,event)

def either(h: Bool, event: S.Value, exists: (&v:S.Atom -> {event == S.Good{v} : S.Value}), n: Nat) ->
  (&v:S.Atom -> {S.choose(S.bit(h),event,kept(S.word(n))) == S.Good{v} : S.Value}):
  match h:
    case True{}: exists
    case False{}: (S.Pair{S.Bit{True{}},S.Word{n}},{==})

def Safety.total(p0, p1, p2, p3):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +n = S.bits64(p1)
  +x = S.bits64(p2)
  +y = S.bits64(p3)
  +c = S.cell(S.row_at(p0,n),3n)
  %Equal.sym(S.Value,Model.run(p0,p1,p2,p3),L.summed(p0,n,x,y),L.sum(p0,p1,p2,p3)) :
    (&v:S.Atom -> {_ == S.Good{v} : S.Value})
  either(L.refused(x,y),told(named(Z.compare(n,0n),Z.compare(n,S.rows(p0)),S.word(c))),
    present(Z.compare(n,0n),Z.compare(n,S.rows(p0)),c),Nat.add(x,y))
