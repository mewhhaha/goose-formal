import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./ByteScan.bend as X
import ./ByteWord.bend as W
import ./Complement.bend as C
import ./Positive.bend as P
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L
import ./TokenWindow.bend as T
import ./Window.bend as V

# Compare a literal with the bytes at an i64& cursor and move past it.
# The end of the window is computed by an ordinary 64-bit addition.

def miss(v: Nat) -> S.Value:
  S.Good{S.Pair{S.Bit{False{}},S.Word{v}}}

def window(+xs: List<&2,Nat>, v: Nat, end: S.Value) -> S.Value:
  S.apply(~S.subview,S.view(xs),S.apply(~S.pair,S.word(v),end))

def body(+v: Nat, +end: S.Value, past: S.Value, equal: S.Value) -> S.Value:
  S.choose(past,miss(v),S.choose(S.invert(equal),miss(v),S.bind(end,+z => S.apply(~S.pair,S.bit(True{}),z))))

def beyond(+p: S.Policy, end: S.Value, +xs: List<&2,Nat>) -> S.Value:
  S.binary(S.SignedGt{},p,end,S.length(S.view(xs)))

def source(+p: S.Policy, +xs: List<&2,Nat>, +v: Nat, +end: S.Value, +ys: List<&2,Nat>) -> S.Value:
  body(v,end,beyond(p,end,xs),X.plain(window(xs,v,end),S.view(ys)))

# Neither a word nor a rejected sum gives the traversal another shape.
def bounded(lo: Bool, hi: Bool, a: V.Range) -> X.Input(S.within(hi,S.within(lo,V.view(a)))):
  T.input(lo,hi,a)

def input(ok: Bool, +xs: List<&2,Nat>, +v: Nat, +s: Nat) -> X.Input(window(xs,v,S.checked(ok,s))):
  match ok:
    case True{}:
      bounded(Nat.is_le(v,s),Nat.is_le(s,S.count(xs)),V.Part{v,Nat.sub(s,v),xs})
    case False{}:
      Unit{}

def part(+xs: List<&2,Nat>, v: Nat, n: Nat) -> V.Range:
  V.Part{v,n,xs}

def answer(+v: Nat, n: Nat, +ok: Bool) -> S.Atom:
  S.Pair{S.Bit{ok},S.Word{Bool.pick(Nat,ok,Nat.add(v,n),v)}}

def fits(+xs: List<&2,Nat>, v: Nat, n: Nat) -> Bool:
  Cmp.is_le(Z.compare(Nat.add(v,n),S.count(xs)))

def result(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>) -> S.Atom:
  +n = S.count(ys)
  answer(v,n,Bool.and(fits(xs,v,n),V.same(part(xs,v,n),V.whole(ys))))

def settle(+v: Nat, +n: Nat, +ok: Bool) ->
  {body(v,S.word(Nat.add(v,n)),S.bit(False{}),S.bit(ok)) == S.Good{answer(v,n,ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# With the end inside the slice the checked window has exactly the
# length of the literal.
def opened(+xs: List<&2,Nat>, +v: Nat, +n: Nat, inside: {Nat.is_le(Nat.add(v,n),S.count(xs)) == True{} : Bool}) ->
  {window(xs,v,S.word(Nat.add(v,n))) == V.view(part(xs,v,n)) : S.Value}:
  +s = Nat.add(v,n)
  +out = V.view(part(xs,v,n))
  %Equal.sym(Bool,Nat.is_le(s,S.count(xs)),True{},inside) :
    {S.within(_,S.within(Nat.is_le(v,s),S.Good{S.View{v,Nat.sub(s,v),xs}})) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(v,s),True{},L.ordered(v,n)) :
    {S.within(_,S.Good{S.View{v,Nat.sub(s,v),xs}}) == out : S.Value}
  %Equal.sym(Nat,Nat.sub(s,v),n,L.cancel(v,n)) : {S.Good{S.View{v,_,xs}} == out : S.Value}
  {==}

def truth(+b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_)
  Unit{}

def Inside(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>) -> Type:
  {Nat.is_le(Nat.add(v,S.count(ys)),S.count(xs)) == True{} : Bool}

def matched(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>,
            inside: Inside(xs,v,ys) & Inside(xs,v,ys)) ->
  {body(v,S.word(Nat.add(v,S.count(ys))),S.bit(False{}),X.plain(window(xs,v,S.word(Nat.add(v,S.count(ys)))),S.view(ys))) ==
    S.Good{answer(v,S.count(ys),V.same(part(xs,v,S.count(ys)),V.whole(ys)))} : S.Value}:
  (one,two) = inside
  +n = S.count(ys)
  +s = Nat.add(v,n)
  +a = part(xs,v,n)
  +same = V.same(a,V.whole(ys))
  +out : S.Value = S.Good{answer(v,n,same)}
  %Equal.sym(S.Value,window(xs,v,S.word(s)),V.view(a),opened(xs,v,n,one)) :
    {body(v,S.word(s),S.bit(False{}),X.plain(_,S.view(ys))) == out : S.Value}
  %Equal.sym(S.Value,X.plain(V.view(a),S.view(ys)),S.bit(same),
      V.compare(a,V.whole(ys),truth(Nat.is_le(s,S.count(xs)),two),V.valid(ys))) :
    {body(v,S.word(s),S.bit(False{}),_) == out : S.Value}
  settle(v,n,same)

def Answered(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>, order: Cmp) -> Type:
  +n = S.count(ys)
  +order = order
  {body(v,S.word(Nat.add(v,n)),S.bit(Cmp.is_gt(order)),X.plain(window(xs,v,S.word(Nat.add(v,n))),S.view(ys))) ==
    S.Good{answer(v,n,Bool.and(Cmp.is_le(order),V.same(part(xs,v,n),V.whole(ys))))} : S.Value}

def near(+s: Nat, +size: Nat, +order: Cmp, link: {Nat.cmp(s,size) == order : Cmp}, ok: {Cmp.is_le(order) == True{} : Bool}) ->
  {Nat.is_le(s,size) == True{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(s,size),order,link) : {Cmp.is_le(_) == True{} : Bool}
  ok

def ordered(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>, +order: Cmp,
            link: {Nat.cmp(Nat.add(v,S.count(ys)),S.count(xs)) == order : Cmp}) -> Answered(xs,v,ys,order):
  match order:
    case LT{}:
      matched(xs,v,ys,
        R.duplicate(Bool,Nat.is_le(Nat.add(v,S.count(ys)),S.count(xs)),True{},
          near(Nat.add(v,S.count(ys)),S.count(xs),LT{},link,{==})))
    case EQ{}:
      matched(xs,v,ys,
        R.duplicate(Bool,Nat.is_le(Nat.add(v,S.count(ys)),S.count(xs)),True{},
          near(Nat.add(v,S.count(ys)),S.count(xs),EQ{},link,{==})))
    case GT{}:
      {==}

def compared(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>,
             clear: {Z.high(63n,Nat.add(v,S.count(ys))) == False{} : Bool}) ->
  Answered(xs,v,ys,Z.compare(Nat.add(v,S.count(ys)),S.count(xs))):
  +s = Nat.add(v,S.count(ys))
  +n = S.count(xs)
  %Equal.sym(Bool,Z.high(63n,s),False{},clear) : Answered(xs,v,ys,Z.order(_,Z.high(63n,n),s,n))
  B.length(order => Answered(xs,v,ys,order),63n,s,n,{==},fit => ordered(xs,v,ys,Nat.cmp(s,n),{==}))

# The entry condition keeps the end a nonnegative word.
def Split(a: Bool, b: Bool, c: Bool) -> Type:
  {a == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool}

def split(+a: Bool, +b: Bool, +c: Bool,
          ok: {S.binary(S.And{},S.Exact{},S.choose(S.bit(a),S.bit(b),S.bit(False{})),S.bit(c)) == S.bit(True{}) : S.Value}) ->
  Split(a,b,c):
  match a b c:
    case True{} True{} True{}:
      ({==},{==},{==})
    case True{} True{} False{}:
      B.never(Split(True{},True{},False{}),B.absurd(ok))
    case True{} False{} _:
      B.never(Split(True{},False{},c),B.absurd(ok))
    case False{} _ _:
      B.never(Split(False{},b,c),B.absurd(ok))

def clear(+v: Nat, +n: Nat, first: {Z.high(63n,v) == False{} : Bool}, second: {Z.high(63n,n) == False{} : Bool},
          safe: {S.safe(S.Plus{},63n,v,n) == True{} : Bool}) -> {Z.high(63n,Nat.add(v,n)) == False{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Nat,Nat.add(v,0n),v,W.unmoved(v)) : {Z.high(63n,_) == False{} : Bool}
      first
    case 1n+ +j:
      B.low(Z.high(63n,Nat.add(v,1n+j)),
        %B.room(63n,v,j,first,second) : {_ == True{} : Bool}
        safe)

def below(+s: Nat, ok: {Z.high(63n,s) == False{} : Bool}) -> Z.Below(s,Z.weight(63n)):
  P.below(63n,s,
    %Equal.sym(Bool,Z.high(63n,s),False{},ok) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})

def Clear(v: Nat, n: Nat) -> Type:
  {Z.high(63n,Nat.add(v,n)) == False{} : Bool}

def joined(+v: Nat, +n: Nat,
           ok: Split(Cmp.is_ge(Z.compare(v,0n)),Cmp.is_ge(Z.compare(n,0n)),S.safe(S.Plus{},63n,v,n))) -> Clear(v,n):
  (a,b,c) = ok
  clear(v,n,W.positive(v,a),W.positive(n,b),c)

def Admitted(+v: Nat, +n: Nat) -> Type:
  {S.binary(S.And{},S.Exact{},S.choose(S.bit(Cmp.is_ge(Z.compare(v,0n))),S.bit(Cmp.is_ge(Z.compare(n,0n))),S.bit(False{})),
    S.bit(S.safe(S.Plus{},63n,v,n))) == S.bit(True{}) : S.Value}

def admitted(+v: Nat, +n: Nat, ok: Admitted(v,n)) -> Clear(v,n):
  joined(v,n,split(Cmp.is_ge(Z.compare(v,0n)),Cmp.is_ge(Z.compare(n,0n)),S.safe(S.Plus{},63n,v,n),ok))

def twice(+v: Nat, +n: Nat, ok: Clear(v,n)) -> Clear(v,n) & Clear(v,n):
  R.duplicate(Bool,Z.high(63n,Nat.add(v,n)),False{},ok)

def summed(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>, both: Clear(v,S.count(ys)) & Clear(v,S.count(ys))) ->
  {source(S.Exact{},xs,v,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(S.count(ys))),ys) ==
    S.Good{result(xs,v,ys)} : S.Value}:
  (one,two) = both
  +n = S.count(ys)
  +s = Nat.add(v,n)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(n)),S.word(s),
      P.exact(63n,v,n,C.twice(s,Z.weight(63n),below(s,one)))) :
    {source(S.Exact{},xs,v,_,ys) == S.Good{result(xs,v,ys)} : S.Value}
  compared(xs,v,ys,two)

def total(+xs: List<&2,Nat>, +v: Nat, +ys: List<&2,Nat>, ok: Admitted(v,S.count(ys))) ->
  {source(S.Exact{},xs,v,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(S.count(ys))),ys) ==
    S.Good{result(xs,v,ys)} : S.Value}:
  summed(xs,v,ys,twice(v,S.count(ys),admitted(v,S.count(ys),ok)))
