import Base
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Countdown.bend as Count
import ./PagedLaws.bend as Q
import ./Positive.bend as P
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Visits.bend as V
import ./WorkList.bend as L

def Clear(+n: Nat) -> Data:
  {Z.high(63n,n) == False{} : Bool}

def through(a: Nat, b: Nat, c: Nat, one: Z.Below(a,b), two: Z.Below(b,c)) -> Z.Below(a,c):
  match a b c:
    case _ 0n _: Empty.absurd(Z.Below(a,c),B.impossible(a,one))
    case _ 1n+ +y 0n: Empty.absurd(Z.Below(a,0n),B.impossible(1n+y,two))
    case 0n 1n+_ 1n+_: Unit{}
    case 1n+x 1n+y 1n+z: through(x,y,z,one,two)

# A number below a table's length has no sign bit.
def lower(+a: Nat, +n: Nat, small: Clear(n), low: Z.Below(a,n)) -> Clear(a):
  Q.clear(63n,a,through(a,n,Z.weight(63n),low,Count.bounded(n,small)))

def signed(+a: Nat, +b: Nat, +one: Clear(a), +two: Clear(b)) -> {Z.compare(a,b) == Nat.cmp(a,b) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,a),False{},one) : {Z.order(_,Z.high(63n,b),a,b) == Nat.cmp(a,b) : Cmp}
  %Equal.sym(Bool,Z.high(63n,b),False{},two) : {Z.order(False{},_,a,b) == Nat.cmp(a,b) : Cmp}
  {==}

# One more round is left, and the next index is exact.
def Ahead(+r: Nat, +at: Nat, +n: Nat) -> Type:
  {Nat.add(Nat.add(at,1n),r) == n : Nat} & {S.checked(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n)) == S.word(Nat.add(at,1n)) : S.Value}

def equal(n: Nat, low: Z.Below(n,n)) -> Empty:
  match n:
    case 0n: low
    case 1n+k: equal(k,low)

def exact(+at: Nat, fit: Z.Below(Nat.add(at,1n),Z.weight(63n)) & Z.Below(Nat.add(at,1n),Z.weight(63n))) ->
  {S.checked(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n)) == S.word(Nat.add(at,1n)) : S.Value}:
  P.exact(63n,at,1n,fit)

# Without a round left the index is not below the end.
def stuck(+at: Nat, +n: Nat, low: Z.Below(at,n), left: {Nat.add(at,0n) == n : Nat}) -> Empty:
  equal(n,
    %Equal.trans(Nat,at,Nat.add(at,0n),n,Equal.sym(Nat,Nat.add(at,0n),at,A.right_zero(at)),left) : Z.Below(_,n)
    low)

def ahead(+r: Nat, +at: Nat, +n: Nat, +small: Clear(n), +left: {Nat.add(at,1n+r) == n : Nat}) -> Ahead(r,at,n):
  +wide : Clear(Nat.add(at,1n+r)) = %Equal.sym(Nat,Nat.add(at,1n+r),n,left) : Clear(_)
    small
  (Equal.trans(Nat,Nat.add(Nat.add(at,1n),r),Nat.add(at,1n+r),n,Count.shift(at,r),left),
    exact(at,(Count.room(at,r,wide),Count.room(at,r,wide))))

# The list from one position on.
def skip(xs: List<&2,List<&2,Nat>>, at: Nat) -> List<&2,List<&2,Nat>>:
  match xs at:
    case Nil{} _: Nil{}
    case row <> rest 0n: row <> rest
    case row <> rest 1n+i: skip(rest,i)

def all(xs: List<&2,List<&2,Nat>>) -> {skip(xs,0n) == xs : List<&2,List<&2,Nat>>}:
  match xs:
    case Nil{}: {==}
    case row <> rest: {==}

def nothing(i: Nat, below: V.Yes(Nat.is_lt(i,0n))) -> V.Yes(False{}):
  match i:
    case 0n: below
    case 1n+_: below

def here(+xs: List<&2,List<&2,Nat>>, at: Nat, below: V.Yes(Nat.is_lt(at,S.rows(xs)))) ->
  {skip(xs,at) == S.row_at(xs,at) <> skip(xs,Nat.add(at,1n)) : List<&2,List<&2,Nat>>}:
  match xs at:
    case Nil{} +i: Empty.absurd({skip(Nil{},i) == S.row_at(Nil{},i) <> skip(Nil{},Nat.add(i,1n)) : List<&2,List<&2,Nat>>},V.never(nothing(i,below)))
    case +row <> +rest 0n: %Equal.sym(List<&2,List<&2,Nat>>,skip(rest,0n),rest,all(rest)) : {row <> rest == row <> _ : List<&2,List<&2,Nat>>}
      {==}
    case +row <> +rest 1n+ +i: here(rest,i,below)

def past(+xs: List<&2,List<&2,Nat>>, at: Nat, over: {Nat.is_lt(at,S.rows(xs)) == False{} : Bool}) -> {skip(xs,at) == Nil{} : List<&2,List<&2,Nat>>}:
  match xs at:
    case Nil{} _: {==}
    case +row <> +rest 0n: Empty.absurd({row <> rest == Nil{} : List<&2,List<&2,Nat>>},V.never(Equal.sym(Bool,True{},False{},over)))
    case +row <> +rest 1n+ +i: past(rest,i,over)

# Look for a number in the list from one position on, as a loop does.
def look(k: Nat, +xs: List<&2,List<&2,Nat>>, +x: S.Value, +b: S.Value, +i: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+ +n:
      S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(S.table(xs))),
        S.bind(S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(0n))),+v =>
          S.choose(S.binary(S.Eq{},S.Exact{},v,x),
            S.bind(S.bit(True{}),+b => look(n,xs,x,b,S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n)))),
            look(n,xs,x,b,S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))))),b)

def found(b: Bool, xs: List<&2,List<&2,Nat>>, at: Nat, +x: Nat) -> Bool:
  Bool.or(b,S.seen(L.names(skip(xs,at)),x))

def round(inside: Bool, +c: Nat, +x: Nat, yes: S.Value, no: S.Value, b: Bool) -> S.Value:
  +inside = inside
  S.choose(S.bit(inside),S.seq(S.within(inside,S.word(c)),
    S.choose(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(c)),S.word(x)),yes,no)),S.bit(b))

def nothing_more(b: Bool) -> {b == Bool.or(b,False{}) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def settle(e: Bool, b: Bool, s: Bool) ->
  {S.choose(S.bit(e),S.bit(Bool.or(True{},s)),S.bit(Bool.or(b,s))) == S.bit(Bool.or(b,Bool.or(e,s))) : S.Value}:
  match e b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def reach(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, listed: V.Yes(Nat.is_lt(i,S.rows(xs))), count: L.Counted(n,xs)) -> Z.Below(i,n):
  L.room(n,xs,i,listed,count)

def next(+i: Nat) -> S.Value:
  S.checked(S.safe(S.Plus{},63n,i,1n),S.sum(64n,i,1n))

def Again(+xs: List<&2,List<&2,Nat>>, +x: Nat, +b: Bool, +i: Nat, +yes: S.Value, +no: S.Value) -> Type:
  {yes == S.bit(True{}) : S.Value} & {no == S.bit(found(b,xs,Nat.add(i,1n),x)) : S.Value}

def onward(+xs: List<&2,List<&2,Nat>>, +x: Nat, +b: Bool, +i: Nat, +yes: S.Value, +no: S.Value, +test: V.Yes(Nat.is_lt(i,S.rows(xs))),
           more: Again(xs,x,b,i,yes,no)) -> {round(True{},S.cell(S.row_at(xs,i),0n),x,yes,no,b) == S.bit(found(b,xs,i,x)) : S.Value}:
  (one,two) = more
  +c = S.cell(S.row_at(xs,i),0n)
  +s = S.seen(L.names(skip(xs,Nat.add(i,1n))),x)
  %Equal.sym(S.Value,yes,S.bit(True{}),one) : {S.choose(S.bit(Nat.is_eq(c,x)),_,no) == S.bit(found(b,xs,i,x)) : S.Value}
  %Equal.sym(S.Value,no,S.bit(Bool.or(b,s)),two) : {S.choose(S.bit(Nat.is_eq(c,x)),S.bit(True{}),_) == S.bit(found(b,xs,i,x)) : S.Value}
  %Equal.sym(List<&2,List<&2,Nat>>,skip(xs,i),S.row_at(xs,i) <> skip(xs,Nat.add(i,1n)),here(xs,i,test)) :
    {S.choose(S.bit(Nat.is_eq(c,x)),S.bit(True{}),S.bit(Bool.or(b,s))) == S.bit(Bool.or(b,S.seen(L.names(_),x))) : S.Value}
  settle(Nat.is_eq(c,x),b,s)

# One round, with its test and the later rounds as parameters.
def turned(+xs: List<&2,List<&2,Nat>>, +x: Nat, +b: Bool, +i: Nat, inside: Bool, +test: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
           +yes: S.Value, +no: S.Value, more: V.Yes(inside) -> Again(xs,x,b,i,yes,no)) ->
  {round(inside,S.cell(S.row_at(xs,i),0n),x,yes,no,b) == S.bit(found(b,xs,i,x)) : S.Value}:
  match inside:
    case False{}:
      %Equal.sym(List<&2,List<&2,Nat>>,skip(xs,i),Nil{},past(xs,i,test)) : {S.bit(b) == S.bit(Bool.or(b,S.seen(L.names(_),x))) : S.Value}
      %nothing_more(b) : {S.bit(b) == S.bit(_) : S.Value}
      {==}
    case True{}:
      onward(xs,x,b,i,yes,no,test,more({==}))

def later(+r: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +b: Bool, +i: Nat, +n: Nat, on: Ahead(r,i,n),
          yes: @+left: {Nat.add(Nat.add(i,1n),r) == n : Nat} -> {look(1n+r,xs,S.word(x),S.bit(True{}),S.word(Nat.add(i,1n))) == S.bit(found(True{},xs,Nat.add(i,1n),x)) : S.Value},
          no: @+left: {Nat.add(Nat.add(i,1n),r) == n : Nat} -> {look(1n+r,xs,S.word(x),S.bit(b),S.word(Nat.add(i,1n))) == S.bit(found(b,xs,Nat.add(i,1n),x)) : S.Value}) ->
  {look(1n+r,xs,S.word(x),S.bit(True{}),next(i)) == S.bit(True{}) : S.Value} & {look(1n+r,xs,S.word(x),S.bit(b),next(i)) == S.bit(found(b,xs,Nat.add(i,1n),x)) : S.Value}:
  (+left,+same) = on
  (%Equal.sym(S.Value,next(i),S.word(Nat.add(i,1n)),same) : {look(1n+r,xs,S.word(x),S.bit(True{}),_) == S.bit(True{}) : S.Value}
    yes(left),
   %Equal.sym(S.Value,next(i),S.word(Nat.add(i,1n)),same) : {look(1n+r,xs,S.word(x),S.bit(b),_) == S.bit(found(b,xs,Nat.add(i,1n),x)) : S.Value}
    no(left))

def looks(rest: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +b: Bool, +i: Nat, +n: Nat, +small: Clear(n), +count: L.Counted(n,xs),
          +left: {Nat.add(i,rest) == n : Nat}) -> {look(1n+rest,xs,S.word(x),S.bit(b),S.word(i)) == S.bit(found(b,xs,i,x)) : S.Value}:
  match rest:
    case 0n:
      turned(xs,x,b,i,Nat.is_lt(i,S.rows(xs)),{==},look(0n,xs,S.word(x),S.bit(True{}),next(i)),look(0n,xs,S.word(x),S.bit(b),next(i)),
        +on => Empty.absurd({S.Fault{} == S.bit(True{}) : S.Value} & {S.Fault{} == S.bit(found(b,xs,Nat.add(i,1n),x)) : S.Value},
          stuck(i,n,reach(n,xs,i,on,count),left)))
    case 1n+ +r:
      turned(xs,x,b,i,Nat.is_lt(i,S.rows(xs)),{==},look(1n+r,xs,S.word(x),S.bit(True{}),next(i)),look(1n+r,xs,S.word(x),S.bit(b),next(i)),
        +on => later(r,xs,x,b,i,n,ahead(r,i,n,small,left),
          +l => looks(r,xs,x,True{},Nat.add(i,1n),n,small,count,l),+l => looks(r,xs,x,b,Nat.add(i,1n),n,small,count,l)))
