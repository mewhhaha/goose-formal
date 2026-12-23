import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DownSweep.bend as DS
import ./RowBound.bend as H
import ./SignedGroups.bend as SG
import ./Token.bend as Tk
import ./SlotAppend.bend as A
import ./SlotRows.bend as W
import ./SlotSafety.bend as P

def counted(+t: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {A.count(A.record(S.table(t),n),S.Exact{}) == A.record(S.table(t),1n+n) : S.Value}:
  +r = A.record(S.table(t),n)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(1n+n),next) :
    {S.update(_,r,14n) == A.record(S.table(t),1n+n) : S.Value}
  {==}

def outcome(skip: Bool, order: Cmp, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  +skip = skip
  A.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,skip,xs,Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(order),ys,zs))),
    Bool.pick(Nat,skip,n,1n+n))

def written(+seen: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {A.guarded(False{},False{},S.bit(seen),S.Exact{},A.record(S.table(xs),n),
     A.edited(S.update(A.store(Cmp.is_lt(order),order,ys,zs),A.record(S.table(xs),n),1n),S.Exact{})) ==
   outcome(seen,order,xs,ys,zs,n) : S.Value}:
  match seen order:
    case True{} _: {==}
    case False{} LT{}: counted(ys,n,next)
    case False{} EQ{}: counted(zs,n,next)
    case False{} GT{}: counted(zs,n,next)

def unsigned(+n: Nat, +len: Nat, a: {Z.high(63n,n) == False{} : Bool}, b: {Z.high(63n,len) == False{} : Bool}) ->
  {A.spare(n,len) == Nat.is_lt(n,len) : Bool}:
  %Equal.sym(Bool,Z.high(63n,n),False{},a) : {Cmp.is_lt(Z.order(_,Z.high(63n,len),n,len)) == Nat.is_lt(n,len) : Bool}
  %Equal.sym(Bool,Z.high(63n,len),False{},b) : {Cmp.is_lt(Z.order(False{},_,n,len)) == Nat.is_lt(n,len) : Bool}
  {==}

def reached(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +small: {A.full(n) == False{} : Bool}, fits: P.Fits(n,S.rows(xs))) ->
  {A.guarded(False{},False{},DS.start(xs,n,x,S.Exact{}),S.Exact{},A.record(S.table(xs),n),
     A.edited(S.update(A.store(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),S.replaced(xs,n,0n,x),A.appended(xs,x)),A.record(S.table(xs),n),1n),S.Exact{})) ==
   outcome(DS.any(n,xs,x),Nat.cmp(n,S.rows(xs)),xs,S.replaced(xs,n,0n,x),A.appended(xs,x),n) : S.Value}:
  (clear,rest) = fits
  (top,le) = rest
  +clear = clear
  +len = S.rows(xs)
  +order = Nat.cmp(n,len)
  +ys = S.replaced(xs,n,0n,x)
  +zs = A.appended(xs,x)
  +old = A.record(S.table(xs),n)
  +seen = DS.any(n,xs,x)
  %Equal.sym(Bool,A.spare(n,len),Nat.is_lt(n,len),unsigned(n,len,clear,top)) :
    {A.guarded(False{},False{},DS.start(xs,n,x,S.Exact{}),S.Exact{},old,A.edited(S.update(A.store(_,order,ys,zs),old,1n),S.Exact{})) ==
     outcome(seen,order,xs,ys,zs,n) : S.Value}
  %Equal.sym(S.Value,DS.start(xs,n,x,S.Exact{}),S.bit(seen),P.found(xs,n,x,clear,le)) :
    {A.guarded(False{},False{},_,S.Exact{},old,A.edited(S.update(A.store(Cmp.is_lt(order),order,ys,zs),old,1n),S.Exact{})) ==
     outcome(seen,order,xs,ys,zs,n) : S.Value}
  written(seen,order,xs,ys,zs,n,P.increment(n,clear,small))

def decide(+a: Bool, +b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, small: {A.full(n) == b : Bool},
           ok: {S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(True{}),P.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {A.guarded(a,b,DS.start(xs,n,x,S.Exact{}),S.Exact{},A.record(S.table(xs),n),
     A.edited(S.update(A.store(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),S.replaced(xs,n,0n,x),A.appended(xs,x)),A.record(S.table(xs),n),1n),S.Exact{})) ==
   outcome(Bool.or(Bool.or(a,b),DS.any(n,xs,x)),Nat.cmp(n,S.rows(xs)),xs,S.replaced(xs,n,0n,x),A.appended(xs,x),n) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: reached(xs,n,x,small,P.fits(n,S.rows(xs),ok))

def result(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, ok: {P.entry(n,S.rows(xs),x) == S.bit(True{}) : S.Value}) ->
  {A.body(xs,n,x,DS.start(xs,n,x,S.Exact{}),S.Exact{}) == A.record(S.table(A.after(xs,n,x)),A.size(xs,n,x)) : S.Value}:
  decide(A.negative(x),A.full(n),xs,n,x,{==},ok)

# Searching a prefix sees only that prefix, so extending it by the
# written row is enough to find the key.
def hit(+a: Bool, +b: Bool, ok: {b == True{} : Bool}) -> {Bool.or(b,a) == True{} : Bool}:
  %Equal.sym(Bool,b,True{},ok) : {Bool.or(_,a) == True{} : Bool} {==}

def equal(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: equal(k)

def last(+n: Nat, +ys: List<&2,List<&2,Nat>>, +x: Nat, at: {DS.field(ys,n) == x : Nat}) -> {DS.any(1n+n,ys,x) == True{} : Bool}:
  hit(DS.any(n,ys,x),Nat.is_eq(DS.field(ys,n),x),%Equal.sym(Nat,DS.field(ys,n),x,at) : {Nat.is_eq(_,x) == True{} : Bool} equal(x))

def level(+n: Nat, +len: Nat, no: {Nat.is_lt(n,len) == False{} : Bool}, le: {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool}) -> {n == len : Nat}:
  match n len:
    case 0n 0n: {==}
    case 0n 1n+k: Empty.absurd({0n == 1n+k : Nat},Tk.yes(S.bit(False{}),%no : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},Tk.yes(S.bit(False{}),%le : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case 1n+ +i 1n+ +k: %level(i,k,no,le) : {1n+i == 1n+_ : Nat} {==}

def landed(+b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
           le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {DS.field(Bool.pick(List<&2,List<&2,Nat>>,b,S.replaced(xs,n,0n,x),A.appended(xs,x)),n) == x : Nat}:
  match b:
    case True{}: W.reused(xs,n,x,H.less(n,S.rows(xs),here))
    case False{}:
      %Equal.sym(Nat,n,S.rows(xs),level(n,S.rows(xs),here,le)) : {DS.field(A.appended(xs,x),_) == x : Nat}
      W.fresh(xs,x)

def carry(+i: Nat, +n: Nat, +len: Nat, below: Z.Below(i,n), le: {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool}) -> Z.Below(i,len):
  match i n len:
    case _ 0n _: Empty.absurd(Z.Below(i,len),below)
    case _ 1n+m 0n: Empty.absurd(Z.Below(i,0n),Tk.yes(S.bit(False{}),%le : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case 0n 1n+m 1n+k: Unit{}
    case 1n+j 1n+m 1n+k: carry(j,m,k,below,le)

def kept(+b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +i: Nat, below: Z.Below(i,n),
         le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {S.row_at(Bool.pick(List<&2,List<&2,Nat>>,b,S.replaced(xs,n,0n,x),A.appended(xs,x)),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match b:
    case True{}: W.other(xs,n,x,i,below)
    case False{}: W.older(xs,x,i,carry(i,n,S.rows(xs),below,le))

def order(+n: Nat, +len: Nat, fits: P.Fits(n,len)) -> {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool}:
  (clear,rest) = fits
  (top,le) = rest
  le

# Either the key was in the prefix already, or the new last row holds it.
def held(+seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, here: {DS.any(n,xs,x) == seen : Bool},
         le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {DS.any(Bool.pick(Nat,seen,n,1n+n),Bool.pick(List<&2,List<&2,Nat>>,seen,xs,A.placed(xs,n,x)),x) == True{} : Bool}:
  match seen:
    case True{}: here
    case False{}: last(n,A.placed(xs,n,x),x,landed(Nat.is_lt(n,S.rows(xs)),xs,n,x,{==},le))

def recorded(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, a: {A.negative(x) == False{} : Bool}, b: {A.full(n) == False{} : Bool},
             ok: {P.entry(n,S.rows(xs),x) == S.bit(True{}) : S.Value}) ->
  {DS.any(A.size(xs,n,x),A.after(xs,n,x),x) == True{} : Bool}:
  +a = a
  +b = b
  +seen = DS.any(n,xs,x)
  +len = S.rows(xs)
  part : {S.choose(S.choose(S.bit(False{}),S.bit(True{}),S.bit(A.full(n))),S.bit(True{}),P.room(n,len)) == S.bit(True{}) : S.Value} =
    %a : {S.choose(S.choose(S.bit(_),S.bit(True{}),S.bit(A.full(n))),S.bit(True{}),P.room(n,len)) == S.bit(True{}) : S.Value} ok
  room : {P.room(n,len) == S.bit(True{}) : S.Value} =
    %b : {S.choose(S.bit(_),S.bit(True{}),P.room(n,len)) == S.bit(True{}) : S.Value} part
  %Equal.sym(Bool,A.negative(x),False{},a) : {DS.any(Bool.pick(Nat,Bool.or(Bool.or(_,A.full(n)),seen),n,1n+n),
    Bool.pick(List<&2,List<&2,Nat>>,Bool.or(Bool.or(_,A.full(n)),seen),xs,A.placed(xs,n,x)),x) == True{} : Bool}
  %Equal.sym(Bool,A.full(n),False{},b) : {DS.any(Bool.pick(Nat,Bool.or(_,seen),n,1n+n),
    Bool.pick(List<&2,List<&2,Nat>>,Bool.or(_,seen),xs,A.placed(xs,n,x)),x) == True{} : Bool}
  held(seen,xs,n,x,{==},order(n,len,P.fits(n,len,room)))

def unchanged(+a: Bool, +b: Bool, +seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +i: Nat, below: Z.Below(i,n),
              ok: {S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(True{}),P.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {S.row_at(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(Bool.or(a,b),seen),xs,A.placed(xs,n,x)),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match a b seen:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: kept(Nat.is_lt(n,S.rows(xs)),xs,n,x,i,below,order(n,S.rows(xs),P.fits(n,S.rows(xs),ok)))
