import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./SizeBounds.bend as B
import ./ScheduleOrder.bend as O
import ./SizeFresh.bend as V

# A recursive query receives less fuel than the top-level check of
# the same cache entry. At a permitted cursor that difference cannot
# change the fresh class. No test of a cache key occurs here.
def Same(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Type:
  @+at:D.Cursor -> @+a:D.Class -> @ok:U.safe(s,xs,ys,at) ->
  {V.eval(s,xs,ys,at,a) == V.eval(t,xs,ys,at,a) : D.Class}

def route(s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, k: D.Decision) -> D.Class:
  V.decide(xs,S.row_at(ys,i),k,+j => +a => V.eval(s,xs,ys,j,a))

def choice(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: D.Decision, ih: Same(s,t,xs,ys),
           ready: B.Ready(s,xs,ys,i), used: B.Uses(A.start(xs,S.row_at(ys,i)),k)) ->
  {route(s,xs,ys,i,k) == route(t,xs,ys,i,k) : D.Class}:
  match k:
    case D.Direct{_}: {==}
    case D.Fields{+j,+a}:
      %ih(j,a,B.permitted(s,xs,ys,i,j,ready,used)) :
        {V.promote(xs,S.row_at(ys,i),V.eval(s,xs,ys,j,a)) == V.promote(xs,S.row_at(ys,i),_) : D.Class}
        {==}

def run(s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, neg: Bool) -> D.Class:
  Bool.pick(D.Class,neg,D.Class0{},route(s,xs,ys,i,D.choose(xs,S.row_at(ys,i))))

def query(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +neg: Bool, ih: Same(s,t,xs,ys),
          sign: {Cmp.is_lt(Z.compare(i,0n)) == neg : Bool}, ok: U.safe(S.Query{s},xs,ys,D.At{i})) ->
  {run(s,xs,ys,i,neg) == run(t,xs,ys,i,neg) : D.Class}:
  match neg:
    case True{}: {==}
    case False{}:
      +row = S.row_at(ys,i)
      choice(s,t,xs,ys,i,D.choose(xs,row),ih,B.ready(s,xs,ys,i,sign,ok),B.chosen(xs,row))

def top(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: D.Cursor, +a: D.Class,
        ih: Same(s,t,xs,ys), ok: U.safe(S.Query{s},xs,ys,at)) ->
  {V.eval(S.Query{s},xs,ys,at,a) == V.eval(S.Query{t},xs,ys,at,a) : D.Class}:
  match at:
    case D.At{+i}: query(s,t,xs,ys,i,Cmp.is_lt(Z.compare(i,0n)),ih,{==},ok)
    case D.NoFields{}: {==}
    case D.Outside{}: {==}

def advance(+sub: S.Schedule, rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +a: D.Class, use: Bool) -> D.Class:
  +child = V.eval(sub,xs,ys,D.At{D.wide(row,10n)},D.Class0{})
  V.eval(rest,xs,ys,D.At{D.wide(row,6n)},Bool.pick(D.Class,use,D.maximum(a,child),a))

def step(+s: S.Schedule, +r: S.Schedule, +t: S.Schedule, +q: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
         +a: D.Class, +use: Bool, child: Same(s,t,xs,ys), tail: Same(r,q,xs,ys),
         ok: {Bool.pick(Bool,use,A.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         more: U.safe(r,xs,ys,D.At{D.wide(row,6n)})) ->
  {advance(s,r,xs,ys,row,a,use) == advance(t,q,xs,ys,row,a,use) : D.Class}:
  match use:
    case False{}: tail(D.At{D.wide(row,6n)},a,more)
    case True{}:
      +i : D.Cursor = D.At{D.wide(row,10n)}
      +j : D.Cursor = D.At{D.wide(row,6n)}
      %child(i,D.Class0{},ok) :
        {advance(s,r,xs,ys,row,a,True{}) == V.eval(q,xs,ys,j,D.maximum(a,_)) : D.Class}
        tail(j,D.maximum(a,V.eval(s,xs,ys,i,D.Class0{})),more)

def loop(+s: S.Schedule, +r: S.Schedule, +t: S.Schedule, +q: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +a: D.Class,
         +sign: Bool, child: Same(s,t,xs,ys), tail: Same(r,q,xs,ys),
         ok: {Bool.pick(Bool,sign,Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(
           Bool.pick(Bool,D.active(S.row_at(xs,i)),A.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)}),True{}),
           A.valid(r,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)}))),True{}) == True{} : Bool}) ->
  {Bool.pick(D.Class,sign,advance(s,r,xs,ys,S.row_at(xs,i),a,D.active(S.row_at(xs,i))),a) ==
   Bool.pick(D.Class,sign,advance(t,q,xs,ys,S.row_at(xs,i),a,D.active(S.row_at(xs,i))),a) : D.Class}:
  match sign:
    case False{}: {==}
    case True{}:
      +row = S.row_at(xs,i)
      +use = D.active(row)
      +x = Bool.pick(Bool,use,A.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{})
      +y = A.valid(r,xs,ys,D.At{D.wide(row,6n)})
      +both = U.right(Nat.is_lt(i,S.rows(xs)),Bool.and(x,y),ok)
      step(s,r,t,q,xs,ys,row,a,use,child,tail,U.left(x,y,both),U.right(x,y,both))

def visit(+s: S.Schedule, +r: S.Schedule, +t: S.Schedule, +q: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: D.Cursor, +a: D.Class,
          child: Same(s,t,xs,ys), tail: Same(r,q,xs,ys), ok: U.safe(S.Visit{s,r},xs,ys,at)) ->
  {V.eval(S.Visit{s,r},xs,ys,at,a) == V.eval(S.Visit{t,q},xs,ys,at,a) : D.Class}:
  match at:
    case D.At{+i}: loop(s,r,t,q,xs,ys,i,a,D.nonnegative(i),child,tail,ok)
    case D.NoFields{}: {==}
    case D.Outside{}: {==}

def same(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +fit: {O.fits(s,t) == True{} : Bool}) ->
  Same(s,t,xs,ys):
  match s t:
    case S.NoChild{} +u: +at => +a => ok =>
      U.impossible({V.eval(S.NoChild{},xs,ys,at,a) == V.eval(u,xs,ys,at,a) : D.Class},ok)
    case S.Exhausted{} +u: +at => +a => ok =>
      U.impossible({V.eval(S.Exhausted{},xs,ys,at,a) == V.eval(u,xs,ys,at,a) : D.Class},ok)
    case S.Query{+f} S.Query{+g}: +at => +a => ok =>
      top(f,g,xs,ys,at,a,same(f,g,xs,ys,fit),ok)
    case S.Visit{+x,+y} S.Visit{+v,+w}: +at => +a => ok =>
      visit(x,y,v,w,xs,ys,at,a,
        same(x,v,xs,ys,U.left(O.fits(x,v),O.fits(y,w),fit)),
        same(y,w,xs,ys,U.right(O.fits(x,v),O.fits(y,w),fit)),ok)
    case S.Query{f} S.NoChild{}: U.impossible(Same(S.Query{f},S.NoChild{},xs,ys),fit)
    case S.Query{f} S.Exhausted{}: U.impossible(Same(S.Query{f},S.Exhausted{},xs,ys),fit)
    case S.Query{f} S.Visit{v,w}: U.impossible(Same(S.Query{f},S.Visit{v,w},xs,ys),fit)
    case S.Visit{x,y} S.NoChild{}: U.impossible(Same(S.Visit{x,y},S.NoChild{},xs,ys),fit)
    case S.Visit{x,y} S.Exhausted{}: U.impossible(Same(S.Visit{x,y},S.Exhausted{},xs,ys),fit)
    case S.Visit{x,y} S.Query{g}: U.impossible(Same(S.Visit{x,y},S.Query{g},xs,ys),fit)
