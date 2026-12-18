import Base
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./SizeGuarded.bend as G
import ./ScheduleOrder.bend as O
import ./SizeFresh.bend as V
import ./FreshStore.bend as K
import ./ClassInvariant.bend as H
import ./ClassQuery.bend as Q

# A child can populate an arbitrary number of cache entries. Use
# its preserved invariant for the next field, transporting both the
# next cursor's admission proof and the uncached result.
def next(+sub: S.Schedule, +rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +k: Nat, +row: List<&2,Nat>, +a: D.Class, +r: D.Reply,
         +done: {U.answer(sub,xs,ys,D.At{k},D.Class0{}) == r : D.Reply},
         child: H.Correct(xs,V.eval(sub,xs,ys,D.At{k},D.Class0{}),r),
         tail: H.Goal(False{},rest,xs), budget: G.Covers(rest,xs,ys),
         ok: U.safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  H.Correct(xs,V.eval(rest,xs,ys,D.At{D.wide(row,6n)},D.maximum(a,V.eval(sub,xs,ys,D.At{k},D.Class0{}))),
    G.onward(False{},rest,xs,row,D.join(a,r))):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+zs}:
      (eq,valid) = child
      +op : A.Change = A.Run{sub,S.Exact{},D.At{k},D.Class0{}}
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +b = D.maximum(a,c)
      +out = U.answer(rest,xs,zs,j,b)
      safe = A.after(rest,op,xs,ys,zs,c,j,done,ok)
      more : G.Covers(rest,xs,zs) =
        %Equal.sym(S.Schedule,G.root(xs,zs),G.root(xs,ys),K.plan(op,xs,ys,zs,c,done)) :
          {O.within(rest,_) == True{} : Bool} budget
      %eq : H.Correct(xs,V.eval(rest,xs,ys,j,D.maximum(a,_)),out)
      %K.stable(rest,op,xs,ys,zs,c,done)(j,b) : H.Correct(xs,_,out)
        tail(zs,j,b,valid,more,{==},safe)

def advance(+sub: S.Schedule, +rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +row: List<&2,Nat>, +a: D.Class, active: Bool) -> D.Class:
  +b = D.maximum(a,V.eval(sub,xs,ys,D.At{D.wide(row,10n)},D.Class0{}))
  V.eval(rest,xs,ys,D.At{D.wide(row,6n)},Bool.pick(D.Class,active,b,a))

def step(+sub: S.Schedule, +rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>, +a: D.Class, +active: Bool, child: H.Goal(True{},sub,xs), tail: H.Goal(False{},rest,xs),
         valid: H.Valid(xs,ys), +budget: G.Covers(S.Visit{sub,rest},xs,ys),
         check: {Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         ok: U.safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  H.Correct(xs,advance(sub,rest,xs,ys,row,a,active),
    G.onward(False{},rest,xs,row,G.change(False{},sub,xs,ys,row,a,active))):
  match active:
    case True{}:
      +full = G.root(xs,ys)
      +fit = O.fits(sub,full)
      +l = O.within(sub,full)
      +r = O.within(rest,full)
      +more = U.right(fit,Bool.and(l,r),budget)
      +k = D.wide(row,10n)
      proof = child(ys,D.At{k},D.Class0{},valid,U.left(l,r,more),U.left(fit,Bool.and(l,r),budget),check)
      next(sub,rest,xs,ys,k,row,a,U.answer(sub,xs,ys,D.At{k},D.Class0{}),{==},proof,tail,U.right(l,r,more),ok)
    case False{}:
      +full = G.root(xs,ys)
      +fit = O.fits(sub,full)
      +l = O.within(sub,full)
      +r = O.within(rest,full)
      more = U.right(fit,Bool.and(l,r),budget)
      tail(ys,D.At{D.wide(row,6n)},a,valid,U.right(l,r,more),{==},ok)

def loop(+sub: S.Schedule, +rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat, +a: D.Class, +sign: Bool, child: H.Goal(True{},sub,xs), tail: H.Goal(False{},rest,xs),
         valid: H.Valid(xs,ys), +budget: G.Covers(S.Visit{sub,rest},xs,ys),
         +ok: {Bool.pick(Bool,sign,Bool.and(Nat.is_lt(i,S.rows(xs)),
             Bool.and(Bool.pick(Bool,D.active(S.row_at(xs,i)),
               A.valid(sub,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)}),True{}),
               A.valid(rest,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)}))),True{}) == True{} : Bool}) ->
  H.Correct(xs,Bool.pick(D.Class,sign,advance(sub,rest,xs,ys,S.row_at(xs,i),a,D.active(S.row_at(xs,i))),a),
    G.loop(False{},sub,rest,xs,ys,i,a,sign)):
  match sign:
    case False{}: ({==},valid)
    case True{}:
      +row = S.row_at(xs,i)
      +active = D.active(row)
      +k = D.wide(row,10n)
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +l = Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{k}),True{})
      +r = A.valid(rest,xs,ys,j)
      +inside = Nat.is_lt(i,S.rows(xs))
      +both = U.right(inside,Bool.and(l,r),ok)
      +out = G.onward(False{},rest,xs,row,G.change(False{},sub,xs,ys,row,a,active))
      Q.check(xs,advance(sub,rest,xs,ys,row,a,active),out,inside,
        step(sub,rest,xs,ys,row,a,active,child,tail,valid,budget,U.left(l,r,both),U.right(l,r,both)))

def visit(+sub: S.Schedule, +rest: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor, +a: D.Class, child: H.Goal(True{},sub,xs), tail: H.Goal(False{},rest,xs),
         valid: H.Valid(xs,ys), +budget: G.Covers(S.Visit{sub,rest},xs,ys),
          ok: U.safe(S.Visit{sub,rest},xs,ys,at)) ->
  H.Correct(xs,V.eval(S.Visit{sub,rest},xs,ys,at,a),U.answer(S.Visit{sub,rest},xs,ys,at,a)):
  match at:
    case D.NoFields{}: ({==},valid)
    case D.Outside{}: Unit{}
    case D.At{+i}: loop(sub,rest,xs,ys,i,a,D.nonnegative(i),child,tail,valid,budget,ok)
