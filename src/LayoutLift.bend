import Base
import ./Semantics.bend as S
import ./ScheduleOrder.bend as O
import ./SizeTotal.bend as U
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./Signed.bend as Z

def Holds(+a: Bool,+b: Bool) -> Type:
  @ok: {a == True{} : Bool} -> {b == True{} : Bool}

def keep(+a: Bool) -> Holds(a,a):
  ok => ok

def impossible(+a: Bool) -> Holds(False{},a):
  ok => U.impossible({a == True{} : Bool},ok)

def pair(+a: Bool,+b: Bool,+c: Bool,+d: Bool,x: Holds(a,c),y: Holds(b,d)) ->
  Holds(Bool.and(a,b),Bool.and(c,d)):
  +ok => O.both(c,d,x(U.left(a,b,ok)),y(U.right(a,b,ok)))

def select(+k: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,x: Holds(a,c),y: Holds(b,d)) ->
  Holds(Bool.pick(Bool,k,a,b),Bool.pick(Bool,k,c,d)):
  match k:
    case True{}: x
    case False{}: y

def either(+k: Bool,+a: Bool,+b: Bool,x: Holds(a,b)) ->
  Holds(Bool.or(k,a),Bool.or(k,b)):
  match k:
    case True{}: ok => {==}
    case False{}: x

def row(+used: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,x: Holds(a,c),y: Holds(b,d)) ->
  Holds(Bool.and(Bool.pick(Bool,used,a,True{}),b),Bool.and(Bool.pick(Bool,used,c,True{}),d)):
  pair(Bool.pick(Bool,used,a,True{}),b,Bool.pick(Bool,used,c,True{}),d,
    select(used,a,True{},c,True{},x,keep(True{})),y)

def link(+xs: List<&2,List<&2,Nat>>,+i: Nat,+a: Bool,+b: Bool,+c: Bool,+d: Bool,
         x: Holds(a,c),y: Holds(b,d)) -> Holds(A.link(xs,i,a,b),A.link(xs,i,c,d)):
  +used = D.active(S.row_at(xs,i))
  +inside = Nat.is_lt(i,S.rows(xs))
  +f = Bool.and(Bool.pick(Bool,used,a,True{}),b)
  +g = Bool.and(Bool.pick(Bool,used,c,True{}),d)
  select(D.nonnegative(i),Bool.and(inside,f),True{},Bool.and(inside,g),True{},
    pair(inside,f,inside,g,keep(inside),row(used,a,b,c,d,x,y)),keep(True{}))

def key(+i: Nat,+n: Nat,+a: Bool,+b: Bool,x: Holds(a,b)) ->
  Holds(S.layout_key(i,n,a),S.layout_key(i,n,b)):
  +valid = Bool.and(Nat.is_lt(i,n),Bool.not(Z.high(31n,i)))
  either(Cmp.is_lt(Z.compare(i,0n)),Bool.and(valid,a),Bool.and(valid,b),
    pair(valid,a,valid,b,keep(valid),x))

def size(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +at: D.Cursor,+fit: {O.fits(s,t) == True{} : Bool}) ->
  Holds(A.valid(s,xs,ys,at),A.valid(t,xs,ys,at)):
  match s t at:
    case S.Query{+a} S.Query{+b} D.At{+i}:
      +v = S.row_at(ys,i)
      +k = A.start(xs,v)
      %Equal.sym(S.Value,S.layout_head(A.shape(),xs,v),D.index(k),A.index(xs,v)) :
        Holds(S.layout_key(i,S.rows(ys),S.layout(a,A.shape(),xs,ys,_)),
          S.layout_key(i,S.rows(ys),S.layout(b,A.shape(),xs,ys,_)))
      key(i,S.rows(ys),A.valid(a,xs,ys,k),A.valid(b,xs,ys,k),size(a,b,xs,ys,k,fit))
    case S.Query{_} S.Query{_} D.NoFields{}: keep(False{})
    case S.Query{_} S.Query{_} D.Outside{}: keep(False{})
    case S.Visit{+a,+b} S.Visit{+c,+d} D.At{+i}:
      +r = S.row_at(xs,i)
      +k : D.Cursor = D.At{D.wide(r,10n)}
      +j : D.Cursor = D.At{D.wide(r,6n)}
      link(xs,i,A.valid(a,xs,ys,k),A.valid(b,xs,ys,j),A.valid(c,xs,ys,k),A.valid(d,xs,ys,j),
        size(a,c,xs,ys,k,U.left(O.fits(a,c),O.fits(b,d),fit)),
        size(b,d,xs,ys,j,U.right(O.fits(a,c),O.fits(b,d),fit)))
    case S.Visit{_,_} S.Visit{_,_} D.NoFields{}: keep(True{})
    case S.Visit{_,_} S.Visit{_,_} D.Outside{}: keep(False{})
    case S.NoChild{} +u +k: impossible(A.valid(u,xs,ys,k))
    case S.Exhausted{} +u +k: impossible(A.valid(u,xs,ys,k))
    case S.Query{+a} S.NoChild{} +k:
      U.impossible(Holds(A.valid(S.Query{a},xs,ys,k),A.valid(S.NoChild{},xs,ys,k)),fit)
    case S.Query{+a} S.Exhausted{} +k:
      U.impossible(Holds(A.valid(S.Query{a},xs,ys,k),A.valid(S.Exhausted{},xs,ys,k)),fit)
    case S.Query{+a} S.Visit{+c,+d} +k:
      U.impossible(Holds(A.valid(S.Query{a},xs,ys,k),A.valid(S.Visit{c,d},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.NoChild{} +k:
      U.impossible(Holds(A.valid(S.Visit{a,b},xs,ys,k),A.valid(S.NoChild{},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.Exhausted{} +k:
      U.impossible(Holds(A.valid(S.Visit{a,b},xs,ys,k),A.valid(S.Exhausted{},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.Query{+c} +k:
      U.impossible(Holds(A.valid(S.Visit{a,b},xs,ys,k),A.valid(S.Query{c},xs,ys,k)),fit)

def decision(+r: List<&2,Nat>,+a: Bool,+b: Bool,+c: Bool,+d: Bool,x: Holds(a,c),y: Holds(b,d)) ->
  Holds(S.image_row(H.arrays(),r,+k => a,b),S.image_row(H.arrays(),r,+k => c,d)):
  +array = Nat.is_eq(S.cell(r,0n),5n)
  +skip = I.open(S.cell(r,9n),S.cell(r,2n))
  select(array,Bool.or(skip,a),b,Bool.or(skip,c),d,either(skip,a,c,x),y)

def image(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+fit: {O.fits(s,t) == True{} : Bool}) ->
  Holds(H.valid(s,xs,ys,at),H.valid(t,xs,ys,at)):
  match s t at:
    case S.Query{S.Visit{+a,+b}} S.Query{S.Visit{+c,+d}} D.At{+i}:
      +r = S.row_at(ys,i)
      +k : D.Cursor = D.At{S.cell(r,1n)}
      +j = I.head(xs,r)
      +inside = Nat.is_lt(i,S.rows(ys))
      +e = H.valid(a,xs,ys,k)
      +f = H.valid(b,xs,ys,j)
      +g = H.valid(c,xs,ys,k)
      +h = H.valid(d,xs,ys,j)
      %Equal.sym(S.Value,S.layout_head(H.shape(),xs,r),D.index(j),H.index(xs,r)) :
        Holds(Bool.and(inside,S.image_row(H.arrays(),r,+v => e,S.image(b,H.shape(),H.arrays(),xs,ys,_))),
          Bool.and(inside,S.image_row(H.arrays(),r,+v => g,S.image(d,H.shape(),H.arrays(),xs,ys,_))))
      pair(inside,S.image_row(H.arrays(),r,+v => e,f),inside,S.image_row(H.arrays(),r,+v => g,h),
        keep(inside),decision(r,e,f,g,h,
          image(a,c,xs,ys,k,U.left(O.fits(a,c),O.fits(b,d),fit)),
          image(b,d,xs,ys,j,U.right(O.fits(a,c),O.fits(b,d),fit))))
    case S.Query{S.Visit{_,_}} S.Query{S.Visit{_,_}} D.NoFields{}: keep(False{})
    case S.Query{S.Visit{_,_}} S.Query{S.Visit{_,_}} D.Outside{}: keep(False{})
    case S.Query{S.NoChild{}} S.Query{+u} +k: impossible(H.valid(S.Query{u},xs,ys,k))
    case S.Query{S.Exhausted{}} S.Query{+u} +k: impossible(H.valid(S.Query{u},xs,ys,k))
    case S.Query{S.Query{_}} S.Query{+u} +k: impossible(H.valid(S.Query{u},xs,ys,k))
    case S.Query{S.Visit{+a,+b}} S.Query{S.NoChild{}} +k:
      U.impossible(Holds(H.valid(S.Query{S.Visit{a,b}},xs,ys,k),H.valid(S.Query{S.NoChild{}},xs,ys,k)),fit)
    case S.Query{S.Visit{+a,+b}} S.Query{S.Exhausted{}} +k:
      U.impossible(Holds(H.valid(S.Query{S.Visit{a,b}},xs,ys,k),H.valid(S.Query{S.Exhausted{}},xs,ys,k)),fit)
    case S.Query{S.Visit{+a,+b}} S.Query{S.Query{+c}} +k:
      U.impossible(Holds(H.valid(S.Query{S.Visit{a,b}},xs,ys,k),H.valid(S.Query{S.Query{c}},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.Visit{+c,+d} D.At{+i}:
      +r = S.row_at(xs,i)
      +k : D.Cursor = D.At{D.wide(r,10n)}
      +j : D.Cursor = D.At{D.wide(r,6n)}
      link(xs,i,H.valid(a,xs,ys,k),H.valid(b,xs,ys,j),H.valid(c,xs,ys,k),H.valid(d,xs,ys,j),
        image(a,c,xs,ys,k,U.left(O.fits(a,c),O.fits(b,d),fit)),
        image(b,d,xs,ys,j,U.right(O.fits(a,c),O.fits(b,d),fit)))
    case S.Visit{_,_} S.Visit{_,_} D.NoFields{}: keep(True{})
    case S.Visit{_,_} S.Visit{_,_} D.Outside{}: keep(False{})
    case S.NoChild{} +u +k: impossible(H.valid(u,xs,ys,k))
    case S.Exhausted{} +u +k: impossible(H.valid(u,xs,ys,k))
    case S.Query{+a} S.NoChild{} +k:
      U.impossible(Holds(H.valid(S.Query{a},xs,ys,k),H.valid(S.NoChild{},xs,ys,k)),fit)
    case S.Query{+a} S.Exhausted{} +k:
      U.impossible(Holds(H.valid(S.Query{a},xs,ys,k),H.valid(S.Exhausted{},xs,ys,k)),fit)
    case S.Query{+a} S.Visit{+c,+d} +k:
      U.impossible(Holds(H.valid(S.Query{a},xs,ys,k),H.valid(S.Visit{c,d},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.NoChild{} +k:
      U.impossible(Holds(H.valid(S.Visit{a,b},xs,ys,k),H.valid(S.NoChild{},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.Exhausted{} +k:
      U.impossible(Holds(H.valid(S.Visit{a,b},xs,ys,k),H.valid(S.Exhausted{},xs,ys,k)),fit)
    case S.Visit{+a,+b} S.Query{+c} +k:
      U.impossible(Holds(H.valid(S.Visit{a,b},xs,ys,k),H.valid(S.Query{c},xs,ys,k)),fit)
