import Base
import ./LayoutSchedule.bend as J
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A

def Good(r: D.Reply) -> Type:
  match r:
    case D.Failed{}: Empty
    case D.Sized{_,_}: Unit

def safe(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {A.valid(s,xs,ys,at) == True{} : Bool}

def answer(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor,a: D.Class) -> D.Reply:
  D.run(s,S.Exact{},xs,ys,at,a)

def Total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+a: D.Class ->
  @ok: safe(s,xs,ys,at) -> Good(answer(s,xs,ys,at,a))

def impossible(-T: Type,fail: {False{} == True{} : Bool}) -> T:
  J.absurd(T,J.impossible(fail))

def inside(+xs: List<&2,List<&2,Nat>>,+i: Nat,+sub: D.Reply,+out: D.Reply,
           ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, run: Good(sub)) ->
  Good(Bool.pick(D.Reply,Nat.is_lt(i,S.rows(xs)),sub,out)):
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) : Good(Bool.pick(D.Reply,_,sub,out))
  run

# A child may replace the rows. Prove the rest of the original path
# remains admissible in the resulting table before following next.
def next(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +k: Nat,+row: List<&2,Nat>,+a: D.Class,+r: D.Reply,
         +done: {answer(sub,xs,ys,D.At{k},D.Class0{}) == r : D.Reply},
         child: Good(r),tail: Total(rest,xs),ok: safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  Good(D.onward(D.join(a,r),row,+zs => +j => +b => answer(rest,xs,zs,j,b))):
  match r:
    case D.Failed{}: match child:
    case D.Sized{+c,+zs}:
      +op : A.Change = A.Run{sub,S.Exact{},D.At{k},D.Class0{}}
      +j : D.Cursor = D.At{D.wide(row,6n)}
      tail(zs,j,D.maximum(a,c),A.after(rest,op,xs,ys,zs,c,j,done,ok))

def step(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>,+a: D.Class,+active: Bool,child: Total(sub,xs),tail: Total(rest,xs),
         check: {Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         ok: safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  Good(D.onward(Bool.pick(D.Reply,active,
    D.join(a,answer(sub,xs,ys,D.At{D.wide(row,10n)},D.Class0{})),D.Sized{a,ys}),
    row,+zs => +j => +b => answer(rest,xs,zs,j,b))):
  match active:
    case True{}:
      +k = D.wide(row,10n)
      next(sub,rest,xs,ys,k,row,a,answer(sub,xs,ys,D.At{k},D.Class0{}),{==},
        child(ys,D.At{k},D.Class0{},check),tail,ok)
    case False{}:
      tail(ys,D.At{D.wide(row,6n)},a,ok)

def left(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},ok)

def right(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: impossible({b == True{} : Bool},ok)

def loop(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+a: D.Class,+sign: Bool,child: Total(sub,xs),tail: Total(rest,xs),
         +ok: {Bool.pick(Bool,sign,Bool.and(Nat.is_lt(i,S.rows(xs)),
           Bool.and(Bool.pick(Bool,D.active(S.row_at(xs,i)),
             A.valid(sub,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)}),True{}),
             A.valid(rest,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)}))),True{}) == True{} : Bool}) ->
  Good(Bool.pick(D.Reply,sign,
    Bool.pick(D.Reply,Nat.is_lt(i,S.rows(xs)),D.onward(
      Bool.pick(D.Reply,D.active(S.row_at(xs,i)),D.join(a,answer(sub,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)},D.Class0{})),
        D.Sized{a,ys}),S.row_at(xs,i),+zs => +j => +b => answer(rest,xs,zs,j,b)),
      D.Failed{}),D.Sized{a,ys})):
  match sign:
    case False{}: Unit{}
    case True{}:
      +row = S.row_at(xs,i)
      +active = D.active(row)
      +k = D.wide(row,10n)
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +l = Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{k}),True{})
      +r0 = A.valid(rest,xs,ys,j)
      +bound = left(Nat.is_lt(i,S.rows(xs)),Bool.and(l,r0),ok)
      +both = right(Nat.is_lt(i,S.rows(xs)),Bool.and(l,r0),ok)
      +check = left(l,r0,both)
      +follow = right(l,r0,both)
      +selected = Bool.pick(D.Reply,active,D.join(a,answer(sub,xs,ys,D.At{k},D.Class0{})),D.Sized{a,ys})
      +r = D.onward(selected,row,+zs => +at => +b => answer(rest,xs,zs,at,b))
      inside(xs,i,r,D.Failed{},bound,step(sub,rest,xs,ys,row,a,active,child,tail,check,follow))

def visit(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,child: Total(sub,xs),tail: Total(rest,xs),
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,ok: safe(S.Visit{sub,rest},xs,ys,at)) ->
  Good(answer(S.Visit{sub,rest},xs,ys,at,a)):
  match at:
    case D.NoFields{}: Unit{}
    case D.Outside{}: J.impossible(ok)
    case D.At{+i}: loop(sub,rest,xs,ys,i,a,D.nonnegative(i),child,tail,ok)
