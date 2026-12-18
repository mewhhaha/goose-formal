import Base
import ./ImageCallFrame.bend as A
import ./ImageTypeExpr.bend as E
import ./ImageTypeDispatch.bend as U
import ./SizePlan.bend as P
import ./ImageTypeRule.bend as X
import ./ImageTypeCache.bend as K
import ./SizeClass.bend as D
import ./Semantics.bend as S

import ./ImageCallWrite.bend as Write
import ./SizeBounds.bend as Bounds
import ./MemoRows.bend as Rows
import ./SizeQuery.bend as Query

def read(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +small: {Bounds.small(i) == True{} : Bool}) ->
  {A.read(S.Exact{},ys,i) == Query.encode(X.lookup(ys,i)) : S.Value}:
  +p : S.Policy = S.Exact{}
  +code = Query.encode(X.lookup(ys,i))
  +bound = Nat.is_lt(i,S.rows(ys))
  +v = E.read(p,ys,i)
  %Equal.sym(Bool,bound,True{},inside) :
    {S.choose(Rows.valid(_,Bounds.small(i)),v,S.Fault{}) == code : S.Value}
  %Equal.sym(Bool,Bounds.small(i),True{},small) :
    {S.choose(Rows.valid(True{},_),v,S.Fault{}) == code : S.Value}
  %Equal.sym(S.Value,v,S.within(Bool.and(bound,D.valid_key(p,i)),code),K.read(p,ys,i)) :
    {_ == code : S.Value}
  %Equal.sym(Bool,bound,True{},inside) :
    {S.within(Bool.and(_,D.valid_key(p,i)),code) == code : S.Value}
  %Equal.sym(Bool,D.valid_key(p,i),True{},Bounds.width(i,small)) :
    {S.within(_,code) == code : S.Value}
  {==}

def active(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           small: {Bounds.small(i) == True{} : Bool}) ->
  {X.run(S.Exact{},xs,ys,i) == X.select(ys,X.lookup(ys,i),X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))) : X.Reply}:
  +p : S.Policy = S.Exact{}
  +r = X.select(ys,X.lookup(ys,i),X.miss(xs,ys,i,p,S.row_at(ys,i)))
  +fits = D.valid_key(p,i)
  +a = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),fits),r,X.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),False{},out) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},a) == r : X.Reply}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {Bool.pick(X.Reply,Bool.and(_,fits),r,X.Failed{}) == r : X.Reply}
  %Equal.sym(Bool,fits,True{},Bounds.width(i,small)) :
    {Bool.pick(X.Reply,_,r,X.Failed{}) == r : X.Reply}
  {==}

def dispatch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,search: E.Search(),
             +out: {X.outside(i,ys) == False{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             +small: {Bounds.small(i) == True{} : Bool},ok: U.Search(S.Exact{},xs,ys,i,search)) ->
  {A.select(i,P.input(xs,ys),A.read(S.Exact{},ys,i),E.kind(ys,i),E.array(ys,i),D.result(S.Exact{},xs,ys,i),search) ==
   X.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  +size = D.result(p,xs,ys,i)
  +k = S.word(U.key(ys,i))
  +v = S.bit(U.open(S.row_at(ys,i)))
  +h = X.lookup(ys,i)
  +r = P.input(xs,ys)
  +target = X.result(p,xs,ys,i)
  %Equal.sym(S.Value,A.read(p,ys,i),Query.encode(h),read(ys,i,inside,small)) :
    {A.select(i,r,_,E.kind(ys,i),E.array(ys,i),size,search) == target : S.Value}
  %Equal.sym(S.Value,E.kind(ys,i),k,U.kind(ys,i,out,inside)) :
    {A.select(i,r,Query.encode(h),_,E.array(ys,i),size,search) == target : S.Value}
  %Equal.sym(S.Value,E.array(ys,i),v,U.array(ys,i,inside)) :
    {A.select(i,r,Query.encode(h),k,_,size,search) == target : S.Value}
  %Equal.sym(X.Reply,X.run(p,xs,ys,i),X.select(ys,h,X.miss(xs,ys,i,p,S.row_at(ys,i))),active(xs,ys,i,out,inside,small)) :
    {A.select(i,r,Query.encode(h),k,v,size,search) == X.value(xs,_) : S.Value}
  Write.hit(xs,ys,i,h,search,small,ok(out,inside))
