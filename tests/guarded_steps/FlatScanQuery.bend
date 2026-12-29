import Base
import ./CodeJoin.bend as J
import ./FlatScanEntry.bend as E
import ./FlatScanKind.bend as B
import ./GuardClassify.bend as H
import ./GuardQualify.bend as G
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as L
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# The size-class arm is the same linked query used by the self-image
# caller. It uses both original table lengths to schedule its recursion.
def shape(+a: R.ABI,+xs: K.Rows(),+child: W.Code) ->
  {B.size(E.link(xs,R.initial(a),child)) == C.check(H.size(a,xs)) : W.Code}:
  {==}

def exact(+depth: Nat,+links: Nat) ->
  {Q.quote(C.check(C.size(depth,links))) == C.check(C.size(depth,links)) : W.Code}:
  %Equal.sym(W.Code,Q.quote(C.size(depth,links)),C.size(depth,links),C.linked_fixed(depth,links)) :
    {C.check(_) == C.check(C.size(depth,links)) : W.Code}
  {==}

def length(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+c: D.Class,
           result: {H.answer(xs,ys,i,m) == D.Sized{c,zs} : D.Reply}) ->
  {S.rows(zs) == S.rows(ys) : Nat}:
  %result : L.Held(L.Count{},S.rows(ys),_)
  H.frame(xs,ys,i,m)

def measure(+a: R.ABI,+xs: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+query: W.Code,
            checked: {query == C.check(H.size(a,xs)) : W.Code},
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.limited(query,R.start(ls,R.initial(a)),m,n)) ==
   G.grade(ls,H.answer(xs,R.initial(a),i,m)) : W.Flow}:
  +ys = R.initial(a)
  +check = C.check(H.size(a,xs))
  +entry = R.start(ls,ys)
  +out = G.grade(ls,H.answer(xs,ys,i,m))
  %Equal.sym(W.Code,query,check,checked) :
    {F.path(W.limited(_,entry,m,n)) == out : W.Flow}
  %Equal.sym(W.Flow,W.limited(check,entry,m,n),W.exec(check,entry,m),
      Q.same(check,entry,m,n,exact(1n+S.rows(ys),1n+S.rows(xs)))) : {F.path(_) == out : W.Flow}
  H.classify(a,xs,ys,i,ls,m,owner,key,{==})

# Leaving the conditional restores the Boolean and the table returned
# by the child. Class zero and class two jump past the entire scan.
def no(+ls: W.Locals,+zs: K.Rows(),+c: D.Class,+f: W.Flow,+r: D.Reply,
       call: {F.path(f) == G.grade(ls,r) : W.Flow},
       result: {r == D.Sized{c,zs} : D.Reply},
       negative: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {F.path(W.leave(f)) == B.bit(ls,zs,False{}) : W.Flow}:
  %negative : {F.path(W.leave(f)) == B.bit(ls,zs,_) : W.Flow}
  %result : {F.path(W.leave(f)) == G.grade(ls,_) : W.Flow}
  G.outcome(ls,r,f,call)

def jump(+query: W.Code,+scan: W.Code,+ls: W.Locals,+ys: K.Rows(),+zs: K.Rows(),+m: Nat,+n: Nat,
         call: {F.path(W.leave(W.limited(query,R.start(ls,ys),m,n))) == B.bit(ls,zs,False{}) : W.Flow}) ->
  {F.path(W.limited(B.branch(query,scan),B.bit(ls,ys,True{}),m,n)) == W.Jump{0n,ls,R.state(zs)} : W.Flow}:
  +f = W.leave(W.limited(query,R.start(ls,ys),m,n))
  +t = B.drop(scan)
  +g = B.bit(ls,zs,False{})
  Equal.trans(W.Flow,F.path(W.limited(t,f,m,n)),F.path(W.limited(t,g,m,n)),W.Jump{0n,ls,R.state(zs)},
    F.exec_at(t,f,m,n,g,call),B.rejected(scan,ls,zs,m,n))

# Class one selects the actual field code. Keep the updated rows and
# the unmodified local frame from the size guard, with no stack result.
def accept(+scan: W.Code,+ls: W.Locals,+zs: K.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(B.drop(scan),B.bit(ls,zs,True{}),m,n)) ==
   F.path(W.limited(scan,R.start(ls,zs),m,n)) : W.Flow}:
  +j : W.Flow = W.Jump{0n,ls,R.state(zs)}
  +f : W.Flow = W.Fork{False{},j,R.start(ls,zs)}
  F.exec_at(scan,f,m,n,R.start(ls,zs),{==})

def enter(+query: W.Code,+scan: W.Code,+ls: W.Locals,+ys: K.Rows(),+zs: K.Rows(),+m: Nat,+n: Nat,
          +r: D.Reply,call: {F.path(W.limited(query,R.start(ls,ys),m,n)) == G.grade(ls,r) : W.Flow},
          result: {r == D.Sized{D.Class1{},zs} : D.Reply}) ->
  {F.path(W.limited(B.branch(query,scan),B.bit(ls,ys,True{}),m,n)) ==
   F.path(W.limited(scan,R.start(ls,zs),m,n)) : W.Flow}:
  +h = W.limited(query,R.start(ls,ys),m,n)
  +t = B.drop(scan)
  +f = W.leave(h)
  +out = F.path(W.limited(scan,R.start(ls,zs),m,n))
  %Equal.sym(W.Flow,F.path(W.limited(t,f,m,n)),F.path(W.limited(t,G.grade(ls,r),m,n)),
      F.exec_at(t,f,m,n,G.grade(ls,r),G.outcome(ls,r,h,call))) : {_ == out : W.Flow}
  %Equal.sym(D.Reply,r,D.Sized{D.Class1{},zs},result) : {F.path(W.limited(t,G.grade(ls,_),m,n)) == out : W.Flow}
  accept(scan,ls,zs,m,n)

# Both branches of the guard see the selected caller's locals. The
# continuation must account for the full size reply including its rows.
def Guard(+a: R.ABI,+xs: K.Rows(),body: W.Code,+query: W.Code,scan: W.Code) -> Type:
  {body == J.emit(J.prefix(B.code()),B.branch(query,scan)) : W.Code} &
  {query == C.check(H.size(a,xs)) : W.Code}

def select(+a: R.ABI,+xs: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
           +body: W.Code,+query: W.Code,+scan: W.Code,+out: W.Flow,
           guard: Guard(a,xs,body,query,scan),
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           eight: {B.kind(R.initial(a),i) == True{} : Bool},
           done: @answer: {F.path(W.limited(query,R.start(B.ready(R.owner(a,xs),ls),R.initial(a)),m,n)) ==
             G.grade(B.ready(R.owner(a,xs),ls),H.answer(xs,R.initial(a),i,m)) : W.Flow} ->
             {F.path(W.limited(B.branch(query,scan),B.bit(B.ready(R.owner(a,xs),ls),R.initial(a),True{}),m,n)) ==
              out : W.Flow}) ->
  {F.path(W.limited(body,R.start(ls,R.initial(a)),m,n)) == out : W.Flow}:
  (same,checked) = guard
  +t = B.ready(R.owner(a,xs),ls)
  +ys = R.initial(a)
  B.selected(body,query,scan,t,ys,out,m,n,R.start(ls,ys),True{},same,
    B.load(a,xs,ys,i,ls,m,n,True{},rec,key,inside,eight),
    done(measure(a,xs,i,t,m,n,query,checked,rec,key)))
