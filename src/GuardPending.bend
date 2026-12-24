import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./ImageRule.bend as I
import ./CodeJoin.bend as J
import ./GuardIteration.bend as B
import ./GuardRule.bend as G
import ./GuardCommit.bend as N
import ./GuardDeclare.bend as A
import ./GuardQualify.bend as Q

# Pair the actual live table with the exact update the final setter
# must perform. A trap has no update, even after a successful child.
def Pending(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,v: L.View,out: X.Reply) -> Type:
  (&r:X.Reply -> ({v == N.goal(R.owner(a,xs),i,r) : L.View} &
    N.length(a,r) & {N.commit(i,r) == out : X.Reply}))

def view(code: W.Code,f: W.Flow,m: Nat,n: Nat) -> L.View:
  L.look(W.leave(W.limited(code,f,m,n)))

def result(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +v: L.View,+out: Maybe<&2,Bool>,
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           done: {v == N.goal(R.owner(a,xs),i,G.answer(ys,out)) : L.View}) ->
  Pending(a,xs,i,v,G.write(ys,i,out)):
  match out:
    case None{}: (X.Failed{},done,Unit{},{==})
    case Some{b}: (X.Flagged{b,ys},done,count,{==})

def stop(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+code: W.Code,+m: Nat) ->
  Pending(a,xs,i,view(code,W.Trap{},m,1n+S.rows(xs)),X.Failed{}):
  %J.stop_at(code,m,1n+S.rows(xs)) : Pending(a,xs,i,L.look(W.leave(_)),X.Failed{})
  (X.Failed{},{==},Unit{},{==})

def skip(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +ls: W.Locals,+code: W.Code,+m: Nat,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         zero: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
         count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Pending(a,xs,i,view(code,Q.jump(ls,ys),m,1n+S.rows(xs)),G.write(ys,i,Some{False{}})):
  +v = L.live(ls,R.state(ys))
  %J.jump_at(code,m,0n,ls,R.state(ys),1n+S.rows(xs)) :
    Pending(a,xs,i,L.look(W.leave(_)),G.write(ys,i,Some{False{}}))
  (X.Flagged{False{},ys},
    (%owner : {v == L.LiveSize{_,W.Long{i},W.Flag{False{}},R.state(ys)} : L.View}
     %key : {v == L.LiveSize{W.get(ls,0n),_,W.Flag{False{}},R.state(ys)} : L.View}
     %zero : {v == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,R.state(ys)} : L.View}
     {==}),count,{==})

def declared(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ls: W.Locals,+code: W.Code,+m: Nat,+j: Nat,+valid: Bool,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,code)) ->
  Pending(a,xs,i,view(code,Bool.pick(W.Flow,valid,R.start(A.initial(ls,A.declaration(ys,i),j),ys),W.Trap{}),
    m,1n+S.rows(xs)),G.write(ys,i,I.pick(valid,G.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),None{}))):
  match valid:
    case False{}: stop(a,xs,i,code,m)
    case True{}:
      +t = A.initial(ls,A.declaration(ys,i),j)
      +out = G.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{})
      result(a,xs,ys,i,view(code,R.start(t,ys),m,1n+S.rows(xs)),out,count,
        scan(ys,j,t,owner,key,{==},{==},{==},{==},{==},count))

def enter(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ls: W.Locals,+code: W.Code,+m: Nat,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,code)) ->
  Pending(a,xs,i,view(code,A.target(xs,ys,ls,A.declaration(ys,i)),m,1n+S.rows(xs)),G.write(ys,i,G.scan(xs,ys,i))):
  +d = A.declaration(ys,i)
  +j = A.first(xs,d)
  +valid = Nat.is_lt(d,S.rows(xs))
  +out = I.pick(valid,G.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),None{})
  +v = view(code,A.target(xs,ys,ls,d),m,1n+S.rows(xs))
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),count) :
    Pending(a,xs,i,v,G.write(ys,i,I.pick(Nat.is_lt(i,_),out,None{})))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(R.initial(a))),True{},inside) :
    Pending(a,xs,i,v,G.write(ys,i,I.pick(_,out,None{})))
  declared(a,xs,ys,i,ls,code,m,j,valid,owner,key,count,scan)

def after(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+code: W.Code,+m: Nat,+r: D.Reply,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          zero: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          count: H.Held(H.Count{},S.rows(R.initial(a)),r),scan: B.Goal(a,xs,i,m,code)) ->
  Pending(a,xs,i,view(code,Q.next(R.owner(a,xs),xs,i,ls,r),m,1n+S.rows(xs)),G.after(xs,i,r)):
  match r:
    case D.Failed{}: stop(a,xs,i,code,m)
    case D.Sized{D.Class0{},ys}: skip(a,xs,ys,i,ls,code,m,owner,key,zero,count)
    case D.Sized{D.Class2{},ys}: skip(a,xs,ys,i,ls,code,m,owner,key,zero,count)
    case D.Sized{D.Class1{},ys}: enter(a,xs,ys,i,A.tables(R.owner(a,xs),ls),code,m,owner,key,inside,count,scan)

def route(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+code: W.Code,+m: Nat,+r: D.Reply,+kind: Bool,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          zero: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},count: H.Held(H.Count{},S.rows(R.initial(a)),r),scan: B.Goal(a,xs,i,m,code)) ->
  Pending(a,xs,i,view(code,Q.route(R.owner(a,xs),xs,ys,i,ls,r,kind),m,1n+S.rows(xs)),
    Bool.pick(X.Reply,kind,G.after(xs,i,r),G.write(ys,i,Some{False{}}))):
  match kind:
    case False{}: skip(a,xs,ys,i,ls,code,m,owner,key,zero,length)
    case True{}: after(a,xs,i,ls,code,m,r,owner,key,zero,inside,count,scan)
