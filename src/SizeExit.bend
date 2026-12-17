import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./Signed.bend as Z

import ./SizePredicate.bend as Q
import ./SizeFrame.bend as H
import ./SizeDispatch.bend as G

# Each of the four surrounding decision labels must also be left
# after the root block. No stack or local state is reset by this proof.
def leave(n: Nat,f: W.Flow) -> W.Flow:
  match n:
    case 0n: f
    case 1n+n: leave(n,W.leave(f))

def step(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  +x = F.path(W.leave(f))
  +y = F.path(W.leave(g))
  +z = F.path(W.leave(F.path(g)))
  Equal.trans(W.Flow,x,z,y,F.leave(f,F.path(g),ok),Equal.sym(W.Flow,y,z,F.leaving(g)))

def through(+n: Nat,+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(leave(n,f)) == F.path(leave(n,g)) : W.Flow}:
  match n:
    case 0n: ok
    case 1n+n: through(n,W.leave(f),W.leave(g),step(f,g,ok))

def body() -> W.Code:
  A.block(6n,C.fields())

def branch(f: W.Flow) -> L.View:
  L.look(leave(5n,f))

def done(f: W.Flow,m: Nat) -> L.View:
  L.look(G.leave(W.exec(A.after(6n,C.fields()),f,m)))

def chosen(+f: W.Flow,+ls: W.Locals,+q: W.Flow,+m: Nat,
           same: {R.finish(f) == q : W.Flow}) ->
  {branch(W.exec(A.after(7n,body()),W.resume(f,ls),m)) ==
   branch(W.exec(A.after(7n,body()),R.bind(q,ls),m)) : L.View}:
  +t = A.after(7n,body())
  +x = W.resume(f,ls)
  +y = R.bind(q,ls)
  +ok : {F.path(x) == y : W.Flow} =
    (%same : {F.path(x) == R.bind(_,ls) : W.Flow} R.resume(f,ls))
  L.use(leave(5n,W.exec(t,x,m)),leave(5n,W.exec(t,y,m)),branch(W.exec(t,y,m)),
    through(5n,W.exec(t,x,m),W.exec(t,y,m),F.exec(t,x,m,y,ok)),{==})

def keep(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+c: D.Class,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == L.goal(p,i,D.Sized{c,ys}) : L.View}:
  +st = R.state(ys)
  %rec : {L.live(ls,st) == L.LiveSize{_,W.Long{i},W.Long{D.size(c)},st} : L.View}
  %key : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),_,W.Long{D.size(c)},st} : L.View}
  %v : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}

def flag(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+c: D.Class,+m: Nat,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot}) ->
  {branch(W.exec(A.after(7n,body()),R.bind(Q.value(ys,b),ls),m)) ==
   L.goal(p,i,D.Sized{Bool.pick(D.Class,b,D.Class2{},c),ys}) : L.View}:
  match b:
    case True{}:
      keep(W.SetAt{3n,W.Long{2n},ls},ys,p,i,D.Class2{},rec,key,{==})
    case False{}: keep(ls,ys,p,i,c,rec,key,v)

def choice(+inside: Bool,+active: Bool,+valid: Bool,+root: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
           +p: W.Slot,+i: Nat,+c: D.Class,+m: Nat,
           rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot}) ->
  {branch(W.exec(A.after(7n,body()),R.bind(Q.rule(ys,inside,active,valid,root),ls),m)) ==
   L.goal(p,i,Bool.pick(D.Reply,inside,
     Bool.pick(D.Reply,active,Bool.pick(D.Reply,valid,
       D.Sized{Bool.pick(D.Class,root,D.Class2{},c),ys},D.Failed{}),D.Sized{c,ys}),D.Failed{})) : L.View}:
  match inside active valid:
    case False{} _ _: {==}
    case True{} False{} _: keep(ls,ys,p,i,c,rec,key,v)
    case True{} True{} False{}: {==}
    case True{} True{} True{}: flag(root,ls,ys,p,i,c,m,rec,key,v)

def load(k: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,slot: W.Slot,s: W.Stack,m: Nat) -> L.View:
  branch(W.exec(A.after(k,body()),W.push(slot,ls,s,R.state(ys)),m))

def signed(+c: D.Class) -> Bool:
  Cmp.is_le(Z.compare(D.size(c),0n))

def check(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,
          +c: D.Class,+m: Nat,
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot}) ->
  {branch(W.exec(body(),R.start(ls,ys),m)) ==
   Bool.pick(L.View,signed(c),L.live(ls,R.state(ys)),
    branch(W.exec(A.after(7n,body()),W.resume(Q.run(a,xs,ys,i,W.shared(ls),m),ls),m))) : L.View}:
  +p = R.owner(a,xs)
  +end = branch(W.exec(A.after(7n,body()),W.resume(Q.run(a,xs,ys,i,W.shared(ls),m),ls),m))
  +old = L.live(ls,R.state(ys))
  +rhs = Bool.pick(L.View,signed(c),old,end)
  %Equal.sym(W.Slot,W.get(ls,3n),W.Long{D.size(c)},v) :
    {load(1n,ls,ys,_,W.EmptyStack{},m) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(L.View,signed(c),old,load(5n,ls,ys,_,W.EmptyStack{},m)) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(L.View,signed(c),old,load(6n,ls,ys,_,W.Push{p,W.EmptyStack{}},m)) == rhs : L.View}
  {==}

def output(+c: D.Class,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,
           +old: L.View,+yes: L.View,unchanged: {old == L.goal(p,i,D.Sized{c,ys}) : L.View},
           read: {yes == L.goal(p,i,Bool.pick(D.Reply,Nat.is_lt(i,S.rows(ys)),
              Bool.pick(D.Reply,Q.valid(S.row_at(ys,i)),Q.answer(xs,S.row_at(ys,i),ys,c),D.Sized{c,ys}),
              D.Failed{})) : L.View}) ->
  {Bool.pick(L.View,signed(c),old,yes) == L.goal(p,i,D.override(xs,i,D.Sized{c,ys})) : L.View}:
  match c:
    case D.Class0{}: unchanged
    case D.Class1{}: read
    case D.Class2{}: read

def run(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
        +ls: W.Locals,+m: Nat,
        +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
        +v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot},
        length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
        sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {done(R.start(ls,ys),m) == L.goal(R.owner(a,xs),i,D.override(xs,i,D.Sized{c,ys})) : L.View}:
  +p = R.owner(a,xs)
  +out = L.goal(p,i,D.override(xs,i,D.Sized{c,ys}))
  +f = W.exec(body(),R.start(ls,ys),m)
  +t = A.after(7n,body())
  +g = Q.run(a,xs,ys,i,W.shared(ls),m)
  +old = L.live(ls,R.state(ys))
  +yes = branch(W.exec(t,W.resume(g,ls),m))
  +inside = Nat.is_lt(i,S.rows(ys))
  +q = Q.test(xs,ys,i,inside)
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +active = Q.valid(row)
  +valid = Nat.is_lt(d,S.rows(xs))
  +root = D.root(S.row_at(xs,d))
  +observed = branch(W.exec(t,R.bind(q,ls),m))
  %Equal.sym(W.Flow,W.exec(W.End{},W.leave(f),m),W.leave(f),F.end_in(W.leave(f),m,W.scratch())) :
    {L.look(G.leave(_)) == out : L.View}
  %Equal.sym(L.View,branch(f),Bool.pick(L.View,signed(c),old,yes),check(ls,ys,a,xs,i,c,m,rec,key,v)) :
    {_ == out : L.View}
  %Equal.sym(L.View,yes,observed,chosen(g,ls,q,m,Q.simulate(a,xs,ys,i,W.shared(ls),m,length,sign))) :
    {Bool.pick(L.View,signed(c),old,_) == out : L.View}
  output(c,p,i,ys,xs,old,observed,keep(ls,ys,p,i,c,rec,key,v),
    choice(inside,active,valid,root,ls,ys,p,i,c,m,rec,key,v))

def exit(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,+i: Nat,+f: W.Flow,+m: Nat,
         ok: L.Holds(L.goal(R.owner(a,xs),i,r),f),
         length: H.Held(H.Count{},S.rows(R.initial(a)),r),
         sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {done(f,m) == L.goal(R.owner(a,xs),i,D.override(xs,i,r)) : L.View}:
  match r:
    case D.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {done(_,m) == L.SizeStop{} : L.View}
      {==}
    case D.Sized{+c,+ys}:
      (same,rec,key,v) = ok
      +out = L.goal(R.owner(a,xs),i,D.override(xs,i,D.Sized{c,ys}))
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {done(_,m) == out : L.View}
      run(a,xs,ys,i,c,L.frame(f),m,rec,key,v,length,sign)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,+i: Nat,+f: W.Flow,+m: Nat,
             ok: {L.look(f) == L.goal(R.owner(a,xs),i,r) : L.View},
             length: H.Held(H.Count{},S.rows(R.initial(a)),r),
             sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {done(f,m) == L.goal(R.owner(a,xs),i,D.override(xs,i,r)) : L.View}:
  +g = F.path(f)
  +t = A.after(6n,C.fields())
  L.use(leave(4n,W.exec(t,f,m)),leave(4n,W.exec(t,g,m)),L.goal(R.owner(a,xs),i,D.override(xs,i,r)),
    through(4n,W.exec(t,f,m),W.exec(t,g,m),F.through(t,f,m)),
    exit(a,xs,r,i,g,m,L.evidence(f,L.goal(R.owner(a,xs),i,r),ok),length,sign))
