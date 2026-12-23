import Base
import ./CodeSplit.bend as A
import ./ImageTypeChild.bend as Child
import ./ImageTypeRule.bend as X
import ./LayoutChildren.bend as Q
import ./MemoFlag.bend as N
import ./PrefixCode.bend as C
import ./PrefixLoop.bend as U
import ./PrefixOpen.bend as O
import ./PrefixRule.bend as P
import ./PrefixStart.bend as B
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as Frame
import ./SizeLive.bend as L
import ./SizePredicate.bend as Root
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

# The two queries before the scan: the size class of the type itself and
# the test that its declaration is a root.
def opens(+ops: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  F.path(W.exec(O.code(ops),R.start(ls,ys),m))

def skip(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,ls,R.state(ys)}

def classed(+ops: W.Code,+ls: W.Locals,+m: Nat,r: D.Reply) -> W.Flow:
  match r:
    case D.Failed{}: W.Trap{}
    case D.Sized{D.Class2{},ys}: F.path(W.exec(A.after(3n,C.rooted(ops)),R.start(ls,ys),m))
    case D.Sized{_,ys}: skip(ls,ys)

def class(+ops: W.Code,+ls: W.Locals,+m: Nat,+r: D.Reply) ->
  {F.path(W.exec(C.rooted(ops),R.bind(R.end(r),ls),m)) == classed(ops,ls,m,r) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: {==}
    case D.Sized{D.Class1{},ys}: {==}
    case D.Sized{D.Class2{},ys}: {==}

def ruled(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,inside: Bool,active: Bool,valid: Bool,root: Bool,+f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,inside,Bool.pick(W.Flow,active,
    Bool.pick(W.Flow,valid,Bool.pick(W.Flow,root,skip(ls,ys),f),W.Trap{}),f),W.Trap{})

def rule(+ops: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+inside: Bool,+active: Bool,+valid: Bool,+root: Bool) ->
  {F.path(W.exec(A.after(6n,C.rooted(ops)),R.bind(Root.rule(ys,inside,active,valid,root),ls),m)) ==
    ruled(ls,ys,inside,active,valid,root,opens(ops,ls,ys,m)) : W.Flow}:
  match inside active valid root:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} True{}: {==}
    case True{} True{} True{} False{}: {==}

def root_call(+ops: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
              count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
              rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.exec(A.after(3n,C.rooted(ops)),R.start(ls,ys),m)) ==
    ruled(ls,ys,Nat.is_lt(i,S.rows(ys)),Root.valid(S.row_at(ys,i)),Nat.is_lt(O.declaration(ys,i),S.rows(xs)),
      D.root(S.row_at(xs,O.declaration(ys,i))),opens(ops,ls,ys,m)) : W.Flow}:
  +tail = A.after(6n,C.rooted(ops))
  +call = Root.run(a,xs,ys,i,W.shared(ls),m)
  +inside = Nat.is_lt(i,S.rows(ys))
  +active = Root.valid(S.row_at(ys,i))
  +d = O.declaration(ys,i)
  +valid = Nat.is_lt(d,S.rows(xs))
  +root = D.root(S.row_at(xs,d))
  +out = ruled(ls,ys,inside,active,valid,root,opens(ops,ls,ys,m))
  +test = Root.test(xs,ys,i,inside)
  %Equal.sym(W.Flow,W.exec(A.after(3n,C.rooted(ops)),R.start(ls,ys),m),W.exec(tail,Q.invoke(T.callee145(),R.owner(a,xs),i,ys,ls,m),m),
    Child.load(W.Groups{17n,1n},T.callee145(),tail,a,xs,ys,i,ls,m,rec,key)) : {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,F.path(W.exec(tail,W.resume(call,ls),m)),F.path(W.exec(tail,R.bind(test,ls),m)),out,
    F.exec(tail,W.resume(call,ls),m,R.bind(test,ls),
      (%Root.simulate(a,xs,ys,i,W.shared(ls),m,count,sign) : {F.path(W.resume(call,ls)) == R.bind(_,ls) : W.Flow}
       R.resume(call,ls))),
    rule(ops,ls,ys,m,inside,active,valid,root))

# The rule tests the same facts in the same order.
def owner(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+inside: Bool,+active: Bool,+valid: Bool,+root: Bool,
          +f: W.Flow,+r: X.Reply,rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
          ok: {B.seen(f) == N.goal(p,i,Bool.pick(X.Reply,inside,r,X.Failed{})) : L.View}) ->
  {B.seen(ruled(ls,ys,inside,active,valid,root,f)) ==
    N.goal(p,i,Bool.pick(X.Reply,inside,Bool.pick(X.Reply,active,
      Bool.pick(X.Reply,valid,Bool.pick(X.Reply,root,X.Flagged{False{},ys},r),X.Failed{}),r),X.Failed{})) : L.View}:
  match inside active valid root:
    case False{} _ _ _: {==}
    case True{} False{} _ _: ok
    case True{} True{} False{} _: {==}
    case True{} True{} True{} True{}: B.kept(ls,ys,p,i,False{},rec,key,bit)
    case True{} True{} True{} False{}: ok

def begins(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           +some: Bool,+inside: Bool) ->
  {Bool.pick(X.Reply,some,Bool.pick(X.Reply,inside,P.run(S.Visit{sub,tail},p,xs,ys,D.At{j}),X.Failed{}),X.Flagged{False{},ys}) ==
    P.run(S.Visit{sub,tail},p,xs,ys,
      Bool.pick(D.Cursor,some,Bool.pick(D.Cursor,inside,D.At{j},D.Outside{}),D.NoFields{})) : X.Reply}:
  match some inside:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def fields(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>) -> P.Fields():
  +ys => +at => P.run(S.Visit{sub,tail},S.Modulo{m},xs,ys,at)

def bodied(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,
           count: {S.rows(ys) == n : Nat}) ->
  {B.body(ys,Nat.cmp(i,n),Nat.is_eq(O.kind(ys,i),8n),Nat.is_eq(O.kind(ys,i),9n),Nat.cmp(O.declaration(ys,i),S.rows(xs)),
      P.run(S.Visit{sub,tail},S.Modulo{m},xs,ys,D.At{S.link(True{},O.link(xs,O.declaration(ys,i)))})) ==
    Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),
      P.run(S.Visit{sub,tail},S.Modulo{m},xs,ys,P.first(xs,S.row_at(ys,i))),X.Failed{}) : X.Reply}:
  +p : S.Policy = S.Modulo{m}
  +j = S.link(True{},O.link(xs,O.declaration(ys,i)))
  +some = Bool.or(Nat.is_eq(O.kind(ys,i),8n),Nat.is_eq(O.kind(ys,i),9n))
  +inside = Nat.is_lt(O.declaration(ys,i),S.rows(xs))
  +r = P.run(S.Visit{sub,tail},p,xs,ys,D.At{j})
  %count : {B.body(ys,Nat.cmp(i,_),Nat.is_eq(O.kind(ys,i),8n),Nat.is_eq(O.kind(ys,i),9n),Nat.cmp(O.declaration(ys,i),S.rows(xs)),r) ==
    Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),P.run(S.Visit{sub,tail},p,xs,ys,P.first(xs,S.row_at(ys,i))),X.Failed{}) : X.Reply}
  %begins(sub,tail,p,xs,ys,j,some,inside) :
    {B.body(ys,Nat.cmp(i,S.rows(ys)),Nat.is_eq(O.kind(ys,i),8n),Nat.is_eq(O.kind(ys,i),9n),Nat.cmp(O.declaration(ys,i),S.rows(xs)),r) ==
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),_,X.Failed{}) : X.Reply}
  {==}

def large(+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ls: W.Locals,+m: Nat,+count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          +bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m)) ->
  {B.seen(F.path(W.exec(A.after(3n,C.rooted(ops)),R.start(ls,ys),m))) ==
    N.goal(R.owner(a,xs),i,P.after(xs,i,D.Sized{D.Class2{},ys},fields(sub,tail,m,xs))) : L.View}:
  +p = R.owner(a,xs)
  +inside = Nat.is_lt(i,S.rows(ys))
  +active = Root.valid(S.row_at(ys,i))
  +d = O.declaration(ys,i)
  +valid = Nat.is_lt(d,S.rows(xs))
  +root = D.root(S.row_at(xs,d))
  +f = opens(ops,ls,ys,m)
  +r = P.run(S.Visit{sub,tail},S.Modulo{m},xs,ys,P.first(xs,S.row_at(ys,i)))
  +out = N.goal(p,i,P.after(xs,i,D.Sized{D.Class2{},ys},fields(sub,tail,m,xs)))
  %Equal.sym(W.Flow,F.path(W.exec(A.after(3n,C.rooted(ops)),R.start(ls,ys),m)),ruled(ls,ys,inside,active,valid,root,f),
    root_call(ops,a,xs,ys,i,ls,m,count,sign,rec,key)) : {B.seen(_) == out : L.View}
  owner(ls,ys,p,i,inside,active,valid,root,f,r,rec,key,bit,
    (%bodied(sub,tail,m,xs,ys,i,S.rows(R.initial(a)),count) : {B.seen(f) == N.goal(p,i,_) : L.View}
     B.opened(ops,S.Visit{sub,tail},a,xs,ys,i,ls,m,count,rec,key,bit,walk)))

def sized(+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,
          +ls: W.Locals,+m: Nat,+r: D.Reply,held: U.Kept(S.rows(R.initial(a)),r),
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m)) ->
  {B.seen(classed(ops,ls,m,r)) == N.goal(R.owner(a,xs),i,P.after(xs,i,r,fields(sub,tail,m,xs))) : L.View}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: B.kept(ls,ys,R.owner(a,xs),i,False{},rec,key,bit)
    case D.Sized{D.Class1{},ys}: B.kept(ls,ys,R.owner(a,xs),i,False{},rec,key,bit)
    case D.Sized{D.Class2{},+ys}: large(ops,sub,tail,a,xs,ys,i,ls,m,held,sign,rec,key,bit,walk)

# The size query stays a parameter: only its reply matters here.
def simulate(+size: W.Code,+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+r: D.Reply,
             reply: {F.path(Q.invoke(size,R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(r),ls) : W.Flow},
             held: U.Kept(S.rows(R.initial(a)),r),
             sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
             +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m)) ->
  {B.seen(W.exec(C.search(size,ops),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,P.after(xs,i,r,fields(sub,tail,m,xs))) : L.View}:
  +t = C.rooted(ops)
  +v = Q.invoke(size,R.owner(a,xs),i,ys,ls,m)
  +out = N.goal(R.owner(a,xs),i,P.after(xs,i,r,fields(sub,tail,m,xs)))
  %Equal.sym(W.Flow,W.exec(C.search(size,ops),R.start(ls,ys),m),W.exec(t,v,m),
    Child.load(T.fold_index(),size,t,a,xs,ys,i,ls,m,rec,key)) : {B.seen(_) == out : L.View}
  %Equal.sym(L.View,B.seen(W.exec(t,v,m)),B.seen(F.path(W.exec(t,v,m))),B.look(W.exec(t,v,m))) : {_ == out : L.View}
  %Equal.sym(W.Flow,F.path(W.exec(t,v,m)),classed(ops,ls,m,r),
    Equal.trans(W.Flow,F.path(W.exec(t,v,m)),F.path(W.exec(t,R.bind(R.end(r),ls),m)),classed(ops,ls,m,r),
      F.exec(t,v,m,R.bind(R.end(r),ls),reply),class(ops,ls,m,r))) : {B.seen(_) == out : L.View}
  sized(ops,sub,tail,a,xs,i,ls,m,r,held,sign,rec,key,bit,walk)
