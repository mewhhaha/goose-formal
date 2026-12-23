import Base
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageEnter.bend as N
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageSlot.bend as L
import ./StorageTest.bend as T
import ./Wasm.bend as W

# The arm starts once the kind test has matched. A closed array asks
# for its element, and both answers land in the result local.
def arm(child: W.Code) -> W.Code:
  A.after(11n,C.array(child))

def store() -> W.Code:
  A.after(25n,C.array(W.End{}))

def yes(c: W.Code) -> W.Code:
  match c:
    case W.If32{a,_,_}: a
    case _: W.End{}

def push(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> W.Flow:
  ask = A.after(1n,yes(A.after(24n,C.array(child))))
  F.path(W.exec(store(),W.leave(W.exec(ask,W.push(p,ls,W.EmptyStack{},R.state(ys)),m)),m))

def response(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,zs}: W.Jump{1n,W.SetAt{5n,W.Flag{b},ls},R.state(zs)}

def no(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  response(ls,X.Flagged{False{},ys})

def split(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(arm(child),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   Bool.pick(W.Flow,Nat.is_eq(S.cell(S.row_at(ys,i),9n),0n),push(child,N.ready(R.owner(a,xs),i,ls),ys,W.get(ls,0n),m),
     Bool.pick(W.Flow,Nat.is_eq(S.cell(S.row_at(ys,i),9n),2n),
       Bool.pick(W.Flow,D.nonnegative(S.cell(S.row_at(ys,i),2n)),push(child,N.ready(R.owner(a,xs),i,ls),ys,W.get(ls,0n),m),
         no(N.ready(R.owner(a,xs),i,ls),ys)),no(N.ready(R.owner(a,xs),i,ls),ys))) : W.Flow}:
  {==}

def ask(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {push(child,N.ready(R.owner(a,xs),i,ls),ys,R.owner(a,xs),m) ==
   F.path(W.exec(store(),W.leave(T.invoke(child,R.owner(a,xs),S.cell(S.row_at(ys,i),1n),N.ready(R.owner(a,xs),i,ls),ys,m)),m)) : W.Flow}:
  {==}

def choice(sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,m: Nat) -> X.Reply:
  Bool.pick(X.Reply,Q.closed(S.cell(row,9n),S.cell(row,2n)),
    Q.run(sub,S.Modulo{m},xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys})

def pick(+a: Bool,+b: Bool,+c: Bool,+f: W.Flow,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
         ok: {f == response(ls,r) : W.Flow}) ->
  {Bool.pick(W.Flow,a,f,Bool.pick(W.Flow,b,Bool.pick(W.Flow,c,f,no(ls,ys)),no(ls,ys))) ==
   response(ls,Bool.pick(X.Reply,Bool.or(a,Bool.and(b,c)),r,X.Flagged{False{},ys})) : W.Flow}:
  match a b c:
    case True{} _ _: ok
    case False{} True{} True{}: ok
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def stored(+ls: W.Locals,+r: X.Reply,+m: Nat) ->
  {F.path(W.exec(store(),W.leave(R.bind(U.end(r),ls)),m)) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}: {==}

def execute(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(arm(C.code(s)),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   response(N.ready(R.owner(a,xs),i,ls),choice(s,xs,ys,S.row_at(ys,i),m)) : W.Flow}:
  +p = R.owner(a,xs)
  +c = C.code(s)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +key = S.cell(row,1n)
  +e = Nat.is_eq(S.cell(row,9n),0n)
  +l = Nat.is_eq(S.cell(row,9n),2n)
  +n = D.nonnegative(S.cell(row,2n))
  +r = Q.run(s,S.Modulo{m},xs,ys,D.At{key})
  +z = no(v,ys)
  +want = response(v,choice(s,xs,ys,row,m))
  +old = push(c,v,ys,W.get(ls,0n),m)
  +f = T.invoke(c,p,key,v,ys,m)
  +g = R.bind(U.end(r),v)
  +h = push(c,v,ys,p,m)
  %Equal.sym(W.Flow,F.path(W.exec(arm(c),R.start(v,ys),m)),
    Bool.pick(W.Flow,e,old,Bool.pick(W.Flow,l,Bool.pick(W.Flow,n,old,z),z)),split(c,a,xs,ys,i,ls,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(W.Flow,e,push(c,v,ys,_,m),Bool.pick(W.Flow,l,Bool.pick(W.Flow,n,push(c,v,ys,_,m),z),z)) == want : W.Flow}
  pick(e,l,n,h,v,ys,r,
    (%Equal.sym(W.Flow,h,F.path(W.exec(store(),W.leave(f),m)),ask(c,a,xs,ys,i,ls,m)) : {_ == response(v,r) : W.Flow}
      Equal.trans(W.Flow,F.path(W.exec(store(),W.leave(f),m)),F.path(W.exec(store(),W.leave(g),m)),response(v,r),
        Equal.trans(W.Flow,F.path(W.exec(store(),W.leave(f),m)),F.path(W.exec(store(),F.path(W.leave(g)),m)),
          F.path(W.exec(store(),W.leave(g),m)),
          F.exec(store(),W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,T.start(s,a,xs,ys,key,v,m,ih,length))),
          Equal.sym(W.Flow,F.path(W.exec(store(),W.leave(g),m)),F.path(W.exec(store(),F.path(W.leave(g)),m)),
            F.through(store(),W.leave(g),m))),
        stored(v,r,m))))
