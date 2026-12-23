import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./RelativeCode.bend as C
import ./RelativeEnter.bend as N
import ./RelativeLoop.bend as U
import ./RelativeRule.bend as Q
import ./RelativeTest.bend as T
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageRule.bend as K
import ./StorageSlot.bend as L
import ./Target.bend as I
import ./Wasm.bend as W

# The arm starts once the kind test has matched. A closed array asks
# for its element. An open one keeps the false that the result holds.
def arm(child: W.Code) -> W.Code:
  A.after(11n,C.array(child))

def element(child: W.Code) -> W.Code:
  A.body(arm(child))

def store() -> W.Code:
  A.after(14n,element(W.End{}))

def last() -> W.Code:
  A.after(1n,arm(W.End{}))

def close(+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.exec(last(),W.leave(f),m))

def push(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> W.Flow:
  close(W.exec(A.after(2n,element(child)),W.push(p,ls,W.EmptyStack{},R.state(ys)),m),m)

def response(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,zs}: W.Jump{1n,W.SetAt{8n,W.Flag{b},ls},R.state(zs)}

def no(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{1n,ls,R.state(ys)}

def split(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(arm(child),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   Bool.pick(W.Flow,Nat.is_eq(S.cell(S.row_at(ys,i),9n),0n),push(child,N.ready(R.owner(a,xs),i,ls),ys,W.get(ls,0n),m),
     Bool.pick(W.Flow,Nat.is_ne(S.cell(S.row_at(ys,i),9n),2n),no(N.ready(R.owner(a,xs),i,ls),ys),
       Bool.pick(W.Flow,Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),2n),0n)),no(N.ready(R.owner(a,xs),i,ls),ys),
         push(child,N.ready(R.owner(a,xs),i,ls),ys,W.get(ls,0n),m)))) : W.Flow}:
  {==}

def reach(child: W.Code,p: W.Slot,key: Nat,o: W.Slot,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  close(W.exec(store(),T.invoke(child,p,key,o,ls,ys,m),m),m)

def raw(child: W.Code,p: W.Slot,key: Nat,o: W.Slot,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  close(W.exec(J.first(J.DirectCall{I.recursion(),3n,child},store()),W.push(o,ls,W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}},R.state(ys)),m),m)

def ask(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {push(child,N.ready(R.owner(a,xs),i,ls),ys,R.owner(a,xs),m) ==
   raw(child,R.owner(a,xs),S.cell(S.row_at(ys,i),1n),W.get(ls,6n),N.ready(R.owner(a,xs),i,ls),ys,m) : W.Flow}:
  {==}

def choice(sub: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,m: Nat) -> X.Reply:
  Bool.pick(X.Reply,K.closed(S.cell(row,9n),S.cell(row,2n)),
    Q.run(sub,own,S.Modulo{m},False{},xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys})

def answer(+ls: W.Locals,ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,r: X.Reply) -> W.Flow:
  Bool.pick(W.Flow,K.closed(S.cell(row,9n),S.cell(row,2n)),response(ls,r),no(ls,ys))

def pick(+a: Bool,+b: Bool,+c: Cmp,+f: W.Flow,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
         ok: {f == response(ls,r) : W.Flow}) ->
  {Bool.pick(W.Flow,a,f,Bool.pick(W.Flow,Bool.not(b),no(ls,ys),Bool.pick(W.Flow,Cmp.is_lt(c),no(ls,ys),f))) ==
   Bool.pick(W.Flow,Bool.or(a,Bool.and(b,Cmp.is_ge(c))),response(ls,r),no(ls,ys)) : W.Flow}:
  match a b c:
    case True{} _ _: ok
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: ok
    case False{} True{} GT{}: ok
    case False{} False{} _: {==}

def stored(+ls: W.Locals,+r: X.Reply,+m: Nat) ->
  {close(W.exec(store(),R.bind(U.end(r),ls),m),m) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}: {==}

def closing(+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) -> {close(f,m) == close(g,m) : W.Flow}:
  +c = last()
  +x = W.leave(f)
  +y = W.leave(g)
  Equal.trans(W.Flow,F.path(W.exec(c,x,m)),F.path(W.exec(c,F.path(y),m)),F.path(W.exec(c,y,m)),
    F.exec(c,x,m,F.path(y),L.leave(f,g,ok)),
    Equal.sym(W.Flow,F.path(W.exec(c,y,m)),F.path(W.exec(c,F.path(y),m)),F.through(c,y,m)))

def execute(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},mode: {W.get(ls,6n) == W.Flag{own} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(arm(C.code(s)),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   answer(N.ready(R.owner(a,xs),i,ls),ys,S.row_at(ys,i),
     Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : W.Flow}:
  +p = R.owner(a,xs)
  +c = C.code(s)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +key = S.cell(row,1n)
  +e = Nat.is_eq(S.cell(row,9n),0n)
  +l = Nat.is_eq(S.cell(row,9n),2n)
  +n = Z.compare(S.cell(row,2n),0n)
  +r = Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{key})
  +z = no(v,ys)
  +want = answer(v,ys,row,r)
  +old = push(c,v,ys,W.get(ls,0n),m)
  +o : W.Slot = W.Flag{own}
  +f = T.invoke(c,p,key,o,v,ys,m)
  +g = R.bind(U.end(r),v)
  +h = raw(c,p,key,o,v,ys,m)
  +call : J.Item = J.DirectCall{I.recursion(),3n,c}
  +st : W.Flow = W.push(o,v,W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}},R.state(ys))
  %Equal.sym(W.Flow,F.path(W.exec(arm(c),R.start(v,ys),m)),
    Bool.pick(W.Flow,e,old,Bool.pick(W.Flow,Bool.not(l),z,Bool.pick(W.Flow,Cmp.is_lt(n),z,old))),split(c,a,xs,ys,i,ls,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(W.Flow,e,push(c,v,ys,_,m),Bool.pick(W.Flow,Bool.not(l),z,Bool.pick(W.Flow,Cmp.is_lt(n),z,push(c,v,ys,_,m)))) == want : W.Flow}
  %Equal.sym(W.Flow,push(c,v,ys,p,m),raw(c,p,key,W.get(ls,6n),v,ys,m),ask(c,a,xs,ys,i,ls,m)) :
    {Bool.pick(W.Flow,e,_,Bool.pick(W.Flow,Bool.not(l),z,Bool.pick(W.Flow,Cmp.is_lt(n),z,_))) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,6n),o,mode) :
    {Bool.pick(W.Flow,e,raw(c,p,key,_,v,ys,m),Bool.pick(W.Flow,Bool.not(l),z,Bool.pick(W.Flow,Cmp.is_lt(n),z,raw(c,p,key,_,v,ys,m)))) == want : W.Flow}
  pick(e,l,n,h,v,ys,r,
    (%Equal.sym(W.Flow,W.exec(J.first(call,store()),st,m),W.exec(store(),f,m),J.single(call,store(),st,m)) :
        {close(_,m) == response(v,r) : W.Flow}
      Equal.trans(W.Flow,close(W.exec(store(),f,m),m),close(W.exec(store(),g,m),m),response(v,r),
        closing(W.exec(store(),f,m),W.exec(store(),g,m),m,F.exec(store(),f,m,g,T.start(s,a,own,xs,ys,key,v,m,ih,length))),
        stored(v,r,m))))
