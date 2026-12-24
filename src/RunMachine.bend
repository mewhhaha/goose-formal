import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./SizeExit.bend as E
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./ImageTypeRule.bend as X
import ./GuardRule.bend as G
import ./GuardPublish.bend as Pub
import ./RunRule.bend as H
import ./RunMachineCode.bend as B

# Returning from the scan must preserve the revised receiver, including
# any changes the size query made before the guarded scan returned.
def after(+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(B.post(f,m,n)) == F.path(B.post(g,m,n)) : W.Flow}:
  +x = W.limited(B.tail(),f,m,n)
  +y = W.limited(B.tail(),g,m,n)
  +a = F.path(B.post(f,m,n))
  +b = F.path(B.post(g,m,n))
  +c = F.path(W.limited(B.last(),F.path(W.leave(y)),m,n))
  Equal.trans(W.Flow,a,c,b,
    F.exec_at(B.last(),W.leave(x),m,n,F.path(W.leave(y)),E.step(x,y,F.exec_at(B.tail(),f,m,n,g,ok))),
    Equal.sym(W.Flow,b,c,F.through_limit(B.last(),W.leave(y),m,W.scratch(),n)))

def returned(+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply,
             ok: {F.path(f) == R.bind(Pub.end(r),ls) : W.Flow}) ->
  {R.finish(B.post(f,m,n)) == Pub.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      R.use(B.post(f,m,n),B.post(W.Trap{},m,n),W.Trap{},after(f,W.Trap{},m,n,ok),{==})
    case X.Flagged{+b,+ys}:
      +v = Pub.end(X.Flagged{b,ys})
      +g = R.bind(v,ls)
      R.use(B.post(f,m,n),B.post(g,m,n),v,after(f,g,m,n,ok),{==})

def resume(+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply,
           ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {R.finish(B.post(W.resume(f,ls),m,n)) == Pub.end(r) : W.Flow}:
  returned(W.resume(f,ls),ls,m,n,r,
    (%ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
      R.resume(f,ls)))

def pick(+ys: List<&2,List<&2,Nat>>,neg: Bool,inside: Bool,kind: Bool,array: Bool,r: X.Reply) -> X.Reply:
  +no : X.Reply = X.Flagged{False{},ys}
  Bool.pick(X.Reply,neg,no,Bool.pick(X.Reply,inside,
    Bool.pick(X.Reply,kind,no,Bool.pick(X.Reply,array,no,r)),X.Failed{}))

# All three table checks in the optimized caller use the same immutable
# header. A negative key bypasses even the first of them.
def choose(+ys: List<&2,List<&2,Nat>>,+neg: Bool,+order: Cmp,+kind: Bool,+array: Bool,+r: X.Reply) ->
  {B.choice(ys,neg,Cmp.is_ge(order),Cmp.is_lt(order),kind,array,Pub.end(r)) ==
   Pub.end(pick(ys,neg,Cmp.is_lt(order),kind,array,r)) : W.Flow}:
  match neg order kind array:
    case True{} _ _ _: {==}
    case False{} EQ{} _ _: {==}
    case False{} GT{} _ _: {==}
    case False{} LT{} True{} _: {==}
    case False{} LT{} False{} True{}: {==}
    case False{} LT{} False{} False{}: {==}

def execute(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            ok: {R.finish(W.limited(body,R.start(K.params(False{},R.owner(a,xs),
              S.cell(S.row_at(ys,i),1n),W.BaseLocals{}),ys),m,1n+S.rows(xs))) ==
              Pub.end(G.run(S.Modulo{m},xs,ys,S.cell(S.row_at(ys,i),1n))) : W.Flow}) ->
  {R.finish(W.limited(B.whole(body),R.start(K.params(True{},R.owner(a,xs),i,W.BaseLocals{}),ys),m,1n+S.rows(xs))) ==
   Pub.end(H.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +j = S.cell(row,1n)
  +n : Nat = 1n+S.rows(xs)
  +r = G.run(S.Modulo{m},xs,ys,j)
  +out = Pub.end(H.run(S.Modulo{m},xs,ys,i))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +o = Nat.cmp(i,S.rows(R.initial(a)))
  +kind = Nat.is_ne(S.cell(row,0n),5n)
  +array = Nat.is_ne(S.cell(row,9n),3n)
  +ls = B.ready(p,i)
  +f = B.child(body,p,j,ys,m,n)
  +child = R.finish(B.post(W.resume(f,ls),m,n))
  +flow = R.finish(W.limited(B.whole(body),R.start(B.params(p,i),ys),m,n))
  %Equal.sym(W.Flow,flow,B.choice(ys,neg,Cmp.is_ge(o),Cmp.is_lt(o),kind,array,child),B.execute(body,a,xs,ys,i,m,n)) :
    {_ == out : W.Flow}
  %Equal.sym(W.Flow,child,Pub.end(r),resume(f,ls,m,n,r,ok)) :
    {B.choice(ys,neg,Cmp.is_ge(o),Cmp.is_lt(o),kind,array,_) == out : W.Flow}
  %length : {B.choice(ys,neg,Cmp.is_ge(Nat.cmp(i,_)),Cmp.is_lt(Nat.cmp(i,_)),kind,array,Pub.end(r)) == out : W.Flow}
  choose(ys,neg,Nat.cmp(i,S.rows(ys)),kind,array,r)

# The nested cc_self_run enters with the two argument locals installed
# by W.enter, in the opposite order to a top-level invocation.
def nested(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           ok: {R.finish(W.limited(body,R.start(K.params(False{},R.owner(a,xs),
             S.cell(S.row_at(ys,i),1n),W.BaseLocals{}),ys),m,1n+S.rows(xs))) ==
             Pub.end(G.run(S.Modulo{m},xs,ys,S.cell(S.row_at(ys,i),1n))) : W.Flow}) ->
  {R.finish(B.child(B.whole(body),R.owner(a,xs),i,ys,m,1n+S.rows(xs))) ==
   Pub.end(H.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +j = S.cell(row,1n)
  +n : Nat = 1n+S.rows(xs)
  +r = G.run(S.Modulo{m},xs,ys,j)
  +out = Pub.end(H.run(S.Modulo{m},xs,ys,i))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +o = Nat.cmp(i,S.rows(R.initial(a)))
  +kind = Nat.is_ne(S.cell(row,0n),5n)
  +array = Nat.is_ne(S.cell(row,9n),3n)
  +ls = B.read(p,B.read(p,B.read(p,K.params(False{},p,i,W.BaseLocals{}))))
  +f = B.child(body,p,j,ys,m,n)
  +child = R.finish(B.post(W.resume(f,ls),m,n))
  %Equal.sym(W.Flow,child,Pub.end(r),resume(f,ls,m,n,r,ok)) :
    {B.choice(ys,neg,Cmp.is_ge(o),Cmp.is_lt(o),kind,array,_) == out : W.Flow}
  %length : {B.choice(ys,neg,Cmp.is_ge(Nat.cmp(i,_)),Cmp.is_lt(Nat.cmp(i,_)),kind,array,Pub.end(r)) == out : W.Flow}
  choose(ys,neg,Nat.cmp(i,S.rows(ys)),kind,array,r)
