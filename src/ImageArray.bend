import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./CodeSplit.bend as A
import ./ImageFrame.bend as H
import ./ImageExit.bend as E
import ./ImageHead.bend as V
import ./Signed.bend as Z

def run(+ys: List<&2,List<&2,Nat>>,child: W.Code,loop: W.Code,ls: W.Locals,+m: Nat) -> W.Flow:
  H.finish(H.exit(W.exec(A.after(34n,C.region(child,loop)),H.start(ys,ls),m),m))

def post() -> W.Code:
  A.after(25n,A.block(34n,C.main()))

def tail(loop: W.Code) -> W.Code:
  A.after(35n,C.region(W.End{},loop))

def branch(loop: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(tail(loop),W.leave(W.exec(post(),W.leave(f),m)),m)

def resume(loop: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  H.finish(H.exit(branch(loop,f,m),m))

def choice(+array: Bool,+variable: Bool,+limited: Bool,+negative: Bool,+fields: W.Flow,
           +hit: W.Flow,+element: W.Flow) -> W.Flow:
  +fallback = Bool.pick(W.Flow,negative,hit,element)
  Bool.pick(W.Flow,Bool.not(array),fields,Bool.pick(W.Flow,variable,hit,
    Bool.pick(W.Flow,limited,fallback,element)))

def child(+ys: List<&2,List<&2,Nat>>,c: W.Code,p: W.Slot,k: Nat,base: W.Locals,m: Nat) -> W.Flow:
  W.exec(c,H.start(ys,H.params(False{},p,k,W.shared(base))),m)

def path(+ys: List<&2,List<&2,Nat>>,+c: W.Code,+loop: W.Code,+p: W.Slot,+i: Nat,+item: List<&2,Nat>,top: Bool,+base: W.Locals,+m: Nat) -> W.Flow:
  +ls = V.row(ys,p,i,top,base)
  +mode = S.cell(item,9n)
  +yes = resume(loop,H.answer(ys,ls,Some{True{}}),m)
  +no = resume(loop,W.exec(W.End{},W.resume(child(ys,c,p,S.cell(item,1n),base,m),ls),m),m)
  choice(Nat.is_eq(S.cell(item,0n),5n),Nat.is_eq(mode,1n),Nat.is_eq(mode,2n),
    Cmp.is_lt(Z.compare(S.cell(item,2n),0n)),V.run(ys,loop,ls,m),yes,no)

def load(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +top: Bool,+base: W.Locals,+m: Nat,+c: W.Code,+loop: W.Code) ->
  {run(ys,c,loop,V.row(ys,H.owner(a,xs,ys),i,top,base),m) ==
   path(ys,c,loop,H.owner(a,xs,ys),i,S.row_at(ys,i),top,base,m) : W.Flow}:
  match top:
    case True{}: {==}
    case False{}: {==}

def direct(+ys: List<&2,List<&2,Nat>>,+loop: W.Code,+ls: W.Locals,+m: Nat,+r: Maybe<&2,Bool>,
           saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {resume(loop,H.answer(ys,ls,r),m) == H.end(ys,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{+b}: E.unlock(ys,ls,m,b,saved)

def swap(+loop: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+r: W.Flow,
         same: {F.path(f) == g : W.Flow}, ok: {resume(loop,g,m) == r : W.Flow}) ->
  {resume(loop,f,m) == r : W.Flow}:
  +x = W.exec(post(),W.leave(f),m)
  +y = W.exec(post(),W.leave(g),m)
  E.cross(branch(loop,f,m),branch(loop,g,m),r,m,P.block(tail(loop),x,y,m,
    P.continue(post(),W.leave(f),W.leave(g),m,F.leave(f,g,same))),ok)

def select(+ys: List<&2,List<&2,Nat>>,+array: Bool,+variable: Bool,+limited: Bool,+negative: Bool,+fields: W.Flow,
           +hit: W.Flow,+element: W.Flow,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
           scan: {fields == H.end(ys,y) : W.Flow},done: {hit == H.end(ys,Some{True{}}) : W.Flow},
           read: {element == H.end(ys,x) : W.Flow}) ->
  {choice(array,variable,limited,negative,fields,hit,element) ==
    H.end(ys,D.pick(array,D.pick(Bool.or(variable,Bool.and(limited,negative)),Some{True{}},x),y)) : W.Flow}:
  match array variable limited negative:
    case False{} _ _ _: scan
    case True{} True{} _ _: done
    case True{} False{} False{} _: read
    case True{} False{} True{} True{}: done
    case True{} False{} True{} False{}: read

def descend(+ys: List<&2,List<&2,Nat>>,+loop: W.Code,+f: W.Flow,+ls: W.Locals,+m: Nat,+x: Maybe<&2,Bool>,
            saved: {W.get(ls,3n) == W.Saved{} : W.Slot}, ok: {H.finish(f) == H.end(ys,x) : W.Flow}) ->
  {resume(loop,W.exec(W.End{},W.resume(f,ls),m),m) == H.end(ys,x) : W.Flow}:
  +g = W.resume(f,ls)
  %Equal.sym(W.Flow,W.exec(W.End{},g,m),g,F.end_in(g,m,48n)) :
    {resume(loop,_,m) == H.end(ys,x) : W.Flow}
  swap(loop,g,H.answer(ys,ls,x),m,H.end(ys,x),H.call(ys,f,ls,x,ok),direct(ys,loop,ls,m,x,saved))

def rule(+item: List<&2,Nat>,x: Maybe<&2,Bool>,y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  D.pick(Nat.is_eq(S.cell(item,0n),5n),
    D.pick(D.open(S.cell(item,9n),S.cell(item,2n)),Some{True{}},x),y)

def result(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +item: List<&2,Nat>) -> Maybe<&2,Bool>:
  rule(item,D.run(s,xs,ys,R.At{S.cell(item,1n)}),D.run(t,xs,ys,D.head(xs,item)))

def receiver(+top: Bool,+p: W.Slot,+i: Nat,+ls: W.Locals) ->
  {W.get(H.params(top,p,i,ls),0n) == p : W.Slot}:
  match top:
    case True{}: {==}
    case False{}: {==}

def simulate(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +top: Bool,+base: W.Locals,+m: Nat,+s: S.Schedule,+t: S.Schedule,
             direct_call: H.Query(s,a,xs,ys,m),fields: H.Loop(t,a,xs,ys,m)) ->
  {run(ys,C.code(s),C.code(t),V.row(ys,H.owner(a,xs,ys),i,top,base),m) ==
   H.end(ys,result(s,t,xs,ys,S.row_at(ys,i))) : W.Flow}:
  +p = H.owner(a,xs,ys)
  +ls = V.row(ys,p,i,top,base)
  +item = S.row_at(ys,i)
  +c = C.code(s)
  +loop = C.code(t)
  +k = S.cell(item,1n)
  +mode = S.cell(item,9n)
  +x = D.run(s,xs,ys,R.At{k})
  +y = D.run(t,xs,ys,D.head(xs,item))
  +f = child(ys,c,p,k,base,m)
  %Equal.sym(W.Flow,run(ys,c,loop,ls,m),path(ys,c,loop,p,i,item,top,base,m),load(a,xs,ys,i,top,base,m,c,loop)) :
    {_ == H.end(ys,rule(item,x,y)) : W.Flow}
  select(ys,Nat.is_eq(S.cell(item,0n),5n),Nat.is_eq(mode,1n),Nat.is_eq(mode,2n),
    Cmp.is_lt(Z.compare(S.cell(item,2n),0n)),V.run(ys,loop,ls,m),
    resume(loop,H.answer(ys,ls,Some{True{}}),m),resume(loop,W.exec(W.End{},W.resume(f,ls),m),m),x,y,
    V.simulate(a,xs,ys,i,top,base,m,t,fields,receiver(top,p,i,base)),direct(ys,loop,ls,m,Some{True{}},{==}),
    descend(ys,loop,f,ls,m,x,{==},direct_call(k,False{},W.shared(base))))
