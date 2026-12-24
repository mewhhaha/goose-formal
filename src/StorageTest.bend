import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageFetch.bend as H
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./Target.bend as T
import ./Wasm.bend as W

# Padding skips the call. A child without fixed storage clears the
# result and leaves the loop. Any other child reaches the next link.
def response(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{True{},zs}: W.Jump{0n,ls,R.state(zs)}
    case X.Flagged{False{},zs}: W.Jump{2n,W.SetAt{5n,W.Flag{False{}},ls},R.state(zs)}

def decide() -> W.Code:
  A.after(28n,H.test(W.End{}))

def returned(+ls: W.Locals,+r: X.Reply,+m: Nat,saved: {W.get(ls,3n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(decide(),R.bind(U.end(r),ls),m)) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},+zs}:
      +new : W.Locals = W.SetAt{5n,W.Flag{False{}},ls}
      +t : W.Code = W.Step{W.RestoreAliases{},W.Step{W.Br{2n},W.End{}}}
      +g : W.Flow = W.Jump{2n,new,R.state(zs)}
      %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{False{}},saved) :
        {F.path(W.exec(t,W.push(_,new,W.EmptyStack{},R.state(zs)),m)) == g : W.Flow}
      {==}

def call(child: W.Code) -> W.Code:
  W.Call{T.cc_fixed_storage_index(),2n,child,W.End{}}

def invoke(child: W.Code,p: W.Slot,key: Nat,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(call(child),W.Run{ls,W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}},R.state(ys)},m)

def start(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +key: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(C.code(s),R.owner(a,xs),key,ls,ys,m)) ==
    R.bind(U.end(Q.run(s,S.Modulo{m},xs,ys,D.At{key})),ls) : W.Flow}:
  +p = R.owner(a,xs)
  +op = C.code(s)
  +r = U.end(Q.run(s,S.Modulo{m},xs,ys,D.At{key}))
  +f = W.exec(op,R.start(U.params(p,key,W.shared(ls)),ys),m)
  %Equal.sym(W.Flow,W.exec(W.End{},W.resume(f,ls),m),W.resume(f,ls),F.end_in(W.resume(f,ls),m,W.scratch())) :
    {F.path(_) == R.bind(r,ls) : W.Flow}
  %ih(ys,key,W.shared(ls),length) : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def key(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  D.wide(S.row_at(xs,j),10n)

def hit(xs: List<&2,List<&2,Nat>>,j: Nat) -> Bool:
  D.active(S.row_at(xs,j))

# The receiver is pushed before the child key is loaded.
def push(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,m: Nat) -> W.Flow:
  F.path(W.exec(A.after(16n,H.test(child)),W.push(p,ls,W.EmptyStack{},R.state(ys)),m))

def skip(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(H.test(child),R.start(H.ready(R.owner(a,xs),ls,j),ys),m)) ==
   Bool.pick(W.Flow,Bool.not(hit(xs,j)),W.Jump{0n,H.ready(R.owner(a,xs),ls,j),R.state(ys)},
     push(child,H.ready(R.owner(a,xs),ls,j),ys,W.get(ls,0n),m)) : W.Flow}:
  {==}

def ask(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {push(child,H.ready(R.owner(a,xs),ls,j),ys,R.owner(a,xs),m) ==
   F.path(W.exec(J.first(J.DirectCall{T.cc_fixed_storage_index(),2n,child},decide()),
     W.Run{H.ready(R.owner(a,xs),ls,j),W.Push{W.Long{key(xs,j)},W.Push{R.owner(a,xs),W.EmptyStack{}}},R.state(ys)},m)) : W.Flow}:
  {==}

def flip(+b: Bool,+f: W.Flow,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
         ok: {f == response(ls,r) : W.Flow}) ->
  {Bool.pick(W.Flow,Bool.not(b),W.Jump{0n,ls,R.state(ys)},f) ==
   response(ls,Bool.pick(X.Reply,b,r,X.Flagged{True{},ys})) : W.Flow}:
  match b:
    case True{}: ok
    case False{}: {==}

def reply(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,m: Nat) -> X.Reply:
  Q.run(s,S.Modulo{m},xs,ys,D.At{key(xs,j)})

def change(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,m: Nat) -> X.Reply:
  Bool.pick(X.Reply,hit(xs,j),reply(s,xs,ys,j,m),X.Flagged{True{},ys})

def execute(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            saved: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(H.test(C.code(s)),R.start(H.ready(R.owner(a,xs),ls,j),ys),m)) ==
   response(H.ready(R.owner(a,xs),ls,j),change(s,xs,ys,j,m)) : W.Flow}:
  +p = R.owner(a,xs)
  +c = C.code(s)
  +v = H.ready(p,ls,j)
  +r = reply(s,xs,ys,j,m)
  +b = hit(xs,j)
  +back : W.Flow = W.Jump{0n,v,R.state(ys)}
  +want = response(v,change(s,xs,ys,j,m))
  +item : J.Item = J.DirectCall{T.cc_fixed_storage_index(),2n,c}
  +f : W.Flow = W.Run{v,W.Push{W.Long{key(xs,j)},W.Push{p,W.EmptyStack{}}},R.state(ys)}
  +x = W.exec(J.first(item,decide()),f,m)
  +g = W.exec(J.first(item,W.End{}),f,m)
  +h = R.bind(U.end(r),v)
  %Equal.sym(W.Flow,F.path(W.exec(H.test(c),R.start(v,ys),m)),
    Bool.pick(W.Flow,Bool.not(b),back,push(c,v,ys,W.get(ls,0n),m)),skip(c,a,xs,ys,j,ls,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(W.Flow,Bool.not(b),back,push(c,v,ys,_,m)) == want : W.Flow}
  %Equal.sym(W.Flow,push(c,v,ys,p,m),F.path(x),ask(c,a,xs,ys,j,ls,m)) :
    {Bool.pick(W.Flow,Bool.not(b),back,_) == want : W.Flow}
  flip(b,F.path(x),v,ys,r,
    (%Equal.sym(W.Flow,x,W.exec(decide(),g,m),J.single(item,decide(),f,m)) : {F.path(_) == response(v,r) : W.Flow}
      Equal.trans(W.Flow,F.path(W.exec(decide(),g,m)),F.path(W.exec(decide(),h,m)),response(v,r),
        F.exec(decide(),g,m,h,start(s,a,xs,ys,key(xs,j),v,m,ih,length)),returned(v,r,m,saved))))
