import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./RelativeCode.bend as C
import ./RelativeFetch.bend as H
import ./RelativeKind.bend as K
import ./RelativeLoop.bend as U
import ./RelativeProbe.bend as P
import ./RelativeRule.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

# A child with a relative link sets the result and leaves the loop. Any
# other field, and one that is not asked, reaches the next link.
def response(ls: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{False{},zs}: W.Jump{0n,ls,R.state(zs)}
    case X.Flagged{True{},zs}: W.Jump{2n,W.SetAt{8n,W.Flag{True{}},ls},R.state(zs)}

def decide() -> W.Code:
  A.after(16n,H.test(W.End{}))

def ask(child: W.Code) -> W.Code:
  K.yes(K.rest(child))

def returned(+ls: W.Locals,+r: X.Reply,+m: Nat,saved: {W.get(ls,9n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(W.exec(decide(),W.leave(R.bind(U.end(r),ls)),m)) == response(ls,r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},zs}: {==}
    case X.Flagged{True{},+zs}:
      +new : W.Locals = W.SetAt{8n,W.Flag{True{}},ls}
      +t : W.Code = W.Step{W.RestoreAliases{},W.Step{W.Br{2n},W.End{}}}
      +g : W.Flow = W.Jump{2n,new,R.state(zs)}
      %Equal.sym(W.Slot,W.get(ls,9n),W.Flag{False{}},saved) :
        {F.path(W.exec(t,W.push(_,new,W.EmptyStack{},R.state(zs)),m)) == g : W.Flow}
      {==}

def call(child: W.Code) -> W.Code:
  W.Call{T.recursion(),3n,child,W.End{}}

def invoke(child: W.Code,p: W.Slot,key: Nat,o: W.Slot,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(call(child),W.push(o,ls,W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}},R.state(ys)),m)

def start(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +key: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(C.code(s),R.owner(a,xs),key,W.Flag{own},ls,ys,m)) ==
    R.bind(U.end(Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{key})),ls) : W.Flow}:
  +p = R.owner(a,xs)
  +op = C.code(s)
  +r = U.end(Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{key}))
  +f = W.exec(op,R.start(P.params(False{},p,key,own,W.shared(ls)),ys),m)
  %Equal.sym(W.Flow,W.exec(W.End{},W.resume(f,ls),m),W.resume(f,ls),F.end_in(W.resume(f,ls),m,W.scratch())) :
    {F.path(_) == R.bind(r,ls) : W.Flow}
  %ih(ys,key,W.shared(ls),length) : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def owner(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> W.Flow:
  F.path(W.exec(decide(),W.leave(W.exec(A.after(1n,ask(child)),W.push(p,ls,W.EmptyStack{},R.state(ys)),m)),m))

def push(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,x: W.Slot,+m: Nat) -> W.Flow:
  F.path(W.exec(decide(),W.leave(W.exec(A.after(2n,ask(child)),
    W.push(x,ls,W.Push{p,W.EmptyStack{}},R.state(ys)),m)),m))

def reach(child: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,key: Nat,o: W.Slot,+m: Nat) -> W.Flow:
  F.path(W.exec(decide(),W.leave(invoke(child,p,key,o,ls,ys,m)),m))

def node(a: R.ABI,xs: List<&2,List<&2,Nat>>,j: Nat) -> W.Slot:
  W.get(H.ready(R.owner(a,xs),W.BaseLocals{},j),10n)

def skip(+child: W.Code,+w: W.Locals,+b: Bool,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {F.path(W.exec(K.rest(child),K.bit(w,b,ys),m)) ==
   Bool.pick(W.Flow,b,owner(child,w,ys,W.get(w,0n),m),W.Jump{0n,w,R.state(ys)}) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def held(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+w: W.Locals,+m: Nat) ->
  {owner(child,w,ys,R.owner(a,xs),m) == push(child,w,ys,R.owner(a,xs),W.get(w,10n),m) : W.Flow}:
  {==}

def loaded(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: W.Locals,+m: Nat) ->
  {push(child,w,ys,R.owner(a,xs),node(a,xs,j),m) == reach(child,w,ys,R.owner(a,xs),K.key(xs,j),W.get(w,6n),m) : W.Flow}:
  {==}

def flip(+b: Bool,+f: W.Flow,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
         ok: {f == response(ls,r) : W.Flow}) ->
  {Bool.pick(W.Flow,b,f,W.Jump{0n,ls,R.state(ys)}) ==
   response(ls,Bool.pick(X.Reply,b,r,X.Flagged{False{},ys})) : W.Flow}:
  match b:
    case True{}: ok
    case False{}: {==}

def reply(s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,m: Nat) -> X.Reply:
  Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{K.key(xs,j)})

def execute(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+b: Bool,+w: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),
            rec: {W.get(w,0n) == R.owner(a,xs) : W.Slot},at: {W.get(w,10n) == node(a,xs,j) : W.Slot},
            mode: {W.get(w,6n) == W.Flag{own} : W.Slot},saved: {W.get(w,9n) == W.Flag{False{}} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(K.rest(C.code(s)),K.bit(w,b,ys),m)) ==
   response(w,Bool.pick(X.Reply,b,reply(s,own,xs,ys,j,m),X.Flagged{False{},ys})) : W.Flow}:
  +p = R.owner(a,xs)
  +c = C.code(s)
  +key = K.key(xs,j)
  +r = reply(s,own,xs,ys,j,m)
  +back : W.Flow = W.Jump{0n,w,R.state(ys)}
  +want = response(w,Bool.pick(X.Reply,b,r,X.Flagged{False{},ys}))
  +f = invoke(c,p,key,W.Flag{own},w,ys,m)
  +g = R.bind(U.end(r),w)
  %Equal.sym(W.Flow,F.path(W.exec(K.rest(c),K.bit(w,b,ys),m)),
    Bool.pick(W.Flow,b,owner(c,w,ys,W.get(w,0n),m),back),skip(c,w,b,ys,m)) : {_ == want : W.Flow}
  %Equal.sym(W.Slot,W.get(w,0n),p,rec) :
    {Bool.pick(W.Flow,b,owner(c,w,ys,_,m),back) == want : W.Flow}
  %Equal.sym(W.Flow,owner(c,w,ys,p,m),push(c,w,ys,p,W.get(w,10n),m),held(c,a,xs,ys,w,m)) :
    {Bool.pick(W.Flow,b,_,back) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(w,10n),node(a,xs,j),at) :
    {Bool.pick(W.Flow,b,push(c,w,ys,p,_,m),back) == want : W.Flow}
  %Equal.sym(W.Flow,push(c,w,ys,p,node(a,xs,j),m),reach(c,w,ys,p,key,W.get(w,6n),m),loaded(c,a,xs,ys,j,w,m)) :
    {Bool.pick(W.Flow,b,_,back) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(w,6n),W.Flag{own},mode) :
    {Bool.pick(W.Flow,b,reach(c,w,ys,p,key,_,m),back) == want : W.Flow}
  flip(b,F.path(W.exec(decide(),W.leave(f),m)),w,ys,r,
    Equal.trans(W.Flow,F.path(W.exec(decide(),W.leave(f),m)),F.path(W.exec(decide(),W.leave(g),m)),response(w,r),
      Equal.trans(W.Flow,F.path(W.exec(decide(),W.leave(f),m)),F.path(W.exec(decide(),F.path(W.leave(g)),m)),
        F.path(W.exec(decide(),W.leave(g),m)),
        F.exec(decide(),W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,start(s,a,own,xs,ys,key,w,m,ih,length))),
        Equal.sym(W.Flow,F.path(W.exec(decide(),W.leave(g),m)),F.path(W.exec(decide(),F.path(W.leave(g)),m)),
          F.through(decide(),W.leave(g),m))),
      returned(w,r,m,saved)))
