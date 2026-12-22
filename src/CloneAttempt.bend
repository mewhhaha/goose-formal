import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./CloneLoop.bend as U
import ./CloneFetch.bend as G
import ./CloneRule.bend as Z
import ./CloneDepth.bend as D
import ./CloneProbe.bend as K
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./Target.bend as T

# The optimized call keeps the receiver on the stack across the load
# of node.type_id. Its third argument is the wrapping i64 depth plus one.
def launch(child: W.Code) -> W.Code:
  W.Step{W.Get{2n},W.Step{W.Const64{1n},W.Step{W.Add64{},W.Call{T.recursion(),3n,child,W.End{}}}}}

def join(c: W.Code,t: W.Code) -> W.Code:
  J.emit(J.prefix(c),t)

def ask(k: U.Scan,child: W.Code) -> W.Code:
  W.Step{W.Get{0n},join(G.source(k,G.ChildKey{}),launch(child))}

def bind(+c: W.Code,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
         rebuilt: {join(c,W.End{}) == c : W.Code},ok: {F.path(W.exec(c,f,m)) == g : W.Flow}) ->
  {F.path(W.exec(join(c,t),f,m)) == F.path(W.exec(t,g,m)) : W.Flow}:
  %Equal.sym(W.Flow,W.exec(join(c,t),f,m),W.exec(t,W.exec(join(c,W.End{}),f,m),m),
    J.compose(J.prefix(c),t,f,m)) : {F.path(_) == F.path(W.exec(t,g,m)) : W.Flow}
  %Equal.sym(W.Code,join(c,W.End{}),c,rebuilt) :
    {F.path(W.exec(t,W.exec(_,f,m),m)) == F.path(W.exec(t,g,m)) : W.Flow}
  F.exec(t,W.exec(c,f,m),m,g,ok)

def full(+k: U.Scan,+col: G.Load) ->
  {join(G.source(k,col),W.End{}) == G.source(k,col) : W.Code}:
  match k col:
    case _ G.Padding{}: {==}
    case U.Fields{} G.ChildKey{}: {==}
    case U.Fields{} G.Successor{}: {==}
    case U.Variants{} G.ChildKey{}: {==}
    case U.Variants{} G.Successor{}: {==}
    case U.Items{} G.ChildKey{}: {==}
    case U.Items{} G.Successor{}: {==}

def Keep(+k: U.Scan,+p: W.Slot,+i: Nat,+d: Nat,+j: Nat,+ls: W.Locals) -> Type:
  {W.get(ls,0n) == p : W.Slot} &
  {W.get(ls,1n) == W.Long{i} : W.Slot} &
  {W.get(ls,2n) == W.Long{d} : W.Slot} &
  {W.get(ls,6n) == W.Flag{False{}} : W.Slot} &
  {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot} &
  {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot}

def kept(+k: U.Scan,+p: W.Slot,+i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,ok: Keep(k,p,i,d,j,ls)) ->
  Keep(k,p,i,d,j,G.ready(k,p,ls,j)):
  match k:
    case U.Fields{}: ok
    case U.Variants{}: ok
    case U.Items{}: ok

def keep0(+k: U.Scan,+p: W.Slot,+j: Nat,+ls: W.Locals) ->
  {W.get(G.ready(k,p,ls,j),0n) == W.get(ls,0n) : W.Slot}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def keep2(+k: U.Scan,+p: W.Slot,+j: Nat,+ls: W.Locals) ->
  {W.get(G.ready(k,p,ls,j),2n) == W.get(ls,2n) : W.Slot}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def invoke(child: W.Code,p: W.Slot,key: Nat,depth: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  +stack : W.Stack = W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}}
  W.exec(W.Step{W.Const64{1n},W.Step{W.Add64{},W.Call{T.recursion(),3n,child,W.End{}}}},
    W.push(depth,ls,stack,R.state(ys)),m)

def start(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +key: Nat,+d: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(invoke(U.code(s,1n,a,xs),R.owner(a,xs),key,W.Long{d},ls,ys,m)) ==
    R.bind(U.end(Z.run(s,S.Modulo{m},1n,xs,ys,H.At{key},D.next(d))),ls) : W.Flow}:
  +p = R.owner(a,xs)
  +op = U.code(s,1n,a,xs)
  +n = D.next(d)
  +r = U.end(Z.run(s,S.Modulo{m},1n,xs,ys,H.At{key},n))
  +f = W.exec(op,R.start(K.params(False{},p,key,n,W.shared(ls)),ys),m)
  +stack : W.Stack = W.Push{W.Long{key},W.Push{p,W.EmptyStack{}}}
  +call : W.Code = W.Call{T.recursion(),3n,op,W.End{}}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {F.path(W.exec(call,W.add64(d,1n,_,ls,stack,R.state(ys)),m)) == R.bind(r,ls) : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},W.resume(f,ls),m),W.resume(f,ls),F.end_in(W.resume(f,ls),m,W.scratch())) :
    {F.path(_) == R.bind(r,ls) : W.Flow}
  %ih(ys,key,n,W.shared(ls),length) : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def row(+k: U.Scan,xs: List<&2,List<&2,Nat>>,j: Nat) -> List<&2,Nat>:
  S.row_at(xs,U.wide(k,j))

def reply(k: U.Scan,s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,d: Nat,m: Nat) -> X.Reply:
  Z.run(s,S.Modulo{m},1n,xs,ys,H.At{H.wide(row(k,xs,j),10n)},D.next(d))

def valid(+k: U.Scan) -> {G.valid(k,G.ChildKey{}) == True{} : Bool}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def execute(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+d: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},depth: {W.get(ls,2n) == W.Long{d} : W.Slot},
            cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
            inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(ask(k,U.code(s,1n,a,xs)),R.start(ls,ys),m)) ==
   R.bind(U.end(reply(k,s,xs,ys,j,d,m)),G.ready(k,R.owner(a,xs),ls,j)) : W.Flow}:
  +p = R.owner(a,xs)
  +op = U.code(s,1n,a,xs)
  +src = G.source(k,G.ChildKey{})
  +stack : W.Stack = W.Push{p,W.EmptyStack{}}
  +r = row(k,xs,j)
  +v = G.ready(k,p,ls,j)
  +st = R.state(ys)
  +out = R.bind(U.end(reply(k,s,xs,ys,j,d,m)),v)
  +key = H.wide(r,10n)
  +f : W.Flow = W.Run{ls,stack,st}
  +g = G.ok(k,G.ChildKey{},p,ls,ys,stack,j,r)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {F.path(W.exec(join(src,launch(op)),W.push(_,ls,W.EmptyStack{},st),m)) == out : W.Flow}
  %Equal.sym(W.Flow,F.path(W.exec(join(src,launch(op)),f,m)),F.path(W.exec(launch(op),g,m)),
    bind(src,launch(op),f,g,m,full(k,G.ChildKey{}),G.go(k,G.ChildKey{},a,xs,ls,ys,m,j,valid(k),rec,cursor,inside))) :
    {_ == out : W.Flow}
  %Equal.sym(W.Slot,W.get(v,2n),W.Long{d},Equal.trans(W.Slot,W.get(v,2n),W.get(ls,2n),W.Long{d},keep2(k,p,j,ls),depth)) :
    {F.path(invoke(op,p,key,_,v,ys,m)) == out : W.Flow}
  start(s,a,xs,ys,key,d,v,m,ih,Equal.trans(W.Slot,W.get(v,0n),W.get(ls,0n),p,keep0(k,p,j,ls),rec),length)
