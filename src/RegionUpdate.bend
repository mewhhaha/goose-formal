import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./RegionFetch.bend as G
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeCursor.bend as B
import ./SizeClass.bend as H
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./Signed.bend as Z

def post(k: U.Scan) -> W.Code:
  match k:
    case U.Variants{}: A.take(2n,A.after(48n,C.ops(2n)),W.End{})
    case _: A.take(2n,A.after(47n,C.ops(1n)),W.End{})

def call(k: U.Scan,op: W.Code) -> W.Code:
  W.Call{T.cc_region_width_index(),2n,op,post(k)}

def changed(+k: U.Scan,+ls: W.Locals,r: E.Reply) -> B.Head:
  match r:
    case E.Failed{}: B.NoHead{}
    case E.Width{w,ys}:
      B.EnterSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,U.index(k)),W.Long{w},R.state(ys)}

def resume(+k: U.Scan,+acc: Nat,ls: W.Locals,f: W.Flow,m: Nat) -> W.Flow:
  W.exec(post(k),W.restore(G.pending(k,acc),W.resume(f,ls)),m)

def after(+k: U.Scan,acc: Nat,ls: W.Locals,r: E.Reply,m: Nat) -> W.Flow:
  W.exec(post(k),W.restore(G.pending(k,acc),R.bind(U.end(r),ls)),m)

def restore(+s: W.Stack,+f: W.Flow) ->
  {F.path(W.restore(s,f)) == W.restore(s,F.path(f)) : W.Flow}:
  match s f:
    case W.EmptyStack{} _: {==}
    case W.Push{v,t} W.Fork{True{},l,r}: restore(W.Push{v,t},l)
    case W.Push{v,t} W.Fork{False{},l,r}: restore(W.Push{v,t},r)
    case W.Push{v,t} W.Run{ls,x,st}: {==}
    case W.Push{v,t} W.Trap{}: {==}
    case W.Push{v,t} W.Exited{a,b}: {==}
    case W.Push{v,t} W.Jump{a,b,c}: {==}

def returned(+s: W.Stack,+f: W.Flow,+ls: W.Locals,+r: E.Reply,ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,R.bind(U.end(r),ls)) : W.Flow}:
  %ok : {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,R.bind(_,ls)) : W.Flow}
  %R.resume(f,ls) : {F.path(W.restore(s,W.resume(f,ls))) == W.restore(s,_) : W.Flow}
  restore(s,W.resume(f,ls))

def add(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+w: Nat,+acc: Nat,+m: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
        owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {W.add64(acc,w,W.get(ls,0n),ls,W.EmptyStack{},R.state(ys)) ==
   W.Run{ls,R.value(S.sum(64n,acc,w)),R.state(ys)} : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
    {W.add64(acc,w,_,ls,W.EmptyStack{},R.state(ys)) == W.Run{ls,R.value(S.sum(64n,acc,w)),R.state(ys)} : W.Flow}
  {==}

def compare(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+w: Nat,+m: Nat,v: W.Slot) -> B.Head:
  +base : W.Locals = W.SetAt{4n,W.Long{w},ls}
  +code = A.after(2n,A.block(1n,post(U.Variants{})))
  +g = W.exec(code,W.push(v,base,R.value(w),R.state(ys)),m)
  U.look(U.Variants{},W.exec(W.End{},W.leave(g),m))

def choose(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+w: Nat,+cmp: Cmp,x: W.Slot) -> B.Head:
  Bool.pick(B.Head,Cmp.is_le(cmp),B.EnterSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),x,R.state(ys)},
    changed(U.Variants{},ls,E.Width{w,ys}))

def maximum(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+w: Nat,+acc: Nat,+cmp: Cmp) ->
  {choose(ls,ys,w,cmp,W.Long{acc}) == changed(U.Variants{},ls,E.Width{Bool.pick(Nat,Cmp.is_gt(cmp),w,acc),ys}) : B.Head}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def checked(+k: U.Scan,+ls: W.Locals,+r: E.Reply,+acc: Nat,+m: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {U.look(k,after(k,acc,ls,r,m)) == changed(k,ls,D.combine(S.Modulo{m},U.mode(k),acc,r)) : B.Head}:
  match k r:
    case U.Fields{} E.Failed{}: {==}
    case U.Items{} E.Failed{}: {==}
    case U.Variants{} E.Failed{}: {==}
    case U.Fields{} E.Width{+w,+ys}:
      +t = A.after(1n,post(U.Fields{}))
      +out = changed(U.Fields{},ls,E.Width{S.sum(64n,acc,w),ys})
      %Equal.sym(W.Flow,W.add64(acc,w,W.get(ls,0n),ls,W.EmptyStack{},R.state(ys)),
        W.Run{ls,R.value(S.sum(64n,acc,w)),R.state(ys)},add(ls,ys,w,acc,m,a,xs,owner)) :
        {U.look(U.Fields{},W.exec(t,_,m)) == out : B.Head}
      {==}
    case U.Items{} E.Width{+w,+ys}:
      +t = A.after(1n,post(U.Items{}))
      +out = changed(U.Items{},ls,E.Width{S.sum(64n,acc,w),ys})
      %Equal.sym(W.Flow,W.add64(acc,w,W.get(ls,0n),ls,W.EmptyStack{},R.state(ys)),
        W.Run{ls,R.value(S.sum(64n,acc,w)),R.state(ys)},add(ls,ys,w,acc,m,a,xs,owner)) :
        {U.look(U.Items{},W.exec(t,_,m)) == out : B.Head}
      {==}
    case U.Variants{} E.Width{+w,+ys}:
      +out = changed(U.Variants{},ls,E.Width{D.maximum(acc,w),ys})
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{acc},x) : {compare(ls,ys,w,m,_) == out : B.Head}
      %Equal.sym(W.Slot,W.get(ls,3n),W.Long{acc},x) : {choose(ls,ys,w,Z.compare(w,acc),_) == out : B.Head}
      maximum(ls,ys,w,acc,Z.compare(w,acc))

def invoke(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,
           +a: R.ABI,+xs: List<&2,List<&2,Nat>>,+key: Nat) ->
  {W.exec(call(k,op),W.Run{ls,W.Push{W.Long{key},G.saved(k,G.ChildKey{},R.owner(a,xs),acc)},R.state(ys)},m) ==
    resume(k,acc,ls,W.exec(op,R.start(K.params(False{},R.owner(a,xs),key,W.shared(ls)),ys),m),m) : W.Flow}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def lookup(+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+key: Nat,+m: Nat) -> E.Reply:
  D.run(sub,S.Modulo{m},1n,xs,ys,H.At{key},0n)

def execute(+k: U.Scan,+sub: S.Schedule,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,
            +a: R.ABI,+xs: List<&2,List<&2,Nat>>,+key: Nat,ih: U.Query(sub,a,xs,m),
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(k,W.exec(call(k,U.code(sub,1n,a,xs)),W.Run{ls,W.Push{W.Long{key},G.saved(k,G.ChildKey{},R.owner(a,xs),acc)},R.state(ys)},m)) ==
    changed(k,ls,D.combine(S.Modulo{m},U.mode(k),acc,lookup(sub,xs,ys,key,m))) : B.Head}:
  +op = U.code(sub,1n,a,xs)
  +p = R.owner(a,xs)
  +r = lookup(sub,xs,ys,key,m)
  +f = W.exec(op,R.start(K.params(False{},p,key,W.shared(ls)),ys),m)
  +g = W.exec(call(k,op),W.Run{ls,W.Push{W.Long{key},G.saved(k,G.ChildKey{},p,acc)},R.state(ys)},m)
  +v = changed(k,ls,D.combine(S.Modulo{m},U.mode(k),acc,r))
  +s = G.pending(k,acc)
  %Equal.sym(W.Flow,g,resume(k,acc,ls,f,m),invoke(k,op,ls,ys,acc,m,a,xs,key)) : {U.look(k,_) == v : B.Head}
  U.use(k,resume(k,acc,ls,f,m),after(k,acc,ls,r,m),v,
    F.exec(post(k),W.restore(s,W.resume(f,ls)),m,W.restore(s,R.bind(U.end(r),ls)),
      returned(s,f,ls,r,ih(ys,key,False{},W.shared(ls),length))),
    checked(k,ls,r,acc,m,a,xs,owner,x))
