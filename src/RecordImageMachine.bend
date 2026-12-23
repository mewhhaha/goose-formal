import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./ImageMemo.bend as I
import ./RecordImage.bend as X
import ./RecordImageArray.bend as R
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageHead.bend as E
import ./RecordImageSet.bend as U
import ./RecordImageStore.bend as K
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as Q
import ./Wasm.bend as W

def rule(m: Nat) -> M.Rule:
  M.Plain{S.Modulo{m}}

def twice(f: W.Flow) -> {G.path(G.path(f)) == G.path(f) : W.Flow}:
  match f:
    case W.Fork{True{},x,y}: twice(x)
    case W.Fork{False{},x,y}: twice(y)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def again(+f: W.Flow,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) -> {G.path(f) == G.path(g) : W.Flow}:
  %ok : {G.path(f) == G.path(_) : W.Flow}
  Equal.sym(W.Flow,G.path(G.path(f)),G.path(f),twice(f))

def whole(r: H.Reply,+ls: W.Locals) -> {G.path(F.shut(r,ls)) == F.shut(r,ls) : W.Flow}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: {==}

# The compiled cache write, seen from the function that called it.
def store(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat) -> S.Value:
  X.store(rule(m),xs,ys,j,f,v)

def write(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat,ls: W.Locals) -> W.Flow:
  W.resume(R.set(O.setter(),T.owner(a,xs),ys,j,f,v,m),ls)

def replied(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat,
            +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {store(xs,ys,j,f,v,m) == H.value(xs,M.reply(store(xs,ys,j,f,v,m))) : S.Value}:
  M.answered(xs,S.rows(T.initial(a)),store(xs,ys,j,f,v,m),
    I.proper(xs,ys,S.rows(T.initial(a)),j,f,v,False{},S.Modulo{m},length))

def returned(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat,+ls: W.Locals,
             +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {G.path(write(a,xs,ys,j,f,v,m,ls)) == G.path(F.shut(M.reply(store(xs,ys,j,f,v,m)),ls)) : W.Flow}:
  +flow = R.set(O.setter(),T.owner(a,xs),ys,j,f,v,m)
  +old = store(xs,ys,j,f,v,m)
  +r = M.reply(old)
  again(write(a,xs,ys,j,f,v,m,ls),F.shut(r,ls),F.resumed(flow,xs,ls,r,
    Equal.trans(S.Value,C.observe(xs,flow),old,H.value(xs,r),U.observed(a,xs,ys,j,f,v,m,length),replied(a,xs,ys,j,f,v,m,length))))

def ending(+xs: List<&2,List<&2,Nat>>,r: H.Reply,+ls: W.Locals,+m: Nat) ->
  {O.done(xs,K.last(F.shut(r,ls),m),m) == H.value(xs,r) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: {==}

def leaving(+xs: List<&2,List<&2,Nat>>,+s: W.Code,+c: W.Code,r: H.Reply,+ls: W.Locals,+m: Nat) ->
  {O.imaged(xs,s,c,R.back(F.shut(r,ls),m),m) == H.value(xs,r) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: {==}

# The write at the end of the body.
def final(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat,+ls: W.Locals,
          +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {O.done(xs,K.last(write(a,xs,ys,j,f,v,m,ls),m),m) == store(xs,ys,j,f,v,m) : S.Value}:
  +x = write(a,xs,ys,j,f,v,m,ls)
  +old = store(xs,ys,j,f,v,m)
  +r = M.reply(old)
  +y = F.shut(r,ls)
  Equal.trans(S.Value,O.done(xs,K.last(x,m),m),O.done(xs,K.last(y,m),m),old,
    O.finished(xs,K.last(x,m),K.last(y,m),m,O.joined(A.after(103n,O.main()),x,y,m,returned(a,xs,ys,j,f,v,m,ls,length))),
    Equal.trans(S.Value,O.done(xs,K.last(y,m),m),H.value(xs,r),old,ending(xs,r,ls,m),
      Equal.sym(S.Value,old,H.value(xs,r),replied(a,xs,ys,j,f,v,m,length))))

# The write in the array branch.
def early(+c: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+v: Bool,+m: Nat,+ls: W.Locals,
          +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat}) ->
  {O.imaged(xs,O.setter(),c,G.path(R.back(write(a,xs,ys,j,f,v,m,ls),m)),m) == store(xs,ys,j,f,v,m) : S.Value}:
  +s = O.setter()
  +x = write(a,xs,ys,j,f,v,m,ls)
  +old = store(xs,ys,j,f,v,m)
  +r = M.reply(old)
  +y = F.shut(r,ls)
  +rest = A.after(61n,O.settling())
  +bx = R.back(x,m)
  +by = R.back(y,m)
  Equal.trans(S.Value,O.imaged(xs,s,c,G.path(bx),m),O.imaged(xs,s,c,by,m),old,
    O.imaging(xs,s,c,G.path(bx),by,m,Equal.trans(W.Flow,G.path(G.path(bx)),G.path(bx),G.path(by),twice(bx),
      O.left(W.exec(rest,x,m),W.exec(rest,y,m),O.joined(rest,x,y,m,returned(a,xs,ys,j,f,v,m,ls,length))))),
    Equal.trans(S.Value,O.imaged(xs,s,c,by,m),H.value(xs,r),old,leaving(xs,s,c,r,ls,m),
      Equal.sym(S.Value,old,H.value(xs,r),replied(a,xs,ys,j,f,v,m,length))))
