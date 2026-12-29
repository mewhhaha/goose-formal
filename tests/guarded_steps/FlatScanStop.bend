import Base
import ./CodeSplit.bend as A
import ./FlatScanBudget.bend as Q
import ./FlatScanFields.bend as H
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as G
import ./FlatScanStable.bend as D
import ./FlatScanBegin.bend as B
import ./FlatScanEntry.bend as E
import ./FlatScanKind.bend as V
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as P
import ./SelectedFlow.bend as F
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def after() -> W.Code:
  W.Step{W.Get{7n},W.If32{W.Step{W.Get{6n},W.End{}},W.Step{W.False32{},W.End{}},
    W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{3n},W.End{}}}}}}

# The outer block holds the finite scan and its final flag read.
def block(scan: W.Code) -> W.Code:
  W.Block{scan,after()}

# The kind test, the size branch and the declaration load advance
# the same cursor as the single projection used by the loop theorem.
def empty(n: Nat) -> {A.after(n,W.End{}) == W.End{} : W.Code}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def offset(+k: Nat,+n: Nat,+c: W.Code) ->
  {A.after(n,A.after(k,c)) == A.after(Nat.add(k,n),c) : W.Code}:
  match k c:
    case 0n _: {==}
    case 1n+i W.End{}: empty(n)
    case 1n+ +i W.Step{_,+t}: offset(i,n,t)
    case 1n+ +i W.Call{_,_,_,+t}: offset(i,n,t)
    case 1n+ +i W.Block{_,+t}: offset(i,n,t)
    case 1n+ +i W.Loop{_,+t}: offset(i,n,t)
    case 1n+ +i W.If32{_,_,+t}: offset(i,n,t)
    case 1n+ +i W.If64{_,_,+t}: offset(i,n,t)
    case 1n+ +i W.IfElse{_,_,+t}: offset(i,n,t)
    case 1n+ +i W.IfVoid{_,+t}: offset(i,n,t)

def position(+c: W.Code) ->
  {B.loop(c) == A.after(131n,V.decision(c)) : W.Code}:
  +f = V.decision(c)
  Equal.trans(W.Code,B.loop(c),A.after(92n,A.after(39n,f)),A.after(131n,f),
    offset(3n,89n,A.after(39n,f)),offset(39n,92n,f))

def Ending(c: W.Code) -> Type:
  match c:
    case W.Block{_,t}: {t == after() : W.Code}
    case _: Empty

def Ready(+c: W.Code) -> Data:
  {c == block(A.body(c)) : W.Code}

def ending(+c: W.Code,ok: Ending(c)) -> Ready(c):
  match c:
    case W.Block{+b,+t}:
      %Equal.sym(W.Code,t,after(),ok) : {W.Block{b,_} == block(b) : W.Code}
      {==}
    case W.End{}: Empty.absurd(Ready(W.End{}),ok)
    case W.Step{op,t}: Empty.absurd(Ready(W.Step{op,t}),ok)
    case W.Loop{b,t}: Empty.absurd(Ready(W.Loop{b,t}),ok)
    case W.Call{i,k,b,t}: Empty.absurd(Ready(W.Call{i,k,b,t}),ok)
    case W.If32{x,y,t}: Empty.absurd(Ready(W.If32{x,y,t}),ok)
    case W.If64{x,y,t}: Empty.absurd(Ready(W.If64{x,y,t}),ok)
    case W.IfElse{x,y,t}: Empty.absurd(Ready(W.IfElse{x,y,t}),ok)
    case W.IfVoid{x,t}: Empty.absurd(Ready(W.IfVoid{x,t}),ok)

def split(+c: W.Code,ok: Ending(A.after(131n,V.decision(c)))) ->
  {B.loop(c) == block(Q.scan(c)) : W.Code}:
  +t = A.after(131n,V.decision(c))
  Equal.trans(W.Code,B.loop(c),t,block(Q.scan(c)),position(c),ending(t,ok))

def shape(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  {B.loop(E.link(xs,ys,child)) == block(Q.scan(E.link(xs,ys,child))) : W.Code}:
  split(E.link(xs,ys,child),{==})

# The result is ok && relative. A break must not bypass this test
# even when an earlier field already set the relative flag.
def finish(limit: Nat,m: Nat,f: W.Flow) -> L.View:
  L.look(W.leave(W.limited(after(),W.leave(f),m,limit)))

def stage(k: Nat,limit: Nat,m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(W.leave(W.limited(A.after(k,after()),W.push(x,ls,W.EmptyStack{},st),m,limit)))

def arm(+limit: Nat,+m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(W.leave(W.limited(A.after(2n,after()),W.leave(W.limited(W.End{},W.push(x,ls,W.EmptyStack{},st),m,limit)),m,limit)))

def flags(+ok: Bool,+b: Bool,+p: W.Slot,+i: W.Slot,+st: W.State) ->
  {Bool.pick(L.View,ok,L.LiveSize{p,i,W.Flag{b},st},L.LiveSize{p,i,W.Flag{False{}},st}) ==
    L.LiveSize{p,i,W.Flag{Bool.and(ok,b)},st} : L.View}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def complete(+p: W.Slot,+i: Nat,+ys: K.Rows(),+ls: W.Locals,+b: Bool,+ok: Bool,+limit: Nat,+m: Nat,
             owner: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             relative: {W.get(ls,6n) == W.Flag{b} : W.Slot},done: {W.get(ls,7n) == W.Flag{ok} : W.Slot}) ->
  {finish(limit,m,W.Jump{0n,ls,R.state(ys)}) == P.goal(p,i,X.Flagged{Bool.and(ok,b),ys}) : L.View}:
  +st = R.state(ys)
  +rhs = P.goal(p,i,X.Flagged{Bool.and(ok,b),ys})
  +off = stage(2n,limit,m,ls,st,W.Flag{False{}})
  %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{ok},done) : {stage(1n,limit,m,ls,st,_) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},relative) :
    {Bool.pick(L.View,ok,arm(limit,m,ls,st,_),off) == rhs : L.View}
  +lhs = Bool.pick(L.View,ok,stage(2n,limit,m,ls,st,W.Flag{b}),off)
  %owner : {lhs == L.LiveSize{_,W.Long{i},W.Flag{Bool.and(ok,b)},st} : L.View}
  %key : {lhs == L.LiveSize{W.get(ls,0n),_,W.Flag{Bool.and(ok,b)},st} : L.View}
  flags(ok,b,W.get(ls,0n),W.get(ls,1n),st)

# Evaluate the flags on the selected exit even when earlier fields
# produced a fork. A trap cannot reach a successful cache write.
def selected(+m: Nat,+limit: Nat,+f: W.Flow,+g: W.Flow,+out: L.View,
             path: {F.path(f) == g : W.Flow},end: {finish(limit,m,g) == out : L.View}) ->
  {finish(limit,m,f) == out : L.View}:
  +x = W.limited(after(),W.leave(f),m,limit)
  +y = W.limited(after(),W.leave(g),m,limit)
  +middle = F.path(W.limited(after(),F.path(W.leave(g)),m,limit))
  H.leave(x,y,out,Equal.trans(W.Flow,F.path(x),middle,F.path(y),
    F.exec_at(after(),W.leave(f),m,limit,F.path(W.leave(g)),F.leave(f,g,path)),
    Equal.sym(W.Flow,F.path(y),middle,F.through_limit(after(),W.leave(g),m,W.scratch(),limit))),end)

def observed(+m: Nat,+limit: Nat,+p: W.Slot,+i: Nat,+f: W.Flow,+a: G.Action,
             done: T.Done(F.path(f),p,i,a)) ->
  {finish(limit,m,f) == P.goal(p,i,D.answer(a)) : L.View}:
  match a:
    case G.Fault{}: selected(m,limit,f,W.Trap{},L.SizeStop{},done,{==})
    case G.More{j,b,ys}: Empty.absurd({finish(limit,m,f) == L.SizeStop{} : L.View},done)
    case G.Finished{j,+b,+ok,+ys}:
      (+ls,same,owner,key,_,relative,valid,_,_) = done
      selected(m,limit,f,W.Jump{0n,ls,R.state(ys)},P.goal(p,i,X.Flagged{Bool.and(ok,b),ys}),same,
        complete(p,i,ys,ls,b,ok,limit,m,owner,key,relative,valid))

def run(+m: Nat,+limit: Nat,+p: W.Slot,+i: Nat,+a: G.Action,
        +ls: W.Locals,+ys: K.Rows(),+body: W.Code,+scan: W.Code,
        shape: {body == block(scan) : W.Code},done: T.Done(T.visit(scan,ls,ys,m,limit),p,i,a)) ->
  {L.look(W.leave(W.limited(body,R.start(ls,ys),m,limit))) == P.goal(p,i,D.answer(a)) : L.View}:
  %Equal.sym(W.Code,body,block(scan),shape) :
    {L.look(W.leave(W.limited(_,R.start(ls,ys),m,limit))) == P.goal(p,i,D.answer(a)) : L.View}
  observed(m,limit,p,i,W.limited(scan,R.start(ls,ys),m,limit),a,done)
