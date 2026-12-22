import Base
import ./SizeReturn.bend as R
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CloneBranches.bend as H
import ./CloneCode.bend as C
import ./CloneLoop.bend as U
import ./ImageTypeRule.bend as E
import ./CloneGuard.bend as B
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A

def init(+k: U.Scan) -> W.Code:
  match k:
    case U.Fields{}: A.take(51n,A.after(25n,C.fields()),W.End{})
    case U.Items{}: A.take(13n,A.after(11n,C.items()),W.End{})
    case U.Variants{}: A.take(51n,A.after(25n,C.variants()),W.End{})

def tail(k: U.Scan) -> W.Code:
  match k:
    case U.Items{}: W.End{}
    case _: W.Step{W.Br{1n},W.End{}}

def emit(+ops: W.Code,loop: W.Code,t: W.Code) -> W.Code:
  J.emit(J.prefix(ops),W.Block{W.Block{loop,W.End{}},t})

def join(+ops: W.Code,+loop: W.Code,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(emit(ops,loop,t),f,m) ==
   W.exec(t,W.exec(U.loop(loop),W.exec(J.emit(J.prefix(ops),W.End{}),f,m),m),m) : W.Flow}:
  +p = J.prefix(ops)
  +b : J.Item = J.EnterBlock{W.Block{loop,W.End{}}}
  +code = J.first(b,t)
  +g = W.exec(J.emit(p,W.End{}),f,m)
  +end = W.exec(t,W.exec(U.loop(loop),g,m),m)
  %Equal.sym(W.Flow,W.exec(J.emit(p,code),f,m),W.exec(code,g,m),J.compose(p,code,f,m)) :
    {_ == end : W.Flow}
  J.single(b,t,g,m)

def combine(+k: U.Scan,+loop: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(A.after(H.at(k),C.scan(U.mode(k),loop)),f,m) ==
   W.exec(tail(k),W.exec(U.loop(loop),W.exec(init(k),f,m),m),m) : W.Flow}:
  match k:
    case U.Fields{}: join(init(U.Fields{}),loop,tail(U.Fields{}),f,m)
    case U.Items{}: join(init(U.Items{}),loop,tail(U.Items{}),f,m)
    case U.Variants{}: join(init(U.Variants{}),loop,tail(U.Variants{}),f,m)

def finish(+k: U.Scan,b: W.Code,c: W.Code,f: W.Flow,+m: Nat) -> U.View:
  H.rest(k,b,c,W.exec(tail(k),f,m),m)

def split(+k: U.Scan,+b: W.Code,+c: W.Code,+yes: Bool,+f: W.Flow,+g: W.Flow,+m: Nat) ->
  {finish(k,b,c,W.Fork{yes,f,g},m) == Bool.pick(U.View,yes,finish(k,b,c,f,m),finish(k,b,c,g,m)) : U.View}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}:
      +k : U.Scan = U.Items{}
      %Equal.sym(W.Flow,W.exec(W.End{},W.Fork{yes,f,g},m),W.Fork{yes,W.exec(W.End{},f,m),W.exec(W.End{},g,m)},
        F.split(W.End{},yes,f,g,m)) :
        {H.rest(k,b,c,_,m) == Bool.pick(U.View,yes,finish(k,b,c,f,m),finish(k,b,c,g,m)) : U.View}
      {==}

def path(+k: U.Scan,+b: W.Code,+c: W.Code,+f: W.Flow,+m: Nat) ->
  {finish(k,b,c,f,m) == finish(k,b,c,F.path(f),m) : U.View}:
  match f:
    case W.Fork{True{},+x,+y}:
      Equal.trans(U.View,finish(k,b,c,W.Fork{True{},x,y},m),finish(k,b,c,x,m),finish(k,b,c,F.path(x),m),
        split(k,b,c,True{},x,y,m),path(k,b,c,x,m))
    case W.Fork{False{},+x,+y}:
      Equal.trans(U.View,finish(k,b,c,W.Fork{False{},x,y},m),finish(k,b,c,y,m),finish(k,b,c,F.path(y),m),
        split(k,b,c,False{},x,y,m),path(k,b,c,y,m))
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def complete(+k: U.Scan,+b: W.Code,+c: W.Code,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {finish(k,b,c,W.Run{ls,W.EmptyStack{},st},m) == U.live(ls,st) : U.View}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def trap(+k: U.Scan,+b: W.Code,+c: W.Code,+m: Nat) ->
  {finish(k,b,c,W.Trap{},m) == U.LoopTrap{} : U.View}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def after(+k: U.Scan,+b: W.Code,+c: W.Code,+f: W.Flow,+m: Nat,+p: W.Slot,+i: Nat,+d: Nat,+r: E.Reply,
          ok: U.Holds(U.goal(p,i,d,r),F.path(f))) ->
  {finish(k,b,c,F.path(f),m) == U.goal(p,i,d,r) : U.View}:
  match r:
    case E.Failed{}:
      %Equal.sym(W.Flow,F.path(f),W.Trap{},ok) :
        {finish(k,b,c,_,m) == U.LoopTrap{} : U.View}
      trap(k,b,c,m)
    case E.Flagged{+w,+ys}:
      (run,owner,key,depth,flag) = ok
      +v = U.goal(p,i,d,E.Flagged{w,ys})
      +ls = U.frame(F.path(f))
      +st = R.state(ys)
      %Equal.sym(W.Flow,F.path(f),W.Run{ls,W.EmptyStack{},st},run) : {finish(k,b,c,_,m) == v : U.View}
      Equal.trans(U.View,finish(k,b,c,W.Run{ls,W.EmptyStack{},st},m),U.live(ls,st),v,
        complete(k,b,c,ls,st,m),B.exit(ls,p,i,d,ys,w,owner,key,depth,flag))

def enter(+k: U.Scan,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,m: Nat) -> W.Flow:
  W.exec(init(k),H.start(k,ls,ys,p),m)

def connect(+k: U.Scan,+loop: W.Code,+b: W.Code,+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
            +p: W.Slot,+m: Nat,+i: Nat,+d: Nat,+r: E.Reply,
            ok: {U.look(W.exec(U.loop(loop),enter(k,ls,ys,p,m),m)) == U.goal(p,i,d,r) : U.View}) ->
  {H.branch(k,loop,b,c,ls,ys,p,m) == U.goal(p,i,d,r) : U.View}:
  +f = H.start(k,ls,ys,p)
  +g = W.exec(U.loop(loop),enter(k,ls,ys,p,m),m)
  +ops = A.after(H.at(k),C.scan(U.mode(k),loop))
  %Equal.sym(W.Flow,W.exec(ops,f,m),W.exec(tail(k),g,m),combine(k,loop,f,m)) :
    {H.rest(k,b,c,_,m) == U.goal(p,i,d,r) : U.View}
  Equal.trans(U.View,finish(k,b,c,g,m),finish(k,b,c,F.path(g),m),U.goal(p,i,d,r),
    path(k,b,c,g,m),after(k,b,c,g,m,p,i,d,r,U.evidence(g,U.goal(p,i,d,r),ok)))
