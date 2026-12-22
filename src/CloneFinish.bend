import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./CloneCode.bend as C
import ./CloneLoop.bend as U
import ./CloneProbe.bend as K

import ./CloneStore.bend as B

def goal(r: X.Reply) -> K.Read:
  B.goal(r)

# A branch out of the main block skips all remaining code. The return
# bit is read from local 3, with the receiver at that precise branch.
def skip(+t: W.Code,+f: W.Flow,+m: Nat,+r: X.Reply,
         ok: K.Holds(goal(r),f)) -> {K.read(W.exec(t,f,m)) == goal(r) : K.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {K.read(W.exec(t,_,m)) == K.AbortClone{} : K.Read}
      %J.stop(t,m) : {K.read(_) == K.AbortClone{} : K.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = K.frame(f)
      +st = R.state(ys)
      +out = goal(X.Flagged{b,ys})
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {K.read(W.exec(t,_,m)) == out : K.Read}
      %J.jump(t,m,0n,ls,st) : {K.read(_) == out : K.Read}
      %value : {K.FoundClone{W.get(ls,3n),st} == K.FoundClone{_,st} : K.Read}
      {==}

def jump(+t: W.Code,+f: W.Flow,+m: Nat,+r: X.Reply,
         ok: {K.read(f) == goal(r) : K.Read}) -> {K.read(W.exec(t,f,m)) == goal(r) : K.Read}:
  K.use(W.exec(t,f,m),W.exec(t,F.path(f),m),goal(r),F.through(t,f,m),
    skip(t,F.path(f),m,r,K.evidence(f,goal(r),ok)))

def read(+f: W.Flow,+m: Nat,+r: X.Reply,ok: K.Holds(goal(r),f)) ->
  {K.finish(f,m) == U.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {K.finish(_,m) == W.Trap{} : W.Flow}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = K.frame(f)
      +st = R.state(ys)
      +out = U.end(X.Flagged{b,ys})
      +stack = W.push(W.get(ls,3n),ls,W.EmptyStack{},st)
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {K.finish(_,m) == out : W.Flow}
      %Equal.sym(W.Flow,W.exec(W.End{},stack,m),stack,F.end_in(stack,m,W.scratch())) : {R.finish(_) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},value) :
        {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
      {==}

def result(+f: W.Flow,+m: Nat,+r: X.Reply,ok: {K.read(f) == goal(r) : K.Read}) ->
  {K.finish(f,m) == U.end(r) : W.Flow}:
  R.use(W.exec(K.last(),W.leave(f),m),W.exec(K.last(),W.leave(F.path(f)),m),U.end(r),
    P.continue(K.last(),W.leave(f),W.leave(F.path(f)),m,F.leaving(f)),
    read(F.path(f),m,r,K.evidence(f,goal(r),ok)))

def limit(t: W.Code) -> W.Code:
  W.Block{A.block(12n,C.main()),t}

def select(+ys: List<&2,List<&2,Nat>>,+c: Cmp,r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,Cmp.is_gt(c),X.Flagged{True{},ys},r)

def cut(+t: W.Code,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+c: Cmp,+r: X.Reply,
        ok: {K.read(W.exec(t,R.start(ls,ys),m)) == goal(r) : K.Read}) ->
  {K.read(W.exec(t,W.leave(W.Fork{Cmp.is_le(c),W.Jump{0n,ls,R.state(ys)},
     W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}}),m)) == goal(select(ys,c,r)) : K.Read}:
  match c:
    case LT{}: K.use(W.exec(t,W.leave(W.Fork{True{},W.Jump{0n,ls,R.state(ys)},
        W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}}),m),W.exec(t,R.start(ls,ys),m),goal(r),
        F.exec(t,W.leave(W.Fork{True{},W.Jump{0n,ls,R.state(ys)},
          W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}}),m,R.start(ls,ys),{==}),ok)
    case EQ{}: K.use(W.exec(t,W.leave(W.Fork{True{},W.Jump{0n,ls,R.state(ys)},
        W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}}),m),W.exec(t,R.start(ls,ys),m),goal(r),
        F.exec(t,W.leave(W.Fork{True{},W.Jump{0n,ls,R.state(ys)},
          W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}}),m,R.start(ls,ys),{==}),ok)
    case GT{}:
      +g : W.Flow = W.Jump{0n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}
      +f = W.leave(W.Fork{False{},W.Jump{0n,ls,R.state(ys)},
        W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}})
      K.use(W.exec(t,f,m),W.exec(t,g,m),goal(X.Flagged{True{},ys}),F.exec(t,f,m,g,{==}),
        skip(t,g,m,X.Flagged{True{},ys},({==},{==})))

def cutoff(+t: W.Code,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+d: Nat,+r: X.Reply,
           depth: {W.get(ls,2n) == W.Long{d} : W.Slot},
           ok: {K.read(W.exec(t,R.start(ls,ys),m)) == goal(r) : K.Read}) ->
  {K.read(W.exec(limit(t),R.start(ls,ys),m)) == goal(select(ys,Z.compare(d,64n),r)) : K.Read}:
  +ops = A.after(1n,A.block(12n,C.main()))
  +answer = goal(select(ys,Z.compare(d,64n),r))
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{d},depth) :
    {K.read(W.exec(t,W.leave(W.exec(ops,W.push(_,ls,W.EmptyStack{},R.state(ys)),m)),m)) == answer : K.Read}
  cut(t,ys,ls,m,Z.compare(d,64n),r,ok)
