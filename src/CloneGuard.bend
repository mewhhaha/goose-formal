import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CloneCode.bend as C
import ./CloneLoop.bend as U
import ./CloneTest.bend as T
import ./SizeGate.bend as G
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./SelectedFlow.bend as F
import ./CallPath.bend as B
import ./Signed.bend as Z
import ./LinkedGuard.bend as J
import ./ImageTypeRule.bend as X

def step(k: U.Scan,child: W.Code,rest: W.Code) -> W.Code:
  C.step(U.mode(k),child,rest)

def run(k: U.Scan,child: W.Code,rest: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(T.work(k,child,rest),R.start(ls,ys),m)

def begin(+k: U.Scan,+child: W.Code,+rest: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(step(k,child,rest),R.start(ls,ys),m) ==
   G.run(step(k,child,rest),ls,ys,W.get(ls,U.index(k)),m) : W.Flow}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

# Reconstruct one entire optimized pass with the real child and exact
# branch depths. The narrow cursors are compared before sign extension.
def guard(+k: U.Scan,+child: W.Code,+rest: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {F.path(G.run(step(k,child,rest),ls,ys,U.slot(k,j),m)) ==
    Bool.pick(W.Flow,Cmp.is_lt(Z.compare(U.wide(k,j),0n)),W.Jump{1n,ls,R.state(ys)},F.path(run(k,child,rest,ls,ys,m))) : W.Flow}:
  match k:
    case U.Fields{}:
      %J.zero(j) : {F.path(G.run(step(U.Fields{},child,rest),ls,ys,W.Full32{j},m)) ==
        Bool.pick(W.Flow,Cmp.is_lt(_),W.Jump{1n,ls,R.state(ys)},F.path(run(U.Fields{},child,rest,ls,ys,m))) : W.Flow}
      {==}
    case U.Items{}: {==}
    case U.Variants{}:
      %J.zero(j) : {F.path(G.run(step(U.Variants{},child,rest),ls,ys,W.Full32{j},m)) ==
        Bool.pick(W.Flow,Cmp.is_lt(_),W.Jump{1n,ls,R.state(ys)},F.path(run(U.Variants{},child,rest,ls,ys,m))) : W.Flow}
      {==}

def branch(+cmp: Cmp,+back: W.Flow,+next: W.Flow) ->
  {Bool.pick(W.Flow,Cmp.is_lt(cmp),back,next) == Bool.pick(W.Flow,Cmp.is_ge(cmp),next,back) : W.Flow}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def decide(+k: U.Scan,+child: W.Code,+rest: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,
           cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot}) ->
  {F.path(W.exec(step(k,child,rest),R.start(ls,ys),m)) ==
    Bool.pick(W.Flow,H.nonnegative(U.wide(k,j)),F.path(run(k,child,rest,ls,ys,m)),W.Jump{1n,ls,R.state(ys)}) : W.Flow}:
  +c = step(k,child,rest)
  +back : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +next = F.path(run(k,child,rest,ls,ys,m))
  +cmp = Z.compare(U.wide(k,j),0n)
  +v = Bool.pick(W.Flow,Cmp.is_ge(cmp),next,back)
  %Equal.sym(W.Flow,W.exec(c,R.start(ls,ys),m),G.run(c,ls,ys,W.get(ls,U.index(k)),m),begin(k,child,rest,ls,ys,m)) :
    {F.path(_) == v : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,U.index(k)),U.slot(k,j),cursor) : {F.path(G.run(c,ls,ys,_,m)) == v : W.Flow}
  %branch(cmp,back,next) : {F.path(G.run(c,ls,ys,U.slot(k,j),m)) == _ : W.Flow}
  guard(k,child,rest,ls,ys,j,m)

def close(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)

def read(f: W.Flow,m: Nat) -> U.View:
  U.look(close(f,m))

def use(+f: W.Flow,+g: W.Flow,+m: Nat,+r: U.View,
        ok: {F.path(f) == F.path(g) : W.Flow},done: {read(g,m) == r : U.View}) ->
  {read(f,m) == r : U.View}:
  U.use(close(f,m),close(g,m),r,
    B.block(W.End{},W.exec(W.End{},W.leave(f),m),W.exec(W.End{},W.leave(g),m),m,
      B.block(W.End{},f,g,m,ok)),done)

def exit(+ls: W.Locals,+p: W.Slot,+i: Nat,+d: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         depth: {W.get(ls,2n) == W.Long{d} : W.Slot},flag: {W.get(ls,6n) == W.Flag{b} : W.Slot}) ->
  {U.live(ls,R.state(ys)) == U.goal(p,i,d,X.Flagged{b,ys}) : U.View}:
  +st = R.state(ys)
  %rec : {U.live(ls,st) == U.LiveLoop{_,W.Long{i},W.Long{d},W.Flag{b},st} : U.View}
  %key : {U.live(ls,st) == U.LiveLoop{W.get(ls,0n),_,W.Long{d},W.Flag{b},st} : U.View}
  %depth : {U.live(ls,st) == U.LiveLoop{W.get(ls,0n),W.get(ls,1n),_,W.Flag{b},st} : U.View}
  %flag : {U.live(ls,st) == U.LiveLoop{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),_,st} : U.View}
  {==}
