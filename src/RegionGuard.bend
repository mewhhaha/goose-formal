import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./SizeGate.bend as G
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./Signed.bend as Z
import ./LinkedGuard.bend as J

def step(k: U.Scan,op: W.Code) -> W.Code:
  C.step(U.mode(k),op,W.End{})

def work(k: U.Scan,op: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(A.after(4n,step(k,op)),R.start(ls,ys),m)

def begin(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(step(k,op),R.start(ls,ys),m) == G.run(step(k,op),ls,ys,W.get(ls,U.index(k)),m) : W.Flow}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def guard(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {F.path(G.run(step(k,op),ls,ys,U.slot(k,j),m)) ==
    Bool.pick(W.Flow,Cmp.is_lt(Z.compare(U.wide(k,j),0n)),W.Jump{1n,ls,R.state(ys)},F.path(work(k,op,ls,ys,m))) : W.Flow}:
  match k:
    case U.Fields{}:
      %J.zero(j) : {F.path(G.run(step(U.Fields{},op),ls,ys,W.Full32{j},m)) ==
        Bool.pick(W.Flow,Cmp.is_lt(_),W.Jump{1n,ls,R.state(ys)},F.path(work(U.Fields{},op,ls,ys,m))) : W.Flow}
      {==}
    case U.Items{}: {==}
    case U.Variants{}:
      %J.zero(j) : {F.path(G.run(step(U.Variants{},op),ls,ys,W.Full32{j},m)) ==
        Bool.pick(W.Flow,Cmp.is_lt(_),W.Jump{1n,ls,R.state(ys)},F.path(work(U.Variants{},op,ls,ys,m))) : W.Flow}
      {==}

def branch(+cmp: Cmp,+back: W.Flow,+next: W.Flow) ->
  {Bool.pick(W.Flow,Cmp.is_lt(cmp),back,next) == Bool.pick(W.Flow,Cmp.is_ge(cmp),next,back) : W.Flow}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def decide(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,
           cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot}) ->
  {F.path(W.exec(step(k,op),R.start(ls,ys),m)) ==
    Bool.pick(W.Flow,H.nonnegative(U.wide(k,j)),F.path(work(k,op,ls,ys,m)),W.Jump{1n,ls,R.state(ys)}) : W.Flow}:
  +c = step(k,op)
  +back : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +next = F.path(work(k,op,ls,ys,m))
  +cmp = Z.compare(U.wide(k,j),0n)
  +v = Bool.pick(W.Flow,Cmp.is_ge(cmp),next,back)
  %Equal.sym(W.Flow,W.exec(c,R.start(ls,ys),m),G.run(c,ls,ys,W.get(ls,U.index(k)),m),begin(k,op,ls,ys,m)) :
    {F.path(_) == v : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,U.index(k)),U.slot(k,j),cursor) : {F.path(G.run(c,ls,ys,_,m)) == v : W.Flow}
  %branch(cmp,back,next) : {F.path(G.run(c,ls,ys,U.slot(k,j),m)) == _ : W.Flow}
  guard(k,op,ls,ys,j,m)
