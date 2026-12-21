import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionLoop.bend as U
import ./RegionFetch.bend as G
import ./SizeReturn.bend as R
import ./SizeCursor.bend as B
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J

def join(k: U.Scan,col: G.Load,t: W.Code) -> W.Code:
  J.emit(J.prefix(G.source(k,col)),t)

def quote(+k: U.Scan,+col: G.Load) -> {join(k,col,W.End{}) == G.source(k,col) : W.Code}:
  match k col:
    case _ G.Padding{}: {==}
    case U.Fields{} G.ChildKey{}: {==}
    case U.Fields{} G.Successor{}: {==}
    case U.Items{} G.ChildKey{}: {==}
    case U.Items{} G.Successor{}: {==}
    case U.Variants{} G.ChildKey{}: {==}
    case U.Variants{} G.Successor{}: {==}

def apply(+k: U.Scan,+col: G.Load,+t: W.Code,+f: W.Flow,+m: Nat,+g: W.Flow,
          eq: {F.path(W.exec(G.source(k,col),f,m)) == g : W.Flow}) ->
  {F.path(W.exec(join(k,col,t),f,m)) == F.path(W.exec(t,g,m)) : W.Flow}:
  +c = G.source(k,col)
  +e = join(k,col,W.End{})
  +v = F.path(W.exec(t,g,m))
  %Equal.sym(W.Flow,W.exec(join(k,col,t),f,m),W.exec(t,W.exec(e,f,m),m),J.compose(J.prefix(c),t,f,m)) :
    {F.path(_) == v : W.Flow}
  %Equal.sym(W.Code,e,c,quote(k,col)) : {F.path(W.exec(t,W.exec(_,f,m),m)) == v : W.Flow}
  F.exec(t,W.exec(c,f,m),m,g,eq)

def start(+k: U.Scan,+col: G.Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat) -> W.Flow:
  W.Run{ls,G.saved(k,col,R.owner(a,xs),acc),R.state(ys)}

def loaded(+k: U.Scan,+col: G.Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+j: Nat) -> W.Flow:
  G.ok(k,col,R.owner(a,xs),ls,ys,G.saved(k,col,R.owner(a,xs),acc),j,S.row_at(xs,U.wide(k,j)))

def enter(+k: U.Scan,+col: G.Load,+t: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
          +acc: Nat,+m: Nat,+j: Nat,rule: {G.valid(k,col) == True{} : Bool},
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
          inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool}) ->
  {F.path(W.exec(join(k,col,t),start(k,col,a,xs,ls,ys,acc),m)) ==
    F.path(W.exec(t,loaded(k,col,a,xs,ls,ys,acc,j),m)) : W.Flow}:
  apply(k,col,t,start(k,col,a,xs,ls,ys,acc),m,loaded(k,col,a,xs,ls,ys,acc,j),
    G.go(k,col,a,xs,ls,ys,acc,m,j,rule,owner,cursor,inside))

def reject(+k: U.Scan,+col: G.Load,+t: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
           +acc: Nat,+m: Nat,+j: Nat,rule: {G.valid(k,col) == True{} : Bool},
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
           outside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(W.exec(join(k,col,t),start(k,col,a,xs,ls,ys,acc),m)) == W.Trap{} : W.Flow}:
  +c = G.source(k,col)
  +f = start(k,col,a,xs,ls,ys,acc)
  +g = loaded(k,col,a,xs,ls,ys,acc,j)
  +cmp = Nat.cmp(U.wide(k,j),S.rows(xs))
  +eq = Equal.trans(W.Flow,F.path(W.exec(c,f,m)),G.pick(cmp,g),W.Trap{},G.load(k,col,a,xs,ls,ys,acc,m,j,rule,owner,cursor),G.no(cmp,g,outside))
  %Equal.sym(W.Flow,W.Trap{},W.exec(t,W.Trap{},m),J.stop(t,m)) : {F.path(W.exec(join(k,col,t),f,m)) == F.path(_) : W.Flow}
  apply(k,col,t,f,m,W.Trap{},eq)
