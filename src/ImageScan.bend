import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./CodeSplit.bend as A
import ./ImageFrame.bend as H
import ./ImageExit.bend as E
import ./Signed.bend as Z

def nodes(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,h,_}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,rows}: rows
    case _: W.Unknown{}

def field(+ys: List<&2,List<&2,Nat>>,t: W.Slot,j: Nat) -> W.Slot:
  match t:
    case W.Rows{ptr,n,c,xs}: W.match_address(H.state(ys),ptr,n,c,xs,j)
    case _: W.Unknown{}

def ready(+ys: List<&2,List<&2,Nat>>,p: W.Slot,ls: W.Locals,+j: Nat) -> W.Locals:
  +h = nodes(p)
  +rows = table(h)
  W.SetAt{4n,field(ys,rows,j),W.SetAt{7n,rows,W.SetAt{4n,h,W.SetAt{6n,W.Long{j},ls}}}}

def block(child: W.Code) -> W.Code:
  A.block(35n,C.body(child))

def advance(tail: W.Code) -> W.Code:
  A.after(36n,C.step(W.End{},tail))

def tested(+ys: List<&2,List<&2,Nat>>,child: W.Code,tail: W.Code,p: W.Slot,j: Nat,ls: W.Locals,+m: Nat) -> W.Flow:
  begin = H.start(ys,ready(ys,p,ls,j))
  W.exec(advance(tail),W.leave(W.exec(block(child),begin,m)),m)

def load(+ys: List<&2,List<&2,Nat>>,child: W.Code,tail: W.Code,p: W.Slot,j: Nat,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(A.after(5n,C.step(child,tail)),
    W.push(p,W.SetAt{6n,W.Long{j},ls},W.EmptyStack{},H.state(ys)),m)

def open(+child: W.Code,+tail: W.Code,+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +j: Nat,+ls: W.Locals,+m: Nat) ->
  {H.done(load(ys,child,tail,H.owner(a,xs,ys),j,ls,m),m) ==
   Bool.pick(W.Flow,Nat.is_ge(j,S.rows(xs)),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(j,S.rows(xs)),H.done(tested(ys,child,tail,H.owner(a,xs,ys),j,ls,m),m),W.Trap{})) : W.Flow}:
  {==}

def stop(+ys: List<&2,List<&2,Nat>>,+child: W.Code,+tail: W.Code,+ls: W.Locals,+m: Nat,saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(W.exec(C.step(child,tail),H.at(ys,ls,R.NoFields{}),m),m) == H.end(ys,Some{False{}}) : W.Flow}:
  E.stop(ys,W.SetAt{6n,W.Limit{True{},0n},ls},m,saved)

def guard(+ys: List<&2,List<&2,Nat>>,+child: W.Code,+tail: W.Code,+ls: W.Locals,+m: Nat,+j: Nat) ->
  {H.done(W.exec(C.step(child,tail),H.at(ys,ls,R.At{j}),m),m) ==
    Bool.pick(W.Flow,Cmp.is_lt(Z.compare(j,0n)),
      H.done(W.Jump{1n,W.SetAt{6n,W.Long{j},ls},H.state(ys)},m),H.done(load(ys,child,tail,W.get(ls,0n),j,ls,m),m)) : W.Flow}:
  {==}
