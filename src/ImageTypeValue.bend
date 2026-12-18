import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./ImageFrame.bend as Y
import ./Signed.bend as Z
import ./SizeStores.bend as Store
import ./ImageTypeLoad.bend as Load

# The shorter array paths write fewer temporary locals. Only the
# arguments, selected bit, other stack operands and state are live.
def Selected(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,f: W.Flow,b: Bool) -> Type:
  (&ls:W.Locals -> ({f == Y.answer(ys,ls,Some{b}) : W.Flow} &
    {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == W.Long{i} : W.Slot}))

def use(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+g: W.Flow,+b: Bool,
        same: {f == g : W.Flow},ok: Selected(p,i,ys,g,b)) -> Selected(p,i,ys,f,b):
  %Equal.sym(W.Flow,f,g,same) : Selected(p,i,ys,_,b)
  ok

def leave(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+b: Bool,
          ok: Selected(p,i,ys,F.path(f),b)) -> Selected(p,i,ys,F.path(W.leave(f)),b):
  (+ls,same,rec,key) = ok
  (ls,F.leave(f,Y.answer(ys,ls,Some{b}),same),rec,key)

def either(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,+f: W.Flow,+g: W.Flow,+x: Bool,+y: Bool,
           left: Selected(p,i,ys,F.path(f),x),right: Selected(p,i,ys,F.path(g),y)) ->
  Selected(p,i,ys,F.path(W.leave(W.Fork{b,f,g})),Bool.pick(Bool,b,x,y)):
  match b:
    case True{}: leave(p,i,ys,f,x,left)
    case False{}: leave(p,i,ys,g,y,right)

def compose(+mode: Bool,+tail: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(J.emit(J.prefix(Load.data(mode)),tail),f,m) == W.exec(tail,W.exec(Load.data(mode),f,m),m) : W.Flow}:
  match mode:
    case True{}: J.compose(J.prefix(Load.data(True{})),tail,f,m)
    case False{}: J.compose(J.prefix(Load.data(False{})),tail,f,m)

def load(+mode: Bool,+tail: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(J.emit(J.prefix(Load.data(mode)),tail),R.start(ls,R.initial(a)),m)) ==
   F.path(Store.get(tail,Load.ready(R.owner(a,xs),i,ls),R.initial(a),Load.value(mode,R.initial(a),i),m)) : W.Flow}:
  +ys = R.initial(a)
  +op = Load.data(mode)
  +start = R.start(ls,ys)
  +v = W.push(Load.value(mode,ys,i),Load.ready(R.owner(a,xs),i,ls),W.EmptyStack{},R.state(ys))
  %Equal.sym(W.Flow,W.exec(J.emit(J.prefix(op),tail),start,m),W.exec(tail,W.exec(op,start,m),m),
    compose(mode,tail,start,m)) :
    {F.path(_) == F.path(W.exec(tail,v,m)) : W.Flow}
  F.exec(tail,W.exec(op,start,m),m,v,Load.read(mode,a,xs,ls,i,m,rec,key,inside))

def negative(ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),2n),0n))

def count(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
          +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  Selected(R.owner(a,xs),i,R.initial(a),F.path(W.exec(Load.count(),R.start(ls,R.initial(a)),m)),negative(R.initial(a),i)):
  +t = A.after(35n,Load.count())
  (Load.ready(R.owner(a,xs),i,ls),load(False{},t,a,xs,ls,i,m,rec,key,inside),rec,key)

def mode(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),9n)

def limited(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.pick(Bool,Nat.is_eq(mode(ys,i),2n),negative(ys,i),False{})

def second(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  Selected(R.owner(a,xs),i,R.initial(a),F.path(W.exec(Load.second(),R.start(ls,R.initial(a)),m)),limited(R.initial(a),i)):
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +base = Load.ready(p,i,ls)
  +t = A.after(35n,Load.second())
  +f = F.path(W.exec(Load.second(),R.start(ls,ys),m))
  +g = F.path(Store.get(t,base,ys,Load.value(True{},ys,i),m))
  use(p,i,ys,f,g,limited(ys,i),load(True{},t,a,xs,ls,i,m,rec,key,inside),
    either(p,i,ys,Nat.is_eq(mode(ys,i),2n),W.exec(Load.count(),R.start(base,ys),m),
      Y.answer(ys,base,Some{False{}}),negative(ys,i),False{},
      count(a,xs,base,i,m,rec,key,inside),(base,{==},rec,key)))

def open(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.pick(Bool,Nat.is_eq(mode(ys,i),1n),True{},limited(ys,i))

def first() -> W.Code:
  A.take(38n,Load.array(),W.End{})

def select(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  Selected(R.owner(a,xs),i,R.initial(a),F.path(W.exec(first(),R.start(ls,R.initial(a)),m)),open(R.initial(a),i)):
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +base = Load.ready(p,i,ls)
  +t = A.after(35n,first())
  +f = F.path(W.exec(first(),R.start(ls,ys),m))
  +g = F.path(Store.get(t,base,ys,Load.value(True{},ys,i),m))
  use(p,i,ys,f,g,open(ys,i),load(True{},t,a,xs,ls,i,m,rec,key,inside),
    either(p,i,ys,Nat.is_eq(mode(ys,i),1n),Y.answer(ys,base,Some{True{}}),
      W.exec(Load.second(),R.start(base,ys),m),True{},limited(ys,i),
      (base,{==},rec,key),second(a,xs,base,i,m,rec,key,inside)))

def either_mode(+a: Bool,+b: Bool,+c: Bool) ->
  {Bool.pick(Bool,a,True{},Bool.pick(Bool,b,c,False{})) == Bool.or(a,Bool.and(b,c)) : Bool}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}
