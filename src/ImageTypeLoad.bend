import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./ImageTypeCode.bend as C
import ./SizeStores.bend as Store
import ./SizeLoad.bend as Load

# The array mode occurs twice in the short circuit. A third load
# obtains the count. Keep the actual memory operations in both cases.
def array() -> W.Code:
  A.after(4n,A.body(C.decision()))

def yes(c: W.Code) -> W.Code:
  match c:
    case W.If32{b,_,_}: b
    case _: W.End{}

def no(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,b,_}: b
    case _: W.End{}

def second() -> W.Code:
  no(A.after(37n,array()))

def count() -> W.Code:
  yes(A.after(37n,second()))

def data(mode: Bool) -> W.Code:
  A.take(35n,Bool.pick(W.Code,mode,array(),count()),W.End{})

def frame(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = Load.header(p)
  W.SetAt{10n,Load.table(h),W.SetAt{4n,h,ls}}

def ready(p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{i},frame(p,ls)}

def value(mode: Bool,ys: List<&2,List<&2,Nat>>,i: Nat) -> W.Slot:
  W.Long{S.cell(S.row_at(ys,i),Bool.pick(Nat,mode,9n,2n))}

def body(+mode: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat) ->
  {F.path(Store.get(A.after(18n,data(mode)),frame(R.owner(a,xs),ls),R.initial(a),W.Long{i},m)) ==
    Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),
      W.push(value(mode,R.initial(a),i),ready(R.owner(a,xs),i,ls),W.EmptyStack{},R.state(R.initial(a))),W.Trap{}) : W.Flow}:
  match mode:
    case True{}: {==}
    case False{}: {==}

def frame_load(+mode: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
               rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.exec(data(mode),R.start(ls,R.initial(a)),m)) ==
   F.path(Store.get(A.after(18n,data(mode)),frame(R.owner(a,xs),ls),R.initial(a),W.Long{i},m)) : W.Flow}:
  match mode:
    case True{}:
      +p = R.owner(a,xs)
      +ys = R.initial(a)
      +c = data(True{})
      +goal = F.path(Store.get(A.after(18n,c),frame(p,ls),ys,W.Long{i},m))
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {F.path(Store.get(A.after(1n,c),ls,ys,_,m)) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {F.path(Store.get(A.after(18n,c),frame(p,ls),ys,_,m)) == goal : W.Flow}
      {==}
    case False{}:
      +p = R.owner(a,xs)
      +ys = R.initial(a)
      +c = data(False{})
      +goal = F.path(Store.get(A.after(18n,c),frame(p,ls),ys,W.Long{i},m))
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {F.path(Store.get(A.after(1n,c),ls,ys,_,m)) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {F.path(Store.get(A.after(18n,c),frame(p,ls),ys,_,m)) == goal : W.Flow}
      {==}

def read(+mode: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(data(mode),R.start(ls,R.initial(a)),m)) ==
    W.push(value(mode,R.initial(a),i),ready(R.owner(a,xs),i,ls),W.EmptyStack{},R.state(R.initial(a))) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +v = W.push(value(mode,ys,i),ready(p,i,ls),W.EmptyStack{},R.state(ys))
  +entry = F.path(Store.get(A.after(18n,data(mode)),frame(p,ls),ys,W.Long{i},m))
  %Equal.sym(W.Flow,F.path(W.exec(data(mode),R.start(ls,ys),m)),entry,frame_load(mode,a,xs,ls,i,m,rec,key)) :
    {_ == v : W.Flow}
  %inside : {entry == Bool.pick(W.Flow,_,v,W.Trap{}) : W.Flow}
  body(mode,a,xs,ls,i,m)
