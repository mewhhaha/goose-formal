import Base
import ./SizeTotal.bend as Safety
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./Signed.bend as Z
import ./SizeStores.bend as Store
import ./ImageTypeDecision.bend as Decide
import ./SizeLoad.bend as Header

def body() -> W.Code:
  A.take(11n,A.after(11n,C.main()),W.End{})

def args(p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},W.SetAt{10n,W.Long{i},W.SetAt{3n,p,ls}}}

def set(ls: W.Locals,k: Nat) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},W.SetAt{9n,W.Long{k},ls}}

def ready(+p: W.Slot,i: Nat,ls: W.Locals,k: Nat) -> W.Locals:
  +h = Header.header(p)
  set(W.SetAt{11n,Header.table(h),W.SetAt{3n,h,W.SetAt{5n,h,args(p,i,ls)}}},k)

def run(ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(body(),R.start(ls,ys),m)

def load(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {run(ls,ys,m) == W.exec(A.after(6n,body()),R.start(args(R.owner(a,xs),i,ls),ys),m) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = W.exec(A.after(6n,body()),R.start(args(p,i,ls),ys),m)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Store.get(A.after(1n,body()),ls,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Store.get(A.after(3n,body()),W.SetAt{3n,p,ls},ys,_,m) == goal : W.Flow}
  {==}

def select(+p: W.Slot,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+neg: Bool,+large: Bool,+inside: Bool) -> W.Flow:
  +h = Header.header(p)
  +base = args(p,i,ls)
  +k = Decide.kind(ys,i)
  +valid = Bool.pick(W.Flow,inside,R.start(ready(p,i,ls,k),ys),W.Trap{})
  +high = Bool.pick(W.Flow,Bool.not(large),valid,R.start(set(W.SetAt{5n,h,base},0n),ys))
  Bool.pick(W.Flow,neg,R.start(set(base,0n),ys),high)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(A.after(6n,body()),R.start(args(R.owner(a,xs),i,ls),ys),m)) ==
   select(R.owner(a,xs),i,ls,ys,Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.is_lt(i,S.rows(R.initial(a)))) : W.Flow}:
  {==}

def valid(+p: W.Slot,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+neg: Bool,+large: Bool,
          out: {Bool.or(neg,large) == False{} : Bool}) ->
  {select(p,i,ls,ys,neg,large,True{}) == R.start(ready(p,i,ls,Decide.kind(ys,i)),ys) : W.Flow}:
  match neg large:
    case True{} _:
      Safety.impossible({select(p,i,ls,ys,True{},large,True{}) == R.start(ready(p,i,ls,Decide.kind(ys,i)),ys) : W.Flow},
        Equal.sym(Bool,True{},False{},out))
    case False{} True{}:
      Safety.impossible({select(p,i,ls,ys,False{},True{},True{}) == R.start(ready(p,i,ls,Decide.kind(ys,i)),ys) : W.Flow},
        Equal.sym(Bool,True{},False{},out))
    case False{} False{}: {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             out: {X.outside(i,R.initial(a)) == False{} : Bool},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(run(ls,ys,m)) ==
   R.start(ready(R.owner(a,xs),i,ls,Decide.kind(ys,i)),ys) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = R.start(ready(p,i,ls,Decide.kind(ys,i)),ys)
  +entry = W.exec(A.after(6n,body()),R.start(args(p,i,ls),ys),m)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(R.initial(a))))
  %Equal.sym(W.Flow,run(ls,ys,m),entry,load(a,xs,ys,i,ls,m,rec,key)) : {F.path(_) == goal : W.Flow}
  %Equal.sym(W.Flow,F.path(entry),select(p,i,ls,ys,neg,large,Nat.is_lt(i,S.rows(R.initial(a)))),
    execute(a,xs,ys,i,ls,m)) : {_ == goal : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(R.initial(a))),True{},inside) : {select(p,i,ls,ys,neg,large,_) == goal : W.Flow}
  valid(p,i,ls,ys,neg,large,out)
