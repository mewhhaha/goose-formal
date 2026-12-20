import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./Bits.bend as B
import ./SizeReturn.bend as R
import ./GuardScanCode.bend as C

# A jump to the loop preserves the advanced cursor, three flags and
# saved alias value. A jump out of its block only needs the flags.
type View is Data:
  ScanBad{}
  ScanFault{}
  ScanExit{p: W.Slot,i: W.Slot,a: W.Slot,b: W.Slot,ok: W.Slot,state: W.State}
  ScanBack{p: W.Slot,i: W.Slot,j: W.Slot,a: W.Slot,b: W.Slot,ok: W.Slot,saved: W.Slot,state: W.State}

def observe(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,observe(x),observe(y))
    case W.Trap{}: ScanFault{}
    case W.Jump{0n,+ls,st}: ScanBack{W.get(ls,0n),W.get(ls,1n),W.get(ls,4n),W.get(ls,5n),W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),st}
    case W.Jump{1n,+ls,st}: ScanExit{W.get(ls,0n),W.get(ls,1n),W.get(ls,5n),W.get(ls,6n),W.get(ls,7n),st}
    case _: ScanBad{}

def exit(p: W.Slot,i: Nat,a: Bool,b: Bool,ok: Bool,ys: List<&2,List<&2,Nat>>) -> View:
  ScanExit{p,W.Long{i},W.Flag{a},W.Flag{b},W.Flag{ok},R.state(ys)}

def back(p: W.Slot,i: Nat,j: Nat,a: Bool,b: Bool,ys: List<&2,List<&2,Nat>>) -> View:
  ScanBack{p,W.Long{i},W.Full32{j},W.Flag{a},W.Flag{b},W.Flag{True{}},W.Flag{False{}},R.state(ys)}

def registers(p: W.Slot,i: Nat,j: Nat,a: Bool,b: Bool,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,W.Flag{b},
    W.SetAt{5n,W.Flag{a},W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}}}}}}}

def ref(+t: List<&2,Nat>,i: Nat,yes: View,+no: View) -> View:
  Bool.pick(View,Nat.is_ne(S.cell(t,0n),7n),no,
    Bool.pick(View,Nat.is_ne(S.cell(t,1n),i),no,
    Bool.pick(View,Cmp.is_le(Z.compare(S.cell(t,11n),0n)),no,
    Bool.pick(View,Cmp.is_ge(Z.compare(S.cell(t,13n),0n)),no,
    Bool.pick(View,Nat.is_ne(B.masked(64n,S.cell(t,5n),2n),0n),no,yes)))))

def text(+t: List<&2,Nat>,j: Nat,yes: View,+no: View) -> View:
  Bool.pick(View,Nat.is_ne(S.cell(t,0n),5n),no,
    Bool.pick(View,Nat.is_ne(S.cell(t,9n),1n),no,
    Bool.pick(View,Nat.is_ne(S.cell(t,1n),6n),no,
    Bool.pick(View,Cmp.is_ge(Z.compare32(j,0n)),no,yes))))

def scalar(+t: List<&2,Nat>,+keep: View,+stop: View) -> View:
  +storage = Bool.pick(View,Nat.is_eq(S.cell(t,10n),0n),keep,stop)
  Bool.pick(View,Nat.is_eq(S.cell(t,0n),3n),storage,
    Bool.pick(View,Nat.is_ne(S.cell(t,0n),2n),stop,storage))

def decision(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+j: Nat,+a: Bool,+b: Bool,+t: List<&2,Nat>) -> View:
  ref(t,i,back(p,i,j,True{},b,ys),
    text(t,j,back(p,i,j,a,True{},ys),
    scalar(t,back(p,i,j,a,b,ys),exit(p,i,a,b,False{},ys))))

def checked(+k: Nat,+n: Nat,v: View) -> View:
  Bool.pick(View,Nat.is_ge(k,n),ScanFault{},Bool.pick(View,Nat.is_lt(k,n),v,ScanFault{}))

def visit(+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+row: List<&2,Nat>,n: Nat) -> View:
  +j = S.cell(row,6n)
  +k = D.wide(row,10n)
  Bool.pick(View,D.active(row),checked(k,n,decision(p,i,ys,j,a,b,S.row_at(ys,k))),back(p,i,j,a,b,ys))

def step(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool) -> View:
  +p = R.owner(h,xs)
  +k = S.link(True{},j)
  Bool.pick(View,Cmp.is_lt(Z.compare32(j,0n)),exit(p,i,a,b,True{},ys),
    checked(k,S.rows(xs),visit(p,i,ys,a,b,S.row_at(xs,k),S.rows(R.initial(h)))))

def actual(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool,
           +ls: W.Locals,+m: Nat) ->
  {observe(W.iteration(C.ops(),registers(R.owner(h,xs),i,j,a,b,ls),R.state(ys),m)) == step(h,xs,ys,i,j,a,b) : View}:
  {==}
