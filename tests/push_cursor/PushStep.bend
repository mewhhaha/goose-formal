import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as T
import ./CodeSplit.bend as A

def Rows() -> Data:
  List<&2,List<&2,Nat>>

def body() -> W.Code:
  A.block(0n,A.block(41n,A.block(25n,T.code())))

def select() -> W.Code:
  A.take(7n,body(),W.End{})

def advance() -> W.Code:
  A.after(8n,body())

# All Program addresses, all types and the scratch image are arbitrary.
# Other arguments are not part of local 0, the immutable Program record.
type ABI is Data:
  Inputs{addresses: List<&2,Nat>,types: Rows(),scratch: W.Slot}

def addr(h: ABI,k: Nat) -> Nat:
  match h:
    case Inputs{addresses,_,_}: S.cell(addresses,k)

def types(h: ABI) -> Rows():
  match h:
    case Inputs{_,ts,_}: ts

def scratch(h: ABI) -> W.Slot:
  match h:
    case Inputs{_,_,mem}: mem

def state(h: ABI) -> W.State:
  W.Copying{W.Saved{},264n,scratch(h)}

def owner(+h: ABI,xs: Rows(),ys: Rows()) -> W.Slot:
  W.get(T.inputs(xs,types(h),ys,[],0n,0n,addr(h,0n),0n,
    addr(h,1n),addr(h,2n),addr(h,3n),addr(h,4n),addr(h,5n),addr(h,6n),0n),0n)

def row(xs: Rows(),st: Nat) -> List<&2,Nat>:
  S.row_at(xs,S.link(True{},st))

def regs(p: W.Slot,st: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Full32{st},W.SetAt{0n,p,ls}}

type View is Data:
  Bad{}
  Fault{}
  Exhausted{}
  Selected{p: W.Slot,st: W.Slot,call: W.Slot,state: W.State}
  More{p: W.Slot,st: W.Slot,state: W.State}

def view(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,view(x),view(y))
    case W.Trap{}: Fault{}
    case W.Jump{1n,ls,s}: Exhausted{}
    case W.Jump{0n,+ls,s}: More{W.get(ls,0n),W.get(ls,14n),s}
    case W.Run{+ls,W.EmptyStack{},s}: Selected{W.get(ls,0n),W.get(ls,14n),W.get(ls,15n),s}
    case _: Bad{}

def checked(+i: Nat,+n: Nat,v: View) -> View:
  Bool.pick(View,Nat.is_ge(i,n),Fault{},Bool.pick(View,Nat.is_lt(i,n),v,Fault{}))

def choose(+h: ABI,+xs: Rows(),+ys: Rows(),+st: Nat) -> View:
  +p = owner(h,xs,ys)
  +r = row(xs,st)
  +s : W.Slot = W.Full32{st}
  +i = S.link(True{},st)
  Bool.pick(View,Cmp.is_lt(Z.compare32(st,0n)),Exhausted{},checked(i,S.rows(xs),
    Bool.pick(View,Bool.not(Nat.is_eq(S.link(True{},S.cell(r,2n)),37n)),
      Selected{p,s,s,state(h)},
      Bool.pick(View,Nat.is_lt(i,S.rows(xs)),Selected{p,s,W.Full32{S.cell(r,7n)},state(h)},Fault{}))))

def copy(+h: ABI,+xs: Rows(),+ys: Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {view(W.iteration(select(),regs(owner(h,xs,ys),st,ls),state(h),m)) == choose(h,xs,ys,st) : View}:
  {==}

def next(+h: ABI,+xs: Rows(),+ys: Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {view(W.iteration(advance(),regs(owner(h,xs,ys),st,ls),state(h),m)) ==
   checked(S.link(True{},st),S.rows(xs),More{owner(h,xs,ys),W.Full32{S.cell(row(xs,st),6n)},state(h)}) : View}:
  {==}
