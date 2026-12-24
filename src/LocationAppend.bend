import Base
import ./Fields.bend as D
import ./Grid.bend as G
import ./LocationCode.bend as L
import ./Parts.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DecimalSite.bend as H

# The function writes to a buffer apart from the records it reads. Both
# counters of the buffer equal the number of bytes written.
def out(ptr: Nat,xs: List<&2,Nat>,cap: Nat) -> W.Slot:
  W.Output{ptr,xs,cap,W.Apart{}}

def writing(xs: List<&2,Nat>,ys: List<&2,Nat>,+n: Nat,cap: Nat,mem: W.Locals) -> W.State:
  W.Writing{W.Saved{},xs,ys,n,n,cap,W.Area{64n,mem,W.Apart{}}}

def state(xs: List<&2,Nat>,+ys: List<&2,Nat>,cap: Nat,mem: W.Locals) -> W.State:
  writing(xs,ys,S.count(ys),cap,mem)

def running(ls: W.Locals,st: W.State) -> W.Flow:
  W.Run{ls,W.EmptyStack{},st}

def Holds(+ls: W.Locals,+j: Nat,+v: W.Slot) -> Data:
  {W.get(ls,j) == v : W.Slot}

# The digits lie at the end of the first or the second half of the frame.
def end(second: Bool) -> Nat:
  match second:
    case True{}: 64n
    case False{}: 32n

def place(second: Bool,zs: List<&2,Nat>) -> Nat:
  Nat.sub(end(second),S.count(zs))

# The reservation tests of the append call, in their order.
def allowed(+a: Bool,+b: Bool,+same: Bool,x: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,a,Bool.pick(W.Flow,b,Bool.pick(W.Flow,a,Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,
    Bool.pick(W.Flow,Bool.and(same,b),x,W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{})

def granted(+a: Bool,+b: Bool,+same: Bool,+x: W.Flow,p: {True{} == a : Bool},q: {True{} == b : Bool},r: {True{} == same : Bool}) ->
  {allowed(a,b,same,x) == x : W.Flow}:
  %p : {allowed(_,b,same,x) == x : W.Flow}
  %q : {allowed(True{},_,same,x) == x : W.Flow}
  %r : {allowed(True{},True{},_,x) == x : W.Flow}
  {==}

def appended(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> W.Flow:
  running(W.SetAt{5n,W.Offset{S.count(zs)},ls},
    writing(xs,S.concat(ys,zs),Nat.add(S.count(ys),S.count(zs)),cap,H.digits(zs,place(second,zs),mem)))

def finished(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> W.Flow:
  running(ls,writing(xs,S.concat(ys,zs),Nat.add(S.count(ys),S.count(zs)),cap,H.digits(zs,place(second,zs),mem)))

def operands(+second: Bool,+zs: List<&2,Nat>,ptr: Nat,xs: List<&2,Nat>,cap: Nat) -> W.Stack:
  W.Push{W.Large{753n},W.Push{W.Offset{S.count(zs)},W.Push{W.Frame{place(second,zs)},W.Push{out(ptr,xs,cap),W.EmptyStack{}}}}}

def Few(n: Nat) -> Type:
  match n:
    case 0n: Empty
    case 22n+_: Empty
    case _: Unit

def Calls(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  +k = S.count(zs)
  +n = S.count(ys)
  {F.path(L.part(L.piece(333n,1n),W.Run{ls,operands(second,zs,ptr,xs,cap),state(xs,ys,cap,H.digits(zs,place(second,zs),mem))},m,limit)) ==
   allowed(Nat.is_le(k,cap),Nat.is_le(Nat.add(n,k),cap),Nat.is_eq(n,n),finished(second,zs,ls,xs,ys,cap,mem)) : W.Flow}

# The append call copies any one to twenty-one bytes from the end of
# either half of the frame.
def call(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
         few: Few(S.count(zs))) -> Calls(second,zs,ls,ptr,xs,ys,cap,mem,m,limit):
  match second zs:
    case b Nil{}: G.absurd(Calls(b,Nil{},ls,ptr,xs,ys,cap,mem,m,limit),few)
    case True{} +d0 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> Nil{}: {==}
    case True{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +d20 <> Nil{}: {==}
    case False{} +d0 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> Nil{}: {==}
    case False{} +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +d20 <> Nil{}: {==}
    case +b +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +d20 <> +d21 <> +t: G.absurd(Calls(b,d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> d20 <> d21 <> t,ls,ptr,xs,ys,cap,mem,m,limit),few)
