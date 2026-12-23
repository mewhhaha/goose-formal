import Base
import ./CodeSplit.bend as A
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGate.bend as G
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./PrefixCode.bend as C

# The field pointer is read-only and lives across all three calls.
# The type table in the state changes independently of that pointer.
def ready(+p: W.Slot,+j: Nat,ls: W.Locals) -> W.Locals:
  +h = G.header(p)
  +t = G.table(h)
  +k = S.link(True{},j)
  W.SetAt{7n,G.field(t,k),W.SetAt{11n,W.Long{k},W.SetAt{10n,t,W.SetAt{7n,h,ls}}}}

def key(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  D.wide(S.row_at(xs,S.link(True{},j)),10n)

def invoke(code: W.Code,p: W.Slot,k: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(code,R.start(K.params(False{},p,k,W.shared(ls)),ys),m)

def call(c: W.Code,t: W.Code,p: W.Slot,k: Nat,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.exec(t,W.resume(invoke(c,p,k,ls,ys,m),ls),m)

def test(y: W.Code) -> W.Code:
  A.after(13n,C.left(W.End{},y))

def image(y: W.Code) -> W.Code:
  A.after(16n,C.left(W.End{},y))

def image_test() -> W.Code:
  A.after(29n,C.first())

def final_test() -> W.Code:
  A.after(13n,C.second())

def pushed(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat,p: W.Slot) -> W.Flow:
  W.exec(c,W.push(p,ls,W.EmptyStack{},R.state(ys)),m)

def size_call(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
              +x: W.Code,+y: W.Code,+m: Nat,owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.exec(C.left(x,y),R.start(ready(R.owner(a,xs),j,ls),ys),m)) ==
    F.path(call(x,test(y),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
    {F.path(pushed(A.after(1n,C.left(x,y)),ready(R.owner(a,xs),j,ls),ys,m,_)) ==
    F.path(call(x,test(y),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}
  {==}

def image_call(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
               +y: W.Code,+m: Nat,owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.exec(image(y),R.start(ready(R.owner(a,xs),j,ls),ys),m)) ==
    F.path(call(y,image_test(),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
    {F.path(pushed(A.after(1n,image(y)),ready(R.owner(a,xs),j,ls),ys,m,_)) ==
    F.path(call(y,image_test(),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}
  {==}

def prefix_call(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
                +z: W.Code,+m: Nat,owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.exec(C.right(z),R.start(ready(R.owner(a,xs),j,ls),ys),m)) ==
    F.path(call(z,final_test(),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),owner) :
    {F.path(pushed(A.after(1n,C.right(z)),ready(R.owner(a,xs),j,ls),ys,m,_)) ==
    F.path(call(z,final_test(),R.owner(a,xs),key(xs,j),ready(R.owner(a,xs),j,ls),ys,m)) : W.Flow}
  {==}

def hit() -> W.Code:
  A.after(16n,C.guard())

def next() -> W.Code:
  A.after(38n,W.rewind(C.ops(),W.End{}))

def finish(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(next(),W.leave(W.exec(hit(),W.leave(f),m)),m)

def rest(z: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  finish(W.exec(C.right(z),W.leave(f),m),m)

def advance(xs: List<&2,List<&2,Nat>>,j: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  +n = S.cell(S.row_at(xs,S.link(True{},j)),6n)
  R.start(W.SetAt{5n,W.Full32{n},ls},ys)

def success(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{1n,W.SetAt{3n,W.Flag{True{}},ls},R.state(ys)}

def enter(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
          +x: W.Code,+y: W.Code,+z: W.Code,+m: Nat) -> W.Flow:
  +p = R.owner(a,xs)
  +base = ready(p,j,ls)
  +k = S.link(True{},j)
  +take = F.path(rest(z,W.exec(C.left(x,y),R.start(base,ys),m),m))
  +skip = advance(xs,j,base,ys)
  +run = Bool.pick(W.Flow,Bool.not(D.active(S.row_at(xs,k))),skip,take)
  +in = Bool.pick(W.Flow,Nat.is_lt(k,S.rows(xs)),run,W.Trap{})
  +go = Bool.pick(W.Flow,Nat.is_ge(k,S.rows(xs)),W.Trap{},in)
  Bool.pick(W.Flow,Cmp.is_lt(Z.compare32(j,0n)),W.Jump{1n,ls,R.state(ys)},go)

# The owner is loaded only on the nonnegative path.
def frame(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = G.header(p)
  W.SetAt{10n,G.table(h),W.SetAt{7n,h,ls}}

def actual(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
           +x: W.Code,+y: W.Code,+z: W.Code,+m: Nat,owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot}) ->
  {F.path(W.exec(C.one(x,y,z),R.start(ls,ys),m)) ==
    enter(a,xs,ys,j,ls,x,y,z,m) : W.Flow}:
  +c = C.one(x,y,z)
  +p = R.owner(a,xs)
  +sign = Cmp.is_lt(Z.compare32(j,0n))
  +stop : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +out = enter(a,xs,ys,j,ls,x,y,z,m)
  %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cursor) :
    {F.path(pushed(A.after(1n,c),ls,ys,m,_)) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {Bool.pick(W.Flow,sign,stop,F.path(pushed(A.after(5n,c),ls,ys,m,_))) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cursor) :
    {Bool.pick(W.Flow,sign,stop,F.path(pushed(A.after(22n,c),frame(p,ls),ys,m,_))) == out : W.Flow}
  {==}
