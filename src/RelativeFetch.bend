import Base
import ./CodeSplit.bend as A
import ./RelativeCode.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeReturn.bend as R
import ./StorageSlot.bend as G
import ./Wasm.bend as W

# One pass of the field loop checks its node index once. Local 10 then
# keeps the address of that node for the test and the successor load.
def run(+c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  G.start(A.after(1n,c),ls,ys,v,W.EmptyStack{},m)

def dropped(+child: W.Code,+next: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {F.path(run(C.step(child,next),ls,ys,W.Limit{True{},0n},m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow}:
  {==}

def body(+c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,m: Nat) -> W.Flow:
  G.start(A.after(5n,c),ls,ys,p,W.EmptyStack{},m)

def guard(+child: W.Code,+next: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {F.path(run(C.step(child,next),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Cmp.is_lt(Z.compare(j,0n)),W.Jump{1n,ls,R.state(ys)},
             F.path(body(C.step(child,next),ls,ys,W.get(ls,0n),m))) : W.Flow}:
  {==}

def frame(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = G.nodes(p)
  W.SetAt{16n,G.table(h),W.SetAt{10n,h,ls}}

def ready(+p: W.Slot,ls: W.Locals,j: Nat) -> W.Locals:
  W.SetAt{10n,G.field(G.table(G.nodes(p)),j),frame(p,ls)}

def check(+c: W.Code,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  G.start(A.after(22n,c),frame(p,ls),ys,v,W.EmptyStack{},m)

def load(+c: W.Code,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  G.start(A.after(30n,c),frame(p,ls),ys,v,G.base(G.table(G.nodes(p))),m)

def enter(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
          +m: Nat,+child: W.Code,+next: W.Code) ->
  {F.path(body(C.step(child,next),ls,ys,R.owner(a,xs),m)) ==
   F.path(check(C.step(child,next),R.owner(a,xs),ls,ys,W.get(ls,15n),m)) : W.Flow}:
  {==}

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
        +m: Nat,+child: W.Code,+next: W.Code,+j: Nat) ->
  {F.path(check(C.step(child,next),R.owner(a,xs),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(j,S.rows(xs)),W.Trap{},
             F.path(load(C.step(child,next),R.owner(a,xs),ls,ys,W.get(ls,15n),m))) : W.Flow}:
  {==}

def test(child: W.Code) -> W.Code:
  A.block(35n,C.body(child))

def advance(next: W.Code) -> W.Code:
  A.after(36n,C.step(W.End{},next))

def tested(child: W.Code,next: W.Code,+p: W.Slot,j: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  begin = R.start(ready(p,ls,j),ys)
  W.exec(advance(next),W.leave(W.exec(test(child),begin,m)),m)

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
         +m: Nat,+child: W.Code,+next: W.Code,+j: Nat) ->
  {F.path(load(C.step(child,next),R.owner(a,xs),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(j,S.rows(xs)),F.path(tested(child,next,R.owner(a,xs),j,ls,ys,m)),W.Trap{}) : W.Flow}:
  {==}

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +m: Nat,+child: W.Code,+next: W.Code,+j: Nat,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+cur: {W.get(ls,15n) == W.Long{j} : W.Slot}) ->
  {F.path(W.exec(C.step(child,next),R.start(ls,ys),m)) ==
   G.valid(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),W.Jump{1n,ls,R.state(ys)},
         F.path(tested(child,next,R.owner(a,xs),j,ls,ys,m))) : W.Flow}:
  +p = R.owner(a,xs)
  +op = C.step(child,next)
  +neg = Cmp.is_lt(Z.compare(j,0n))
  +sign = Z.compare(j,0n)
  +back : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +end = F.path(tested(child,next,p,j,ls,ys,m))
  +bound = Nat.cmp(j,S.rows(xs))
  +pass = F.path(load(op,p,ls,ys,W.get(ls,15n),m))
  +rhs = G.valid(sign,bound,back,end)
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{j},cur) :
    {F.path(run(op,ls,ys,_,m)) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(run(op,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,neg,back,F.path(body(op,ls,ys,W.get(ls,0n),m))),
    guard(child,next,ls,ys,j,m)) : {_ == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(W.Flow,neg,back,F.path(body(op,ls,ys,_,m))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(body(op,ls,ys,p,m)),F.path(check(op,p,ls,ys,W.get(ls,15n),m)),enter(a,xs,ys,ls,m,child,next)) :
    {Bool.pick(W.Flow,neg,back,_) == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{j},cur) :
    {Bool.pick(W.Flow,neg,back,F.path(check(op,p,ls,ys,_,m))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(check(op,p,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},pass),
    mid(a,xs,ys,ls,m,child,next,j)) : {Bool.pick(W.Flow,neg,back,_) == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{j},cur) :
    {Bool.pick(W.Flow,neg,back,Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},F.path(load(op,p,ls,ys,_,m)))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(load(op,p,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,Cmp.is_lt(bound),end,W.Trap{}),
    post(a,xs,ys,ls,m,child,next,j)) :
    {Bool.pick(W.Flow,neg,back,Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},_)) == rhs : W.Flow}
  {==}
