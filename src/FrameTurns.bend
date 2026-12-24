import Base
import ./CodeJoin.bend as J
import ./FrameMeets.bend as M
import ./FrameRule.bend as Q
import ./FrameSteps.bend as Y
import ./FrameText.bend as X
import ./LinkedGuard.bend as G
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./RegionRule.bend as RR
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Wasm.bend as W

# What the locals hold in every loop: receiver, key, the size so far in
# local c, the address of the type in local 7, and no caller frame.
type Regs is Data:
  Regs{own: W.Slot,key: W.Slot,acc: W.Slot,row: W.Slot,base: W.Locals}

def regs(+c: Nat,+ls: W.Locals) -> Regs:
  Regs{W.get(ls,0n),W.get(ls,1n),W.get(ls,c),W.get(ls,7n),W.shared(ls)}

def want(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat) -> Regs:
  Regs{R.owner(a,xs),W.Long{i},W.Long{w},Y.place(X.Types{},R.owner(a,xs),i),W.BaseLocals{}}

def Kept(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals) -> Data:
  {regs(c,ls) == want(a,xs,i,w) : Regs}

def own(r: Regs) -> W.Slot:
  match r:
    case Regs{x,_,_,_,_}: x

def key(r: Regs) -> W.Slot:
  match r:
    case Regs{_,x,_,_,_}: x

def acc(r: Regs) -> W.Slot:
  match r:
    case Regs{_,_,x,_,_}: x

def row(r: Regs) -> W.Slot:
  match r:
    case Regs{_,_,_,x,_}: x

def base(r: Regs) -> W.Locals:
  match r:
    case Regs{_,_,_,_,x}: x

def put(+v: Nat,r: Regs) -> Regs:
  match r:
    case Regs{x,y,_,z,b}: Regs{x,y,W.Long{v},z,b}

def is_own(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,c,ls)) -> {W.get(ls,0n) == R.owner(a,xs) : W.Slot}:
  %ok : {own(regs(c,ls)) == own(_) : W.Slot}
  {==}

def is_key(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,c,ls)) -> {W.get(ls,1n) == W.Long{i} : W.Slot}:
  %ok : {key(regs(c,ls)) == key(_) : W.Slot}
  {==}

def is_acc(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,c,ls)) -> {W.get(ls,c) == W.Long{w} : W.Slot}:
  %ok : {acc(regs(c,ls)) == acc(_) : W.Slot}
  {==}

def is_row(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,c,ls)) ->
  {W.get(ls,7n) == Y.place(X.Types{},R.owner(a,xs),i) : W.Slot}:
  %ok : {row(regs(c,ls)) == row(_) : W.Slot}
  {==}

def is_base(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+c: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,c,ls)) -> {W.shared(ls) == W.BaseLocals{} : W.Locals}:
  %ok : {base(regs(c,ls)) == base(_) : W.Locals}
  {==}

# A new size in its local keeps the rest.
def three(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+v: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,3n,ls)) -> Kept(a,xs,i,v,3n,W.SetAt{3n,W.Long{v},ls}):
  %ok : {put(v,regs(3n,ls)) == put(v,_) : Regs}
  {==}

def four(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+v: Nat,+ls: W.Locals,ok: Kept(a,xs,i,w,4n,ls)) -> Kept(a,xs,i,v,4n,W.SetAt{4n,W.Long{v},ls}):
  %ok : {put(v,regs(4n,ls)) == put(v,_) : Regs}
  {==}

# A nested search starts without a caller frame of its own.
def alone(+ls: W.Locals,ok: {W.shared(ls) == W.BaseLocals{} : W.Locals}) -> {W.shared(W.shared(ls)) == W.BaseLocals{} : W.Locals}:
  %Equal.sym(W.Locals,W.shared(ls),W.BaseLocals{},ok) : {W.shared(_) == W.BaseLocals{} : W.Locals}
  {==}

def Rule() -> Type:
  @+zs: U.Rows() -> @+j: Nat -> C.Reply

# What a linked search returns, on every later table.
def Answers(+c: W.Code,+a: R.ABI,+xs: U.Rows(),+m: Nat,-r: Rule()) -> Type:
  @+zs: U.Rows() -> @+j: Nat -> @+ls: W.Locals -> @+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals} -> @+length: K.Count(a,zs) ->
    {R.finish(W.limited(c,R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == RL.end(r(zs,j)) : W.Flow}

def Counts(+a: R.ABI,-r: Rule()) -> Type:
  @+zs: U.Rows() -> @+j: Nat -> @+length: K.Count(a,zs) -> M.Held(S.rows(R.initial(a)),r(zs,j))

# Behind each branch of the search there are only empty blocks.
def nest(n: Nat) -> M.Outer:
  match n:
    case 0n: M.Inside{W.End{},M.Top{}}
    case 1n+n: M.Inside{W.End{},nest(n)}

def settled(+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(nest(d),W.End{},M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,C.Width{w,zs}):
  match d:
    case 0n:
      M.ends(M.Top{},W.End{},ls,zs,m,n,R.owner(a,xs),i,C.Width{w,zs},
        M.shown(ls,R.owner(a,xs),i,zs,w,m,n,is_own(a,xs,i,w,3n,ls,kept),is_key(a,xs,i,w,3n,ls,kept),is_acc(a,xs,i,w,3n,ls,kept)))
    case 1n++d: M.ends(nest(d),W.End{},ls,zs,m,n,R.owner(a,xs),i,C.Width{w,zs},settled(d,a,xs,zs,i,w,ls,m,n,kept))

# A branch with an answer passes the code of the later branches.
def exits(+c: W.Code,+x: W.Code,+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(M.Inside{x,nest(1n+d)},c,W.Jump{1n,ls,R.state(zs)},m,n,R.owner(a,xs),i,C.Width{w,zs}):
  +p = R.owner(a,xs)
  +r : C.Reply = C.Width{w,zs}
  M.up(nest(1n+d),x,c,0n,ls,zs,m,n,p,i,r,M.out(nest(d),W.End{},x,ls,zs,m,n,p,i,r,settled(d,a,xs,zs,i,w,ls,m,n,kept)))

# The loops of a root, a record and a tuple end with such a branch.
def within(x: W.Code,d: Nat) -> M.Outer:
  M.Inside{W.End{},M.Inside{X.out(1n),M.Inside{x,nest(1n+d)}}}

def leaves(+c: W.Code,+x: W.Code,+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(within(x,d),c,W.Jump{1n,ls,R.state(zs)},m,n,R.owner(a,xs),i,C.Width{w,zs}):
  +p = R.owner(a,xs)
  +r : C.Reply = C.Width{w,zs}
  +o : M.Outer = M.Inside{x,nest(1n+d)}
  M.up(M.Inside{X.out(1n),o},W.End{},c,0n,ls,zs,m,n,p,i,r,M.out(o,X.out(1n),W.End{},ls,zs,m,n,p,i,r,exits(W.End{},x,d,a,xs,zs,i,w,ls,m,n,kept)))

def More() -> Type:
  @+w: Nat -> @+zs: U.Rows() -> C.Reply

# A test that skips the body of a visit.
def skip(+b: Bool,+o: M.Outer,+t: W.Code,+c: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-u: C.Reply,-v: C.Reply,
         yes: M.Meets(M.Inside{t,o},c,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,u),no: M.Meets(o,t,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,v)) ->
  M.Meets(M.Inside{t,o},c,M.leave(Bool.not(b),ls,ys),m,n,p,i,Bool.pick(C.Reply,b,u,v)):
  match b:
    case True{}: yes
    case False{}: M.out(o,t,c,ls,ys,m,n,p,i,v,no)

# A link is a signed 32-bit word. Its sign ends the loop.
def head() -> W.Code:
  X.ended(W.End{})

def quit(b: Bool,+ls: W.Locals,+ys: U.Rows()) -> W.Flow:
  Bool.pick(W.Flow,b,W.Jump{1n,ls,R.state(ys)},M.run(ls,ys,W.EmptyStack{}))

def tail_of(v: W.Slot,ls: W.Locals,ys: U.Rows(),m: Nat,n: Nat) -> W.Flow:
  W.limited(W.Step{W.False32{},W.Step{W.LtS32{},W.Step{W.BrIf{1n},W.End{}}}},W.push(v,ls,W.EmptyStack{},R.state(ys)),m,n)

def ended(+l: Nat,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,cur: {W.get(ls,8n) == W.Full32{l} : W.Slot}) ->
  {F.path(W.limited(head(),M.run(ls,ys,W.EmptyStack{}),m,n)) == quit(Cmp.is_lt(Z.compare(Y.wide(l),0n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,8n),W.Full32{l},cur) : {F.path(tail_of(_,ls,ys,m,n)) == quit(Cmp.is_lt(Z.compare(Y.wide(l),0n)),ls,ys) : W.Flow}
  %G.zero(l) : {F.path(tail_of(W.Full32{l},ls,ys,m,n)) == quit(Cmp.is_lt(_),ls,ys) : W.Flow}
  {==}

# Adding a size to the one so far.
def pair(w: Nat,acc: Nat) -> W.Stack:
  W.Push{W.Long{w},W.Push{W.Long{acc},W.EmptyStack{}}}

def last(f: W.Flow,m: Nat,n: Nat) -> W.Flow:
  W.limited(X.set(3n,W.End{}),f,m,n)

def summed(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+w: Nat,+acc: Nat,+ls: W.Locals,+m: Nat,+n: Nat,own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(X.keep(),M.run(ls,zs,pair(w,acc)),m,n)) == M.run(W.SetAt{3n,W.Long{S.sum(64n,acc,w)},ls},zs,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),own) :
    {F.path(last(W.add64(acc,w,_,ls,W.EmptyStack{},R.state(zs)),m,n)) == M.run(W.SetAt{3n,W.Long{S.sum(64n,acc,w)},ls},zs,W.EmptyStack{}) : W.Flow}
  {==}

# The rule of the search below, and of the loop behind one visit.
def child(+sub: S.Schedule,+m: Nat,+xs: U.Rows()) -> Rule():
  +zs => +j => Q.run(sub,K.mode(m),Q.Owner{},xs,zs,D.At{j},0n)

def later(+rest: S.Schedule,+m: Nat,+g: Q.Group,+xs: U.Rows()) -> Q.Rest():
  +zs => +at => +w => Q.run(rest,K.mode(m),g,xs,zs,at,w)

# One visit of any loop, with its rule opened once. The mode stays a
# variable here, so that the checker compares no arithmetic.
def opened(+check: U.Mode,+g: Q.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat) -> C.Reply:
  +row = S.row_at(xs,j)
  Bool.pick(C.Reply,Cmp.is_ge(Z.compare(j,0n)),Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
    RR.onward(Bool.pick(C.Reply,Q.active(g,row),
        Q.combine(U.policy(check),g,ys,D.wide(row,10n),w,Q.run(sub,check,Q.Owner{},xs,ys,D.At{D.wide(row,10n)},0n)),C.Width{w,ys}),row,
      +zs => +at => +v => Q.run(rest,check,g,xs,zs,at,v)),C.Failed{}),C.Width{w,ys})

def opens(+check: U.Mode,+g: Q.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat) ->
  {Q.run(S.Visit{sub,rest},check,g,xs,ys,D.At{j},w) == opened(check,g,sub,rest,xs,ys,j,w) : C.Reply}:
  {==}
