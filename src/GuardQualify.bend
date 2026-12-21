import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardScanCode.bend as C
import ./GuardKind.bend as K
import ./GuardDeclare.bend as H

# Stop the prefix at the entry to the field loop. A rejected guard
# jumps over the loop with the live table and the initial false bit.
def prefix(child: W.Code) -> W.Code:
  A.take(135n,C.body(child,C.scan()),W.End{})

def test() -> W.Code:
  A.take(95n,A.after(40n,C.decision()),W.End{})

def branch(child: W.Code) -> W.Code:
  W.If32{C.check(child),W.Step{W.False32{},W.End{}},test()}

def bit(ls: W.Locals,ys: List<&2,List<&2,Nat>>,b: Bool) -> W.Flow:
  W.push(W.Flag{b},ls,W.EmptyStack{},R.state(ys))

def grade(ls: W.Locals,r: D.Reply) -> W.Flow:
  match r:
    case D.Failed{}: W.Trap{}
    case D.Sized{c,ys}: bit(ls,ys,Nat.is_eq(D.size(c),1n))

def jump(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,ls,R.state(ys)}

def next(p: W.Slot,xs: List<&2,List<&2,Nat>>,i: Nat,+ls: W.Locals,r: D.Reply) -> W.Flow:
  match r:
    case D.Failed{}: W.Trap{}
    case D.Sized{c,+ys}:
      Bool.pick(W.Flow,Nat.is_eq(D.size(c),1n),H.target(xs,ys,H.tables(p,ls),H.declaration(ys,i)),jump(ls,ys))

def route(p: W.Slot,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,+ls: W.Locals,r: D.Reply,kind: Bool) -> W.Flow:
  Bool.pick(W.Flow,kind,next(p,xs,i,ls,r),jump(ls,ys))

def follow(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+r: D.Reply,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(test(),grade(ls,r),m)) == next(R.owner(a,xs),xs,i,ls,r) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: {==}
    case D.Sized{D.Class2{},ys}: {==}
    case D.Sized{D.Class1{},ys}: H.simulate(a,xs,ys,i,ls,m,owner,key,inside)

def outcome(+ls: W.Locals,+r: D.Reply,+f: W.Flow,same: {F.path(f) == grade(ls,r) : W.Flow}) ->
  {F.path(W.leave(f)) == grade(ls,r) : W.Flow}:
  match r:
    case D.Failed{}: F.leave(f,W.Trap{},same)
    case D.Sized{c,ys}: F.leave(f,bit(ls,ys,Nat.is_eq(D.size(c),1n)),same)

def check(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+child: W.Code,+r: D.Reply,+kind: Bool,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          ok: {F.path(W.exec(C.check(child),R.start(ls,R.initial(a)),m)) == grade(ls,r) : W.Flow}) ->
  {F.path(W.exec(branch(child),bit(ls,R.initial(a),kind),m)) ==
   route(R.owner(a,xs),xs,R.initial(a),i,ls,r,kind) : W.Flow}:
  match kind:
    case False{}: {==}
    case True{}:
      +f = W.exec(C.check(child),R.start(ls,R.initial(a)),m)
      Equal.trans(W.Flow,F.path(W.exec(test(),W.leave(f),m)),F.path(W.exec(test(),grade(ls,r),m)),
        next(R.owner(a,xs),xs,i,ls,r),F.exec(test(),W.leave(f),m,grade(ls,r),outcome(ls,r,f,ok)),
        follow(a,xs,i,ls,m,r,owner,key,inside))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,+child: W.Code,+r: D.Reply,
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            ok: {F.path(W.exec(C.check(child),R.start(K.ready(R.owner(a,xs),ls),R.initial(a)),m)) ==
                grade(K.ready(R.owner(a,xs),ls),r) : W.Flow}) ->
  {F.path(W.exec(prefix(child),R.start(ls,R.initial(a)),m)) ==
   route(R.owner(a,xs),xs,R.initial(a),i,K.ready(R.owner(a,xs),ls),r,K.kind(R.initial(a),i)) : W.Flow}:
  +p = R.owner(a,xs)
  +ys = R.initial(a)
  +t = K.ready(p,ls)
  +k = K.kind(ys,i)
  +f = R.start(ls,ys)
  +b = branch(child)
  +h = W.exec(K.code(),f,m)
  +out = route(p,xs,ys,i,t,r,k)
  %Equal.sym(W.Flow,W.exec(prefix(child),f,m),W.exec(b,h,m),J.compose(J.prefix(K.code()),b,f,m)) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,F.path(W.exec(b,h,m)),F.path(W.exec(b,K.tested(ys,t,i),m)),out,
    F.exec(b,h,m,K.tested(ys,t,i),K.simulate(a,xs,i,ls,m,owner,key,inside)),
    check(a,xs,i,t,m,child,r,k,owner,key,inside,ok))
