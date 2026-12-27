import Base
import ./FlatScanFlow.bend as F
import ./FlatScanGate.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRule.bend as G
import ./FlatScanStep.bend as L
import ./FlatScanTarget.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as T
import ./Wasm.bend as W

type Code is Data:
  Bodies{image: W.Code,fixed: W.Code,width: W.Code,frame: W.Code}

def ops(c: Code) -> W.Code:
  match c:
    case Bodies{im,fx,wd,fr}: Q.ops(im,fx,wd,fr)

def child(c: Code) -> W.Code:
  match c:
    case Bodies{im,fx,wd,fr}: im

def stage(+c: Code,h: R.ABI,xs: T.Rows(),ys: T.Rows(),i: Nat,j: Nat,b: Bool,ls: W.Locals,m: Nat) -> F.View:
  P.stage(P.after_image(ops(c)),child(c),h,xs,ys,i,j,b,ls,m)

def Returns(code: W.Code,p: W.Slot,ys: T.Rows(),k: Nat,ls: W.Locals,m: Nat,v: W.Slot,zs: T.Rows()) -> Type:
  {R.finish(P.child(code,p,ys,k,ls,m)) == F.result(v,zs) : W.Flow}

# Require only the bodies actually selected by the rule. In particular,
# the frame comparison is made on d and must use its current extent.
def Replies(im: W.Code,fx: W.Code,wd: W.Code,fr: W.Code,+p: W.Slot,ys: T.Rows(),+k: Nat,
            +ls: W.Locals,+m: Nat,len: Nat,r: G.Calls) -> Type:
  match r:
    case G.Failed{}: Empty
    case G.Image{a}:
      Returns(im,p,ys,k,ls,m,W.Flag{True{}},a)
    case G.Unfixed{+a,b}:
      Returns(im,p,ys,k,ls,m,W.Flag{False{}},a) &
      Returns(fx,p,a,k,ls,m,W.Flag{False{}},b)
    case G.Region{+a,+b,+w,c}:
      Returns(im,p,ys,k,ls,m,W.Flag{False{}},a) &
      Returns(fx,p,a,k,ls,m,W.Flag{True{}},b) &
      Returns(wd,p,b,k,ls,m,W.Long{w},c) & {Nat.is_ne(w,0n) == True{} : Bool}
    case G.Frame{+a,+b,+c,w,+d}:
      Returns(im,p,ys,k,ls,m,W.Flag{False{}},a) &
      Returns(fx,p,a,k,ls,m,W.Flag{True{}},b) &
      Returns(wd,p,b,k,ls,m,W.Long{0n},c) &
      Returns(fr,p,c,k,ls,m,W.Long{w},d) & {S.rows(d) == len : Nat}

def Requires(c: Code,+h: R.ABI,+xs: T.Rows(),ys: T.Rows(),j: Nat,ls: W.Locals,m: Nat,r: G.Calls) -> Type:
  match c:
    case Bodies{im,fx,wd,fr}:
      Replies(im,fx,wd,fr,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m,S.rows(R.initial(h)),r)

def Agree(c: Code,+h: R.ABI,+xs: T.Rows(),ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,ls: W.Locals,m: Nat,r: G.Calls) -> Type:
  +n = P.row(xs,j)
  {stage(c,h,xs,ys,i,j,b,ls,m) ==
   A.signal(P.owner(h,xs),i,G.decide(D.wide(n,10n),S.cell(n,6n),b,r)) : F.View}

def compare(+inside: Bool,+equal: Bool,+p: W.Slot,+i: Nat,+n: Nat,+b: Bool,+ys: T.Rows()) ->
  {Bool.pick(F.View,inside,Bool.pick(F.View,Bool.not(Bool.not(equal)),
    F.back(p,i,n,True{},ys),F.exit(p,i,n,b,False{},ys)),F.FlatFault{}) ==
   A.signal(p,i,Bool.pick(G.Action,inside,Bool.pick(G.Action,equal,G.More{n,True{},ys},
     G.Finished{n,b,False{},ys}),G.Fault{})) : F.View}:
  match inside equal:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def size(+h: R.ABI,+xs: T.Rows(),+zs: T.Rows(),+i: Nat,+j: Nat,+b: Bool,+w: Nat,
         len: {S.rows(zs) == S.rows(R.initial(h)) : Nat}) ->
  {L.compare(h,xs,zs,i,j,b,w) ==
   A.signal(P.owner(h,xs),i,G.compare(S.cell(P.row(xs,j),6n),b,zs,D.wide(P.row(xs,j),10n),w)) : F.View}:
  +n = S.cell(P.row(xs,j),6n)
  +k = D.wide(P.row(xs,j),10n)
  +e = P.element(zs,k)
  +eq = Nat.is_eq(w,S.cell(S.row_at(zs,e),7n))
  +v = Bool.pick(F.View,Bool.not(Bool.not(eq)),L.pass(h,xs,i,j,zs),L.fail(h,xs,i,j,b,zs))
  +rhs = A.signal(P.owner(h,xs),i,G.compare(n,b,zs,k,w))
  %len : {P.checked(e,_,v) == rhs : F.View}
  Equal.trans(F.View,P.checked(e,S.rows(zs),v),Bool.pick(F.View,Nat.is_lt(e,S.rows(zs)),v,F.FlatFault{}),
    rhs,A.bound(Nat.cmp(e,S.rows(zs)),v),compare(Nat.is_lt(e,S.rows(zs)),eq,P.owner(h,xs),i,n,b,zs))

def path(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),
         +i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,+r: G.Calls,
         required: Requires(Bodies{im,fx,wd,fr},h,xs,ys,j,ls,m,r)) ->
  Agree(Bodies{im,fx,wd,fr},h,xs,ys,i,j,b,ls,m,r):
  match r:
    case G.Failed{}: Empty.absurd(Agree(Bodies{im,fx,wd,fr},h,xs,ys,i,j,b,ls,m,G.Failed{}),required)
    case G.Image{+a}: L.image_step(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m,True{},a,required)
    case G.Unfixed{+a,+z}:
      (image,fixed) = required
      +start = stage(Bodies{im,fx,wd,fr},h,xs,ys,i,j,b,ls,m)
      %L.fixed_step(im,fx,wd,fr,h,xs,a,i,j,b,ls,m,False{},z,fixed) : {start == _ : F.View}
      L.image_step(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m,False{},a,image)
    case G.Region{+a,+z,+w,+d}:
      (image,fixed,width,nonzero) = required
      +start = stage(Bodies{im,fx,wd,fr},h,xs,ys,i,j,b,ls,m)
      +next = P.stage(P.after_frame(Q.ops(im,fx,wd,fr)),fr,h,xs,d,i,j,b,ls,m)
      %nonzero : {start == Bool.pick(F.View,_,L.fail(h,xs,i,j,b,d),next) : F.View}
      %L.width_step(im,fx,wd,fr,h,xs,z,i,j,b,ls,m,w,d,width) : {start == _ : F.View}
      %L.fixed_step(im,fx,wd,fr,h,xs,a,i,j,b,ls,m,True{},z,fixed) : {start == _ : F.View}
      L.image_step(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m,False{},a,image)
    case G.Frame{+a,+z,+c,+w,+d}:
      (image,fixed,width,frame,len) = required
      +start = stage(Bodies{im,fx,wd,fr},h,xs,ys,i,j,b,ls,m)
      %size(h,xs,d,i,j,b,w,len) : {start == _ : F.View}
      %L.frame_step(im,fx,wd,fr,h,xs,c,i,j,b,ls,m,w,d,frame) : {start == _ : F.View}
      %L.width_step(im,fx,wd,fr,h,xs,z,i,j,b,ls,m,0n,c,width) : {start == _ : F.View}
      %L.fixed_step(im,fx,wd,fr,h,xs,a,i,j,b,ls,m,True{},z,fixed) : {start == _ : F.View}
      L.image_step(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m,False{},a,image)

def apply(+c: Code,+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
          +r: G.Calls,required: Requires(c,h,xs,ys,j,ls,m,r)) ->
  Agree(c,h,xs,ys,i,j,b,ls,m,r):
  match c:
    case Bodies{+im,+fx,+wd,+fr}: path(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m,r,required)

def Selected(check: T.Mode,c: Code,h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+j: Nat,ls: W.Locals,m: Nat,r: G.Route) -> Type:
  match r:
    case G.Reference{}: Requires(c,h,xs,ys,j,ls,m,G.calls(check,xs,ys,D.wide(P.row(xs,j),10n)))
    case _: Unit

def select(+check: T.Mode,+c: Code,+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,
           +ls: W.Locals,+m: Nat,+r: G.Route,required: Selected(check,c,h,xs,ys,j,ls,m,r)) ->
  {A.path(h,xs,ys,i,j,b,r,stage(c,h,xs,ys,i,j,b,ls,m)) ==
   A.signal(P.owner(h,xs),i,G.select(check,xs,ys,j,b,r)) : F.View}:
  match r:
    case G.Invalid{}: {==}
    case G.EndScan{}: {==}
    case G.Skip{}: {==}
    case G.Stop{}: {==}
    case G.Reference{}: apply(c,h,xs,ys,i,j,b,ls,m,G.calls(check,xs,ys,D.wide(P.row(xs,j),10n)),required)

def step(+c: Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,
         +ls: W.Locals,+m: Nat,len: {S.rows(ys) == S.rows(R.initial(h)) : Nat},
         required: Selected(check,c,h,xs,ys,j,ls,m,G.route(xs,ys,j))) ->
  {F.view(W.iteration(ops(c),P.regs(P.owner(h,xs),i,j,b,ls),R.state(ys),m)) ==
   A.signal(P.owner(h,xs),i,G.step(check,xs,ys,j,b)) : F.View}:
  match c:
    case Bodies{+im,+fx,+wd,+fr}:
      +c : Code = Bodies{im,fx,wd,fr}
      +f = F.view(W.iteration(ops(c),P.regs(P.owner(h,xs),i,j,b,ls),R.state(ys),m))
      +v = stage(c,h,xs,ys,i,j,b,ls,m)
      %select(check,c,h,xs,ys,i,j,b,ls,m,G.route(xs,ys,j),required) : {f == _ : F.View}
      %A.step(h,xs,ys,i,j,b,v,len) : {f == _ : F.View}
      P.actual(im,fx,wd,fr,h,xs,ys,i,j,b,ls,m)
