import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./FlatScanFlow.bend as F
import ./FlatScanPath.bend as P
import ./FlatScanTarget.bend as Q

# Each lemma is conditional only on the selected child's actual execution.
# A short-circuit leaves the other bodies arbitrary and consumes no result.
def pass(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,i: Nat,j: Nat,ys: List<&2,List<&2,Nat>>) -> F.View:
  F.back(P.owner(h,xs),i,S.cell(P.row(xs,j),6n),True{},ys)

def fail(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,i: Nat,j: Nat,b: Bool,ys: List<&2,List<&2,Nat>>) -> F.View:
  F.exit(P.owner(h,xs),i,S.cell(P.row(xs,j),6n),b,False{},ys)

def compare(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,w: Nat) -> F.View:
  +element = P.element(zs,D.wide(P.row(xs,j),10n))
  P.checked(element,S.rows(R.initial(h)),
    Bool.pick(F.View,Bool.not(Nat.is_ne(w,S.cell(S.row_at(zs,element),7n))),pass(h,xs,i,j,zs),fail(h,xs,i,j,b,zs)))

def image_step(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
           +v: Bool,+zs: List<&2,List<&2,Nat>>,
           ok: {R.finish(P.child(image,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m)) ==
                F.result(W.Flag{v},zs) : W.Flow}) ->
  {P.stage(P.after_image(Q.ops(image,fixed,width,frame)),image,h,xs,ys,i,j,b,ls,m) ==
   Bool.pick(F.View,Bool.not(v),
      P.stage(P.after_fixed(Q.ops(image,fixed,width,frame)),fixed,h,xs,zs,i,j,b,ls,m),pass(h,xs,i,j,zs)) : F.View}:
  F.use(P.after_image(Q.ops(image,fixed,width,frame)),
    P.child(image,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m),P.ready(h,xs,i,j,b,ls),m,W.Flag{v},zs,ok)

def fixed_step(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
           +v: Bool,+zs: List<&2,List<&2,Nat>>,
           ok: {R.finish(P.child(fixed,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m)) ==
                F.result(W.Flag{v},zs) : W.Flow}) ->
  {P.stage(P.after_fixed(Q.ops(image,fixed,width,frame)),fixed,h,xs,ys,i,j,b,ls,m) ==
   Bool.pick(F.View,Bool.not(v),fail(h,xs,i,j,b,zs),
      P.stage(P.after_width(Q.ops(image,fixed,width,frame)),width,h,xs,zs,i,j,b,ls,m)) : F.View}:
  F.use(P.after_fixed(Q.ops(image,fixed,width,frame)),
    P.child(fixed,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m),P.ready(h,xs,i,j,b,ls),m,W.Flag{v},zs,ok)

def width_step(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
           +v: Nat,+zs: List<&2,List<&2,Nat>>,
           ok: {R.finish(P.child(width,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m)) ==
                F.result(W.Long{v},zs) : W.Flow}) ->
  {P.stage(P.after_width(Q.ops(image,fixed,width,frame)),width,h,xs,ys,i,j,b,ls,m) ==
   Bool.pick(F.View,Nat.is_ne(v,0n),fail(h,xs,i,j,b,zs),
      P.stage(P.after_frame(Q.ops(image,fixed,width,frame)),frame,h,xs,zs,i,j,b,ls,m)) : F.View}:
  F.use(P.after_width(Q.ops(image,fixed,width,frame)),
    P.child(width,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m),P.ready(h,xs,i,j,b,ls),m,W.Long{v},zs,ok)

def frame_step(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
           +v: Nat,+zs: List<&2,List<&2,Nat>>,
           ok: {R.finish(P.child(frame,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m)) ==
                F.result(W.Long{v},zs) : W.Flow}) ->
  {P.stage(P.after_frame(Q.ops(image,fixed,width,frame)),frame,h,xs,ys,i,j,b,ls,m) ==
   compare(h,xs,zs,i,j,b,v) : F.View}:
  F.use(P.after_frame(Q.ops(image,fixed,width,frame)),
    P.child(frame,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m),P.ready(h,xs,i,j,b,ls),m,W.Long{v},zs,ok)

# Compose the longest selected path. Earlier exits, pad skips, scalar cases
# and both table bounds are retained by P.step. Each premise re-reads the
# element using the preceding call's output, including the final comparison.
def through_frame(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
                  +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat,
                  +a1: List<&2,List<&2,Nat>>,+a2: List<&2,List<&2,Nat>>,+a3: List<&2,List<&2,Nat>>,+a4: List<&2,List<&2,Nat>>,+w: Nat,
                  im: {R.finish(P.child(image,P.owner(h,xs),ys,D.wide(P.row(xs,j),10n),ls,m)) ==
                       F.result(W.Flag{False{}},a1) : W.Flow},
                  fx: {R.finish(P.child(fixed,P.owner(h,xs),a1,D.wide(P.row(xs,j),10n),ls,m)) ==
                       F.result(W.Flag{True{}},a2) : W.Flow},
                  wd: {R.finish(P.child(width,P.owner(h,xs),a2,D.wide(P.row(xs,j),10n),ls,m)) ==
                       F.result(W.Long{0n},a3) : W.Flow},
                  fr: {R.finish(P.child(frame,P.owner(h,xs),a3,D.wide(P.row(xs,j),10n),ls,m)) ==
                       F.result(W.Long{w},a4) : W.Flow}) ->
  {F.view(W.iteration(Q.ops(image,fixed,width,frame),P.regs(P.owner(h,xs),i,j,b,ls),R.state(ys),m)) ==
   P.step(h,xs,ys,i,j,b,compare(h,xs,a4,i,j,b,w)) : F.View}:
  +start = F.view(W.iteration(Q.ops(image,fixed,width,frame),P.regs(P.owner(h,xs),i,j,b,ls),R.state(ys),m))
  %frame_step(image,fixed,width,frame,h,xs,a3,i,j,b,ls,m,w,a4,fr) :
    {start == P.step(h,xs,ys,i,j,b,_) : F.View}
  %width_step(image,fixed,width,frame,h,xs,a2,i,j,b,ls,m,0n,a3,wd) :
    {start == P.step(h,xs,ys,i,j,b,_) : F.View}
  %fixed_step(image,fixed,width,frame,h,xs,a1,i,j,b,ls,m,True{},a2,fx) :
    {start == P.step(h,xs,ys,i,j,b,_) : F.View}
  %image_step(image,fixed,width,frame,h,xs,ys,i,j,b,ls,m,False{},a1,im) :
    {start == P.step(h,xs,ys,i,j,b,_) : F.View}
  P.actual(image,fixed,width,frame,h,xs,ys,i,j,b,ls,m)
