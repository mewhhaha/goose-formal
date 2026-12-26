import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./CodeSplit.bend as A
import ./FlatScanFlow.bend as F
import ./FlatScanTarget.bend as Q

# Explicit projection for the flat loop. The child contracts below operate on
# these same headers and on the current Revising state, never on a fresh copy.
def links(h: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{R.addr(h,1n),64n,W.ReadOnly{Q.nodes()},xs}

def table(+h: R.ABI) -> W.Slot:
  W.Rows{R.addr(h,3n),180n,Q.types(),R.initial(h)}

def owner(+h: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Record{R.addr(h,0n),0n,W.Cell{16n,W.Header{R.addr(h,2n),links(h,xs)},
    W.Cell{20n,W.Header{R.addr(h,4n),table(h)},W.Unknown{}}}}

def regs(p: W.Slot,i: Nat,j: Nat,b: Bool,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,W.Flag{b},
    W.SetAt{5n,W.Full32{j},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}}}}}}}

def row(xs: List<&2,List<&2,Nat>>,j: Nat) -> List<&2,Nat>:
  S.row_at(xs,S.link(True{},j))

def ready(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals) -> W.Locals:
  +k = D.wide(row(xs,j),10n)
  +n = S.link(True{},j)
  +rs = regs(owner(h,xs),i,j,b,ls)
  +header : W.Slot = W.Header{R.addr(h,2n),links(h,xs)}
  +ptr = W.row_pointer(R.addr(h,1n),64n,Q.nodes(),xs,n)
  +ns : W.Locals = W.SetAt{9n,ptr,W.SetAt{12n,W.Long{n},W.SetAt{11n,links(h,xs),W.SetAt{9n,header,rs}}}}
  +advance : W.Locals = W.SetAt{5n,W.Full32{S.cell(row(xs,j),6n)},ns}
  W.SetAt{9n,W.Existing{k,W.RowData{180n,Q.types()},0n},W.SetAt{12n,W.Long{k},
    W.SetAt{11n,table(h),W.SetAt{10n,W.Header{R.addr(h,4n),table(h)},advance}}}}

def element(ys: List<&2,List<&2,Nat>>,k: Nat) -> Nat:
  S.cell(S.row_at(ys,k),1n)

def child(c: W.Code,p: W.Slot,+ys: List<&2,List<&2,Nat>>,k: Nat,ls: W.Locals,m: Nat) -> W.Flow:
  W.iteration(c,K.params(False{},p,element(ys,k),W.shared(ls)),R.state(ys),m)

def decision(code: W.Code) -> W.Code:
  A.block(90n,code)

def reference(code: W.Code) -> W.Code:
  A.block(0n,decision(code))

def image_test(code: W.Code) -> W.Code:
  A.block(37n,reference(code))

def yes(code: W.Code) -> W.Code:
  match code:
    case W.If32{y,n,t}: y
    case _: W.End{}

def no(code: W.Code) -> W.Code:
  match code:
    case W.If32{y,n,t}: n
    case _: W.End{}

def fixed_test(code: W.Code) -> W.Code:
  yes(A.after(13n,image_test(code)))

def common(+c: W.Code) -> F.Context:
  F.FlatClose{F.FlatNext{A.after(38n,reference(c)),F.FlatClose{F.FlatNext{A.after(1n,decision(c)),
    F.FlatClose{F.FlatNext{A.after(91n,c),F.FlatDone{}}}}}}}

def after_image(+c: W.Code) -> F.Context:
  F.FlatNext{A.after(12n,image_test(c)),common(c)}

def finish(+c: W.Code) -> F.Context:
  F.FlatClose{F.FlatNext{A.after(14n,image_test(c)),common(c)}}

def after_fixed(+c: W.Code) -> F.Context:
  F.FlatNext{A.after(12n,fixed_test(c)),finish(c)}

def after_width(+c: W.Code) -> F.Context:
  F.FlatNext{A.after(12n,no(A.after(13n,fixed_test(c)))),F.FlatClose{F.FlatNext{A.after(14n,fixed_test(c)),finish(c)}}}

def after_frame(+c: W.Code) -> F.Context:
  F.FlatNext{A.after(12n,no(A.after(14n,fixed_test(c)))),F.FlatClose{finish(c)}}

def checked(+k: Nat,+n: Nat,v: F.View) -> F.View:
  Bool.pick(F.View,Nat.is_ge(k,n),F.FlatFault{},Bool.pick(F.View,Nat.is_lt(k,n),v,F.FlatFault{}))

def choose(+t: List<&2,Nat>,+keep: F.View,stop: F.View,active: F.View) -> F.View:
  +other = Bool.pick(F.View,Nat.is_eq(S.cell(t,0n),3n),keep,Bool.pick(F.View,Nat.is_eq(S.cell(t,0n),2n),keep,stop))
  Bool.pick(F.View,Nat.is_ne(S.cell(t,0n),7n),other,
    Bool.pick(F.View,Cmp.is_lt(Z.compare(S.cell(t,11n),0n)),other,
    Bool.pick(F.View,Cmp.is_lt(Z.compare(S.cell(t,13n),0n)),other,active)))

def step(+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,active: F.View) -> F.View:
  +p = owner(h,xs)
  +n = S.cell(row(xs,j),6n)
  +k = D.wide(row(xs,j),10n)
  +keep = F.back(p,i,n,b,ys)
  Bool.pick(F.View,Cmp.is_lt(Z.compare32(j,0n)),F.exit(p,i,j,b,True{},ys),
    checked(S.link(True{},j),S.rows(xs),Bool.pick(F.View,D.active(row(xs,j)),
      checked(k,S.rows(R.initial(h)),choose(S.row_at(ys,k),keep,F.exit(p,i,n,b,False{},ys),active)),keep)))

def stage(ctx: F.Context,body: W.Code,+h: R.ABI,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat) -> F.View:
  F.see(ctx,W.resume(child(body,owner(h,xs),ys,D.wide(row(xs,j),10n),ls,m),ready(h,xs,i,j,b,ls)),m)

def actual(+image: W.Code,+fixed: W.Code,+width: W.Code,+frame: W.Code,+h: R.ABI,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,+m: Nat) ->
  {F.view(W.iteration(Q.ops(image,fixed,width,frame),regs(owner(h,xs),i,j,b,ls),R.state(ys),m)) ==
   step(h,xs,ys,i,j,b,stage(after_image(Q.ops(image,fixed,width,frame)),image,h,xs,ys,i,j,b,ls,m)) : F.View}:
  {==}
