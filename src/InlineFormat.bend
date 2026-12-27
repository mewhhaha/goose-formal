import Base
import ./Bounds.bend as B
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def maximum(b: Bool,+x: Nat) ->
  G.Le(S.count(T.text(b,S.digits_of(20n,F.absolute(64n,b,x)))),21n):
  match b:
    case True{}: T.limit(S.difference(64n,0n,x))
    case False{}: B.weaken(S.count(S.digits_of(20n,x)),21n,T.limit(x))

def space(+x: Nat,+len: Nat,+cap: Nat,fit: G.Le(Nat.add(len,21n),cap)) ->
  G.Le(Nat.add(len,S.count(S.signed_digits(x))),cap):
  +b = Z.high(63n,x)
  short : G.Le(S.count(S.signed_digits(x)),21n) =
    %F.signed(64n,b,x) : G.Le(S.count(_),21n)
    maximum(b,x)
  +n = S.count(S.signed_digits(x))
  G.chain(Nat.add(len,n),Nat.add(len,21n),cap,G.left(len,n,21n,short),fit)

# Neither the temporary holding the end address nor the output pointer
# is overwritten by a turn or by the optional '-' store.
def addressed(+i: Nat,+u: Nat,+end: Nat,+ls: W.Locals,ui: F.different(u,i)) ->
  {W.get(F.saved(i,u,end,ls),u) == W.Frame{end} : W.Slot}:
  +ns : W.Locals = W.SetAt{u,W.Frame{end},ls}
  Equal.trans(W.Slot,W.get(F.saved(i,u,end,ls),u),W.get(ns,u),W.Frame{end},
    I.skip(i,u,ns,W.Frame{end},ui),I.same(u,W.Frame{end},ls))

def read(+wide: Bool,+i: Nat,+j: Nat,+k: Nat,+base: W.Locals,+ls: W.Locals,+w: W.Slot,
         prior: I.tracked(wide,i,j,base,ls),ki: F.different(k,i),kj: F.different(k,j),
         eq: {W.get(base,k) == w : W.Slot}) ->
  {W.get(ls,k) == w : W.Slot}:
  Equal.trans(W.Slot,W.get(ls,k),W.get(base,k),w,
    T.other(i,j,k,base,ls,I.visible(wide,i,j,base,ls,prior),ki,kj),eq)

def buffer(sp: W.Slot,xs: List<&2,Nat>,+ys: List<&2,Nat>,cap: Nat) -> I.Buffer:
  I.Output{sp,xs,ys,S.count(ys),S.count(ys),cap}

# Expose the exact new output, frame bytes and surviving locals. In
# particular the continuation can read unrelated locals a second time.
def Appended(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+u: Nat,+base: W.Locals,+tail: W.Code,
             +sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,+end: Nat,+mem: W.Locals,
             +data: List<&2,Nat>,+m: Nat,v: S.Value) -> Type:
  (&at:Nat -> (&ls:W.Locals ->
    {v == R.after(p,r,tail,T.run(X.saved(u,S.count(data),ls),
      A.complete(sp,xs,S.concat(ys,data),cap,top,D.digits(data,at,mem))),m) : S.Value} &
    {Nat.add(S.count(data),at) == end : Nat} &
    {W.get(ls,i) == W.Frame{at} : W.Slot} & {W.get(ls,j) == I.slot(wide,0n) : W.Slot} &
    I.tracked(wide,i,j,base,ls)))

def finish(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+u: Nat,+v: Nat,+base: W.Locals,
           +op: W.Instr,+line: W.Slot,+id: W.Immediate,+body: W.Code,+rest: W.Code,+tail: W.Code,
           +ptr: Nat,+m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,
           +end: Nat,+mem: W.Locals,+data: List<&2,Nat>,+answer: S.Value,
           +ui: F.different(u,i),uj: F.different(u,j),vi: F.different(v,i),vj: F.different(v,j),uv: F.different(u,v),
           last: {W.get(base,u) == W.Frame{end} : W.Slot},output: {W.get(base,v) == A.out(ptr,xs,cap) : W.Slot},
           literal: X.Literal(op,line),proof: A.Helper(body,rest),
           room: G.Le(end,top),fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap),
           ok: T.Spelled(wide,p,r,i,j,base,X.finish(i,u,v,op,id,body,tail),buffer(sp,xs,ys,cap),
                         top,end,mem,data,m,answer)) ->
  Appended(wide,p,r,i,j,u,base,tail,sp,xs,ys,cap,top,end,mem,data,m,answer):
  (+at,+ls,done,+span,+pos,num,prior) = ok
  +track : I.tracked(wide,i,j,base,ls) = prior
  +table = D.digits(data,at,mem)
  +sent = T.run(X.saved(u,S.count(data),ls),A.complete(sp,xs,S.concat(ys,data),cap,top,table))
  +next = X.finish(i,u,v,op,id,body,tail)
  +start = T.run(ls,A.complete(sp,xs,ys,cap,top,table))
  (at,ls,Equal.trans(S.Value,answer,R.after(p,r,next,start,m),R.after(p,r,tail,sent,m),done,
    X.copy(p,r,i,u,v,op,line,id,body,rest,tail,ls,ptr,m,sp,xs,ys,cap,top,mem,at,end,data,ui,uv,pos,
      read(wide,i,j,u,base,ls,W.Frame{end},track,ui,uj,last),
      read(wide,i,j,v,base,ls,A.out(ptr,xs,cap),track,vi,vj,output),span,literal,proof,room,fit)),
    span,pos,num,track)

def Slots(+i: Nat,+j: Nat,+s: Nat,+u: Nat,+v: Nat) -> Type:
  F.different(j,i) & F.different(s,i) & F.different(s,j) & F.different(u,i) & F.different(u,j) &
  F.different(u,s) & F.different(v,i) & F.different(v,j) & F.different(v,s) & F.different(u,v)

def apply(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+s: Nat,+u: Nat,+v: Nat,+ops: W.Code,
          +op: W.Instr,+line: W.Slot,+id: W.Immediate,+body: W.Code,+rest: W.Code,+tail: W.Code,
          +ls: W.Locals,+ptr: Nat,+m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,
          +top: Nat,+a: Nat,+mem: W.Locals,+x: Nat,site: R.Site(i,j,ops),slots: Slots(i,j,s,u,v),
          loc: {W.get(ls,u) == W.Frame{a} : W.Slot},num: {W.get(ls,j) == I.slot(wide,x) : W.Slot},
          dest: {W.get(ls,v) == A.out(ptr,xs,cap) : W.Slot},literal: X.Literal(op,line),proof: A.Helper(body,rest),
          budget: G.Le(Nat.add(32n,a),D.budget(p)),room: G.Le(Nat.add(32n,a),top) & G.Le(Nat.add(32n,a),top),
          fit: G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),cap)) ->
  Appended(wide,p,r,i,j,u,F.begun(wide,i,j,s,u,ls,a,x),tail,sp,xs,ys,cap,top,Nat.add(32n,a),mem,S.signed_digits(x),m,
    R.after(p,r,F.body(i,j,s,u,ops,X.finish(i,u,v,op,id,body,tail)),T.run(ls,A.complete(sp,xs,ys,cap,top,mem)),m)):
  (ji,si,sj,+ui,+uj,us,+vi,+vj,vs,uv) = slots
  (write,copy) = room
  +uv : F.different(u,v) = uv
  +end = Nat.add(32n,a)
  +b = Z.high(63n,x)
  +ns = F.converted(wide,j,s,b,ls,x)
  +out = A.out(ptr,xs,cap)
  +next = X.finish(i,u,v,op,id,body,tail)
  +code = F.body(i,j,s,u,ops,next)
  +answer = R.after(p,r,code,T.run(ls,A.complete(sp,xs,ys,cap,top,mem)),m)
  finish(wide,p,r,i,j,u,v,F.saved(i,u,end,ns),op,line,id,body,rest,tail,ptr,m,sp,xs,ys,cap,top,
    end,mem,S.signed_digits(x),answer,ui,uj,vi,vj,uv,addressed(i,u,end,ns,ui),
    F.preserved(i,u,v,end,ns,out,vi,uv,Equal.trans(W.Slot,W.get(ns,v),W.get(ls,v),out,
      F.unchanged(wide,j,s,v,b,ls,x,vj,vs),dest)),literal,proof,copy,fit,
    F.apply(wide,p,r,i,j,s,u,ops,next,ls,buffer(sp,xs,ys,cap),top,a,mem,x,m,site,
      (ji,si,sj,ui,uj,us),loc,num,budget,write))
