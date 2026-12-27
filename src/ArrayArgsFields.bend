import Base
import ./ArrayArgsFrame.bend as H
import ./ArrayArgsLoad.bend as Load
import ./ArrayArgsPrefix.bend as Prefix
import ./InlineDigits.bend as I
import ./CodeJoin.bend as J
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineFormat.bend as Format
import ./InlineLiteral.bend as L
import ./InlinePush.bend as P
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineText.bend as Shared
import ./InlineView.bend as V
import ./Links.bend as Use
import ./Semantics.bend as S
import ./Store.bend as Store
import ./Wasm.bend as W

# Every continuation sees the exact output so far and the allocation
# bound already consumed. Before the middle field it also sees the
# count that was saved by memory.copy.
def Writes(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
           +code: W.Code,+m: Nat,+zs: List<&2,Nat>) -> Type:
  @+ls:W.Locals -> @+mem:W.Locals -> H.Stable(first,base,ptr,xs,ls) -> H.Count(first,mem,count) ->
    G.Le(S.count(ys),n) -> {H.run(code,ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,zs}} : S.Value}

def close(+ls: W.Locals,+mem: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+m: Nat,
          frame: {W.get(ls,8n) == W.Frame{0n} : W.Slot}) ->
  {H.run(W.End{},ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  +st = H.buffer(xs,ys,mem)
  %Equal.sym(W.Slot,W.get(ls,8n),W.Frame{0n},frame) :
    {R.after(H.site(),D.Returns{},W.Step{W.WriteFrame{},W.End{}},W.push(_,ls,W.EmptyStack{},st),m) ==
      S.Good{S.Buffer{xs,ys}} : S.Value}
  P.observed(xs,ys,194n)

def use_last(+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+m: Nat,+ls: W.Locals,+mem: W.Locals,
             stable: H.Stable(False{},base,ptr,xs,ls)) ->
  {H.run(W.End{},ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  (_,_,_,frame,_,_) = stable
  close(ls,mem,xs,ys,m,frame)

def last(+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,count: Nat,+ys: List<&2,Nat>,n: Nat,+m: Nat) ->
  Writes(False{},base,ptr,xs,count,ys,n,W.End{},m,ys):
  +ls => +mem => stable => _ => _ =>
    use_last(base,ptr,xs,ys,m,ls,mem,stable)

def unchanged(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+addr: Nat,
              stable: H.Stable(first,base,ptr,xs,ls)) ->
  H.Stable(first,base,ptr,xs,V.slots(H.place(first),ls,addr,[44n])):
  match first:
    case True{}: stable
    case False{}: stable

def comma(+first: Bool,body: W.Code,tail: W.Code) -> W.Code:
  J.emit(V.lead(H.place(first),body,10n,64n,5n,1n),tail)

def comma_at(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
             +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+body: W.Code,+addr: Nat,
             layout: V.Layout(H.place(first),body),proof: L.Helper(body),
             given: {W.read_view(W.shared(base),10n,64n,5n,1n) == W.Packed{addr,1n,[44n]} : W.Slot},
             enough: G.Le(Nat.add(n,1n),194n),
             later: Writes(first,base,ptr,xs,count,S.concat(ys,[44n]),Nat.add(n,1n),tail,m,zs),
             +ls: W.Locals,+mem: W.Locals,stable: H.Stable(first,base,ptr,xs,ls),
             saved: H.Count(first,mem,count),fit: G.Le(S.count(ys),n)) ->
  {H.run(comma(first,body,tail),ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,zs}} : S.Value}:
  (+shared,rec,id,frame,out,row) = stable
  +held : {W.get(ls,10n) == A.out(ptr,xs,194n) : W.Slot} = out
  +prefix = V.lead(H.place(first),body,10n,64n,5n,1n)
  +input = H.start(ls,xs,ys,mem)
  +ns = V.slots(H.place(first),ls,addr,[44n])
  +more = S.concat(ys,[44n])
  +output = H.start(ns,xs,more,mem)
  +end = Nat.add(n,1n)
  +used = Nat.add(S.count(ys),1n)
  Use.twice(G.Le(used,end),{R.after(H.site(),H.rest(),J.emit(prefix,tail),input,m) == S.Good{S.Buffer{xs,zs}} : S.Value},
    C.twice(used,1n+end,G.right(1n,S.count(ys),n,fit)),room => next =>
    input_view = Shared.view(base,ls,10n,64n,5n,1n,W.Packed{addr,1n,[44n]},shared,given)
    proof0 = V.append(H.site(),H.place(first),body,10n,64n,5n,1n,ls,ptr,m,W.Saved{},xs,ys,194n,280n,mem,
      addr,[44n],layout,proof,input_view,held,G.chain(used,end,194n,room,enough))
    Equal.trans(S.Value,R.after(H.site(),H.rest(),J.emit(prefix,tail),input,m),
      R.after(H.site(),H.rest(),tail,output,m),S.Good{S.Buffer{xs,zs}},
      R.forward(H.site(),H.rest(),prefix,tail,input,output,m,proof0),
      later(ns,mem,unchanged(first,base,ptr,xs,ls,addr,(shared,rec,id,frame,held,row)),saved,
        %Equal.sym(Nat,S.count(more),used,Store.count(ys,[44n])) : G.Le(_,end)
        next)))

def separator(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
             +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+body: W.Code,+addr: Nat,
             layout: V.Layout(H.place(first),body),proof: L.Helper(body),
             given: {W.read_view(W.shared(base),10n,64n,5n,1n) == W.Packed{addr,1n,[44n]} : W.Slot},
             enough: G.Le(Nat.add(n,1n),194n),
             later: Writes(first,base,ptr,xs,count,S.concat(ys,[44n]),Nat.add(n,1n),tail,m,zs)) ->
  Writes(first,base,ptr,xs,count,ys,n,comma(first,body,tail),m,zs):
  +ls => +mem => stable => saved => fit =>
    comma_at(first,base,ptr,xs,count,ys,n,tail,m,zs,body,addr,layout,proof,given,enough,later,ls,mem,stable,saved,fit)

def Field(+first: Bool,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+a: Nat,+x: Nat,
          +code: W.Code,+tail: W.Code,+m: Nat) -> Type:
  @+ls:W.Locals -> @+mem:W.Locals -> {W.get(ls,10n) == A.out(ptr,xs,194n) : W.Slot} ->
    G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),194n) ->
    Format.Appended(False{},H.site(),H.rest(),H.cursor(first),3n,H.end_slot(first),H.begun(first,ls,a,x),tail,
      W.Saved{},xs,ys,194n,280n,Nat.add(32n,H.offset(first,a)),mem,S.signed_digits(x),m,
      H.run(code,H.ready(first,ls,a,x),xs,ys,mem,m))

def continue_at(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
                +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+a: Nat,+x: Nat,+ls: W.Locals,+mem: W.Locals,+v: S.Value,
                stable: H.Stable(first,base,ptr,xs,ls),saved: H.Count(first,mem,count),
                fit: G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),Nat.add(n,21n)),
                proof: Format.Appended(False{},H.site(),H.rest(),H.cursor(first),3n,H.end_slot(first),H.begun(first,ls,a,x),
                  tail,W.Saved{},xs,ys,194n,280n,Nat.add(32n,H.offset(first,a)),mem,S.signed_digits(x),m,v),
                later: Writes(first,base,ptr,xs,count,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs)) ->
  {v == S.Good{S.Buffer{xs,zs}} : S.Value}:
  (+at,+ns,done,span,_,_,history) = proof
  +data = S.signed_digits(x)
  +more = S.concat(ys,data)
  +next = X.saved(H.end_slot(first),S.count(data),ns)
  +frame = D.digits(data,at,mem)
  Equal.trans(S.Value,v,H.run(tail,next,xs,more,frame,m),S.Good{S.Buffer{xs,zs}},done,
    later(next,frame,H.kept(first,base,ptr,xs,ls,ns,a,x,history,stable),
      H.memory(first,mem,count,x,a,at,span,saved),
      %Equal.sym(Nat,S.count(more),Nat.add(S.count(ys),S.count(data)),Store.count(ys,data)) :
        G.Le(_,Nat.add(n,21n))
      fit))

def number(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
           +code: W.Code,+tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+a: Nat,+x: Nat,
           field: Field(first,ptr,xs,ys,a,x,code,tail,m),enough: G.Le(Nat.add(n,21n),194n),
           later: Writes(first,base,ptr,xs,count,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs),
           +ls: W.Locals,+mem: W.Locals,stable: H.Stable(first,base,ptr,xs,ls),saved: H.Count(first,mem,count),
           fit: G.Le(S.count(ys),n)) ->
  {H.run(code,H.ready(first,ls,a,x),xs,ys,mem,m) == S.Good{S.Buffer{xs,zs}} : S.Value}:
  (shared,rec,id,frame,out,row) = stable
  +held : {W.get(ls,10n) == A.out(ptr,xs,194n) : W.Slot} = out
  +used = Nat.add(S.count(ys),S.count(S.signed_digits(x)))
  +end = Nat.add(n,21n)
  +v = H.run(code,H.ready(first,ls,a,x),xs,ys,mem,m)
  Use.twice(G.Le(used,end),{v == S.Good{S.Buffer{xs,zs}} : S.Value},
    C.twice(used,1n+end,Format.space(x,S.count(ys),end,G.right(21n,S.count(ys),n,fit))),room => next =>
    continue_at(first,base,ptr,xs,count,ys,n,tail,m,zs,a,x,ls,mem,v,(shared,rec,id,frame,held,row),saved,
      next,field(ls,mem,held,G.chain(used,end,194n,room,enough)),later))

# At the first separator the next value is read from the frame.
# At the second it is obtained by calling cc_prefix(p,id).
def Read(+first: Bool,+base: W.Locals,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+m: Nat,
         +read: J.Prefix,+x: Nat) -> Type:
  @+ls:W.Locals -> @+mem:W.Locals ->
    {W.get(ls,0n) == W.get(base,0n) : W.Slot} -> {W.get(ls,2n) == W.get(base,2n) : W.Slot} ->
    H.Pointer(first,ls) -> H.Count(first,mem,count) ->
    {I.path(D.proceed(H.site(),J.emit(read,W.End{}),H.start(ls,pre,ys,mem),m,10n)) ==
      Prefix.put(ls,H.buffer(pre,ys,mem),x) : W.Flow}

def next(+first: Bool,read: J.Prefix,code: W.Code) -> W.Code:
  J.emit(read,J.emit(Load.setup(first),code))

def next_at(+first: Bool,+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
            +code: W.Code,+tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+read: J.Prefix,+x: Nat,
            value: Read(first,base,pre,count,ys,m,read,x),
            field: Field(False{},ptr,pre,ys,Load.at(first),x,code,tail,m),enough: G.Le(Nat.add(n,21n),194n),
            later: Writes(False{},base,ptr,pre,count,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs),
            +ls: W.Locals,+mem: W.Locals,stable: H.Stable(first,base,ptr,pre,ls),saved: H.Count(first,mem,count),
            fit: G.Le(S.count(ys),n)) ->
  {H.run(next(first,read,code),ls,pre,ys,mem,m) == S.Good{S.Buffer{pre,zs}} : S.Value}:
  (shared,+rec,+id,+frame,out,row) = stable
  +a = Load.at(first)
  +ns = H.ready(False{},ls,a,x)
  Equal.trans(S.Value,H.run(next(first,read,code),ls,pre,ys,mem,m),H.run(code,ns,pre,ys,mem,m),
    S.Good{S.Buffer{pre,zs}},
    Load.loaded(first,read,code,x,ls,pre,ys,mem,m,value(ls,mem,rec,id,row,saved),frame),
    number(False{},base,ptr,pre,count,ys,n,code,tail,m,zs,a,x,field,enough,later,ls,mem,
      (shared,rec,id,frame,out,Unit{}),Unit{},fit))

def following(+first: Bool,+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,+n: Nat,
              +code: W.Code,+tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+read: J.Prefix,+x: Nat,
              value: Read(first,base,pre,count,ys,m,read,x),
              field: Field(False{},ptr,pre,ys,Load.at(first),x,code,tail,m),enough: G.Le(Nat.add(n,21n),194n),
              later: Writes(False{},base,ptr,pre,count,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs)) ->
  Writes(first,base,ptr,pre,count,ys,n,next(first,read,code),m,zs):
  +ls => +mem => stable => saved => fit =>
    next_at(first,base,ptr,pre,count,ys,n,code,tail,m,zs,read,x,value,field,enough,later,ls,mem,stable,saved,fit)
