import Base
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineLiteral.bend as L
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Wasm.bend as W

# Between numeric fields the compiler appends a view of static bytes.
# The binding supplies a concrete register allocation and source line.
type Site is Data:
  At{v: Nat,j: Nat,u: Nat,s: Nat,source: W.Instr,line: W.Slot,id: W.Immediate}

def calls(u: Nat,s: Nat,source: W.Instr,id: W.Immediate,body: W.Code) -> W.Code:
  W.Step{W.Get{u},W.Step{W.Get{s},W.Step{source,W.Call{id,4n,body,W.End{}}}}}

def unpack(site: Site,body: W.Code) -> W.Code:
  match site:
    case At{v,+j,+u,+s,op,_,id}:
      W.Step{W.Tee{j},W.Step{W.Wrap64{},W.Step{W.Set{u},W.Step{W.Get{j},
        W.Step{W.Count64{},W.Step{W.Shr64{},W.Step{W.Wrap64{},W.Step{W.Set{s},
        W.Step{W.Get{v},calls(u,s,op,id,body)}}}}}}}}}

def lead(site: Site,body: W.Code,a: Nat,b: Nat,c: Nat,n: Nat) -> J.Prefix:
  J.MorePrefix{J.PlainOp{W.StaticView{a,b,c,n}},J.prefix(unpack(site,body))}

def slots(site: Site,ls: W.Locals,+addr: Nat,+data: List<&2,Nat>) -> W.Locals:
  match site:
    case At{_,j,u,s,_,_,_}:
      W.SetAt{s,W.Offset{S.count(data)},W.SetAt{u,W.Pointer{addr,data},W.SetAt{j,W.Packed{addr,S.count(data),data},ls}}}

type Input is Data:
  Input{p: D.Site,ls: W.Locals,ptr: Nat,m: Nat,sp: W.Slot,xs: List<&2,Nat>,ys: List<&2,Nat>,
        cap: Nat,top: Nat,mem: W.Locals,addr: Nat,data: List<&2,Nat>}

def reading(+site: Site,body: W.Code,entry: Input) -> W.Flow:
  match entry:
    case Input{p,ls,_,m,sp,xs,ys,cap,top,mem,addr,+data}:
      f : W.Flow = W.Run{ls,W.Push{W.Packed{addr,S.count(data),data},W.EmptyStack{}},A.complete(sp,xs,ys,cap,top,mem)}
      I.path(D.proceed(p,J.emit(J.prefix(unpack(site,body)),W.End{}),f,m,10n))

def request(+site: Site,body: W.Code,entry: Input,out: W.Slot) -> W.Flow:
  match site entry:
    case At{v,j,+u,+s,+op,line,+id} Input{p,ls,_,m,sp,xs,ys,cap,top,mem,addr,data}:
      ns = slots(At{v,j,u,s,op,line,id},ls,addr,data)
      f = W.push(out,ns,W.EmptyStack{},A.complete(sp,xs,ys,cap,top,mem))
      I.path(D.proceed(p,calls(u,s,op,id,body),f,m,10n))

def forwarded(+site: Site,entry: Input) -> L.Call:
  match site entry:
    case At{v,j,u,s,op,+line,id} Input{p,ls,ptr,m,sp,xs,ys,cap,top,mem,+addr,+data}:
      L.View{p,slots(At{v,j,u,s,op,line,id},ls,addr,data),ptr,line,m,sp,xs,ys,cap,top,mem,addr,data}

def dest(site: Site,entry: Input) -> W.Slot:
  match site entry:
    case At{v,_,_,_,_,_,_} Input{_,ls,_,_,_,_,_,_,_,_,_,_}: W.get(ls,v)

def buffer(entry: Input) -> W.Slot:
  match entry:
    case Input{_,_,ptr,_,_,xs,_,cap,_,_,_,_}: A.out(ptr,xs,cap)

def Header(+site: Site,+body: W.Code,+e: Input) -> Data:
  {reading(site,body,e) == request(site,body,e,dest(site,e)) : W.Flow}

def Call(+site: Site,+body: W.Code,+e: Input) -> Data:
  {request(site,body,e,buffer(e)) == I.path(L.send(body,forwarded(site,e))) : W.Flow}

def Layout(+site: Site,+body: W.Code) -> Type:
  (@+e:Input -> Header(site,body,e)) & (@+e:Input -> Call(site,body,e))

def sent(+site: Site,+body: W.Code,+e: Input,layout: Layout(site,body),out: {dest(site,e) == buffer(e) : W.Slot}) ->
  {reading(site,body,e) == I.path(L.send(body,forwarded(site,e))) : W.Flow}:
  (load,call) = layout
  +finish = I.path(L.send(body,forwarded(site,e)))
  %Equal.sym(W.Flow,reading(site,body,e),request(site,body,e,dest(site,e)),load(e)) :
    {_ == finish : W.Flow}
  %Equal.sym(W.Slot,dest(site,e),buffer(e),out) :
    {request(site,body,e,_) == finish : W.Flow}
  call(e)

def finish(+p: D.Site,+site: Site,+body: W.Code,+a: Nat,+b: Nat,+c: Nat,+n: Nat,
           +ls: W.Locals,+ptr: Nat,+m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,
           +top: Nat,+mem: W.Locals,+addr: Nat,+data: List<&2,Nat>,
           proof: L.Helper(body),fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {I.path(L.send(body,forwarded(site,Input{p,ls,ptr,m,sp,xs,ys,cap,top,mem,addr,data}))) ==
   T.run(slots(site,ls,addr,data),A.complete(sp,xs,S.concat(ys,data),cap,top,mem)) : W.Flow}:
  match site:
    case At{v,j,u,s,op,+line,id}:
      L.append(p,body,slots(At{v,j,u,s,op,line,id},ls,addr,data),ptr,line,m,sp,xs,ys,cap,top,mem,addr,data,proof,fit)

def append(+p: D.Site,+site: Site,+body: W.Code,+a: Nat,+b: Nat,+c: Nat,+n: Nat,
           +ls: W.Locals,+ptr: Nat,+m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,
           +top: Nat,+mem: W.Locals,+addr: Nat,+data: List<&2,Nat>,
           layout: Layout(site,body),proof: L.Helper(body),
           input: {W.read_view(ls,a,b,c,n) == W.Packed{addr,S.count(data),data} : W.Slot},
           out: {dest(site,Input{p,ls,ptr,m,sp,xs,ys,cap,top,mem,addr,data}) == A.out(ptr,xs,cap) : W.Slot},
           fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {I.path(D.proceed(p,J.emit(lead(site,body,a,b,c,n),W.End{}),T.run(ls,A.complete(sp,xs,ys,cap,top,mem)),m,10n)) ==
   T.run(slots(site,ls,addr,data),A.complete(sp,xs,S.concat(ys,data),cap,top,mem)) : W.Flow}:
  +entry : Input = Input{p,ls,ptr,m,sp,xs,ys,cap,top,mem,addr,data}
  +code = J.emit(J.prefix(unpack(site,body)),W.End{})
  +st = A.complete(sp,xs,ys,cap,top,mem)
  +end = T.run(slots(site,ls,addr,data),A.complete(sp,xs,S.concat(ys,data),cap,top,mem))
  %Equal.sym(W.Slot,W.read_view(ls,a,b,c,n),W.Packed{addr,S.count(data),data},input) :
    {I.path(D.proceed(p,code,W.Run{ls,W.Push{_,W.EmptyStack{}},st},m,10n)) == end : W.Flow}
  %Equal.sym(W.Flow,reading(site,body,entry),I.path(L.send(body,forwarded(site,entry))),sent(site,body,entry,layout,out)) :
    {_ == end : W.Flow}
  finish(p,site,body,a,b,c,n,ls,ptr,m,sp,xs,ys,cap,top,mem,addr,data,proof,fit)
