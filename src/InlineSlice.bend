import Base
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineBytes.bend as Bytes
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Wasm.bend as W

# The compiler reuses the register holding the end of the array to
# pass the length of the slice to append.
def size(+i: Nat,+u: Nat,next: W.Code) -> W.Code:
  W.Step{W.Get{u},W.Step{W.Get{i},W.Step{W.Sub32{},W.Step{W.Set{u},next}}}}

def args(i: Nat,u: Nat,v: Nat,line: W.Instr,next: W.Code) -> W.Code:
  W.Step{W.Get{v},W.Step{W.Get{i},W.Step{W.Get{u},W.Step{line,next}}}}

def given(+p: D.Site,+r: D.Rest,code: W.Code,ls: W.Locals,st: W.State,w: W.Slot,s: W.Stack,+m: Nat) -> S.Value:
  R.after(p,r,code,W.push(w,ls,s,st),m)

def saved(u: Nat,n: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{u,W.Offset{n},ls}

def checked(b: Bool,n: Nat,ls: W.Locals,st: W.State) -> W.Flow:
  W.Fork{b,W.Run{ls,W.Push{W.Offset{n},W.EmptyStack{}},st},W.Trap{}}

def difference(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,
               +at: Nat,+end: Nat,+n: Nat,+m: Nat,first: {W.get(ls,i) == W.Frame{at} : W.Slot},
               last: {W.get(ls,u) == W.Frame{end} : W.Slot},+span: {Nat.add(n,at) == end : Nat}) ->
  {R.after(p,r,size(i,u,next),T.run(ls,st),m) == R.after(p,r,next,T.run(saved(u,n,ls),st),m) : S.Value}:
  +tail : W.Code = W.Step{W.Set{u},next}
  +sub : W.Code = W.Step{W.Sub32{},tail}
  +result = R.after(p,r,next,T.run(saved(u,n,ls),st),m)
  %Equal.sym(W.Slot,W.get(ls,u),W.Frame{end},last) :
    {given(p,r,W.Step{W.Get{i},sub},ls,st,_,W.EmptyStack{},m) == result : S.Value}
  %Equal.sym(W.Slot,W.get(ls,i),W.Frame{at},first) :
    {given(p,r,sub,ls,st,_,W.Push{W.Frame{end},W.EmptyStack{}},m) == result : S.Value}
  %Equal.sym(Bool,Nat.is_le(at,end),True{},Bytes.inside(n,at,end,span)) :
    {R.after(p,r,tail,checked(_,Nat.sub(end,at),ls,st),m) == result : S.Value}
  %Equal.sym(Nat,Nat.sub(end,at),n,Bytes.width(n,at,end,span)) :
    {R.after(p,r,tail,checked(True{},_,ls,st),m) == result : S.Value}
  R.selected(p,r,tail,checked(True{},n,ls,st),m)

# Source line constants use either of the two integer encodings.
def three(ptr: Nat,xs: List<&2,Nat>,cap: Nat,at: Nat,by: Nat) -> W.Stack:
  W.Push{W.Offset{by},W.Push{W.Frame{at},W.Push{A.out(ptr,xs,cap),W.EmptyStack{}}}}

def Literal(+op: W.Instr,+line: W.Slot) -> Type:
  @+ptr:Nat -> @+xs:List<&2,Nat> -> @+cap:Nat -> @+at:Nat -> @+by:Nat ->
  @+ls:W.Locals -> @+st:W.State -> @m:Nat -> @budget:Nat ->
    {W.advance_step(op,three(ptr,xs,cap,at,by),ls,st,m,budget) ==
     W.Run{ls,A.args(ptr,xs,cap,at,by,line),st} : W.Flow}

def push(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,+v: Nat,+op: W.Instr,+line: W.Slot,+next: W.Code,
         +ls: W.Locals,+st: W.State,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat,+at: Nat,+n: Nat,+m: Nat,
         output: {W.get(ls,v) == A.out(ptr,xs,cap) : W.Slot},first: {W.get(ls,i) == W.Frame{at} : W.Slot},
         width: {W.get(ls,u) == W.Offset{n} : W.Slot},literal: Literal(op,line)) ->
  {R.after(p,r,args(i,u,v,op,next),T.run(ls,st),m) ==
   R.after(p,r,next,W.Run{ls,A.args(ptr,xs,cap,at,n,line),st},m) : S.Value}:
  +last : W.Code = W.Step{op,next}
  +length : W.Code = W.Step{W.Get{u},last}
  +bottom : W.Stack = W.Push{A.out(ptr,xs,cap),W.EmptyStack{}}
  +slice : W.Stack = W.Push{W.Frame{at},bottom}
  +ready : W.Stack = W.Push{W.Offset{n},slice}
  +result = R.after(p,r,next,W.Run{ls,A.args(ptr,xs,cap,at,n,line),st},m)
  %Equal.sym(W.Slot,W.get(ls,v),A.out(ptr,xs,cap),output) :
    {given(p,r,W.Step{W.Get{i},length},ls,st,_,W.EmptyStack{},m) == result : S.Value}
  %Equal.sym(W.Slot,W.get(ls,i),W.Frame{at},first) :
    {given(p,r,length,ls,st,_,bottom,m) == result : S.Value}
  %Equal.sym(W.Slot,W.get(ls,u),W.Offset{n},width) :
    {given(p,r,last,ls,st,_,slice,m) == result : S.Value}
  %Equal.sym(W.Flow,W.advance_step(op,ready,ls,st,m,D.budget(p)),W.Run{ls,W.Push{line,ready},st},
    literal(ptr,xs,cap,at,n,ls,st,m,D.budget(p))) :
    {R.after(p,r,next,_,m) == result : S.Value}
  {==}

def retained(+u: Nat,+k: Nat,+ls: W.Locals,+n: Nat,+v: W.Slot,diff: F.different(u,k),old: {W.get(ls,k) == v : W.Slot}) ->
  {W.get(saved(u,n,ls),k) == v : W.Slot}:
  Equal.trans(W.Slot,W.get(saved(u,n,ls),k),W.get(ls,k),v,I.skip(u,k,ls,W.Offset{n},I.reverse(k,u,diff)),old)

def finish(+i: Nat,+u: Nat,+v: Nat,op: W.Instr,id: W.Immediate,body: W.Code,tail: W.Code) -> W.Code:
  size(i,u,args(i,u,v,op,W.Call{id,4n,body,tail}))

def copy(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,+v: Nat,+op: W.Instr,+line: W.Slot,
         +id: W.Immediate,+body: W.Code,+rest: W.Code,+tail: W.Code,+ls: W.Locals,+ptr: Nat,+m: Nat,
         +sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,+mem: W.Locals,
         +at: Nat,+end: Nat,+data: List<&2,Nat>,ui: F.different(u,i),uv: F.different(u,v),
         +first: {W.get(ls,i) == W.Frame{at} : W.Slot},last: {W.get(ls,u) == W.Frame{end} : W.Slot},
         output: {W.get(ls,v) == A.out(ptr,xs,cap) : W.Slot},+span: {Nat.add(S.count(data),at) == end : Nat},
         literal: Literal(op,line),proof: A.Helper(body,rest),
         room: G.Le(end,top),fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {R.after(p,r,finish(i,u,v,op,id,body,tail),T.run(ls,A.complete(sp,xs,ys,cap,top,D.digits(data,at,mem))),m) ==
   R.after(p,r,tail,T.run(saved(u,S.count(data),ls),A.complete(sp,xs,S.concat(ys,data),cap,top,D.digits(data,at,mem))),m) : S.Value}:
  +n = S.count(data)
  +dest = A.out(ptr,xs,cap)
  +ns = saved(u,n,ls)
  +table = D.digits(data,at,mem)
  +st = A.complete(sp,xs,ys,cap,top,table)
  +call : W.Code = W.Call{id,4n,body,tail}
  +next = args(i,u,v,op,call)
  +code = size(i,u,next)
  +mid = R.after(p,r,next,T.run(ns,st),m)
  +c : A.Call = A.Copy{p,id,ns,ptr,line,m,sp,xs,ys,S.count(ys),cap,top,table,at,n}
  +sent = A.send(body,c)
  +out = T.run(ns,A.complete(sp,xs,S.concat(ys,data),cap,top,table))
  +answer = R.after(p,r,tail,out,m)
  space : G.Le(Nat.add(at,n),top) = %Equal.sym(Nat,Nat.add(at,n),end,Bytes.size(n,at,end,span)) : G.Le(_,top) room
  %Equal.sym(S.Value,R.after(p,r,code,T.run(ls,st),m),mid,
    difference(p,r,i,u,next,ls,st,at,end,n,m,first,last,span)) :
    {_ == answer : S.Value}
  %Equal.sym(S.Value,mid,R.after(p,r,call,W.Run{ns,A.args(ptr,xs,cap,at,n,line),st},m),
    push(p,r,i,u,v,op,line,call,ns,st,ptr,xs,cap,at,n,m,
      retained(u,v,ls,n,dest,uv,output),retained(u,i,ls,n,W.Frame{at},ui,first),I.same(u,W.Offset{n},ls),literal)) :
    {_ == answer : S.Value}
  %Equal.sym(S.Value,R.after(p,r,tail,sent,m),R.after(p,r,tail,I.path(sent),m),R.selected(p,r,tail,sent,m)) :
    {_ == answer : S.Value}
  %Equal.sym(W.Flow,I.path(sent),out,A.append(p,id,body,rest,ns,ptr,line,m,sp,xs,ys,cap,top,mem,at,data,proof,space,fit)) :
    {R.after(p,r,tail,_,m) == answer : S.Value}
  {==}
