import Base
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./DecimalWrite.bend as Text
import ./Grid.bend as G
import ./InlineBytes.bend as Bytes
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./Store.bend as Store
import ./Threshold.bend as H
import ./Wasm.bend as W

# The append helper takes the output pointer, the frame slice and the
# source line. Its own locals are discarded on return.
type Call is Data:
  Copy{p: D.Site,id: W.Immediate,ls: W.Locals,ptr: Nat,line: W.Slot,m: Nat,sp: W.Slot,
       xs: List<&2,Nat>,ys: List<&2,Nat>,k: Nat,cap: Nat,top: Nat,mem: W.Locals,at: Nat,by: Nat}

def out(ptr: Nat,xs: List<&2,Nat>,cap: Nat) -> W.Slot:
  W.Output{ptr,xs,cap,W.Unknown{}}

def args(ptr: Nat,xs: List<&2,Nat>,cap: Nat,at: Nat,by: Nat,line: W.Slot) -> W.Stack:
  W.Push{line,W.Push{W.Offset{by},W.Push{W.Frame{at},W.Push{out(ptr,xs,cap),W.EmptyStack{}}}}}

def state(sp: W.Slot,xs: List<&2,Nat>,ys: List<&2,Nat>,+k: Nat,cap: Nat,top: Nat,mem: W.Locals) -> W.State:
  W.Writing{sp,xs,ys,k,k,cap,W.Area{top,mem,W.Unknown{}}}

def entered(ls: W.Locals,ptr: Nat,line: W.Slot,xs: List<&2,Nat>,cap: Nat,at: Nat,by: Nat) -> W.Locals:
  W.SetAt{0n,out(ptr,xs,cap),W.SetAt{1n,W.Frame{at},W.SetAt{2n,W.Offset{by},W.SetAt{3n,line,W.shared(ls)}}}}

def send(body: W.Code,c: Call) -> W.Flow:
  match c:
    case Copy{p,_,+ls,ptr,line,m,sp,+xs,ys,k,+cap,top,mem,at,by}:
      base = entered(ls,ptr,line,xs,cap,at,by)
      input : W.Flow = W.Run{base,W.EmptyStack{},state(sp,xs,ys,k,cap,top,mem)}
      W.resume(D.proceed(p,body,input,m,10n),ls)

def source(c: Call) -> W.Slot:
  match c:
    case Copy{_,_,_,_,_,_,sp,xs,ys,k,cap,top,mem,at,by}:
      W.block_load(by,W.Frame{at},state(sp,xs,ys,k,cap,top,mem))

# The live locals immediately before memory.copy. The proof at the
# actual helper checks every instruction used to reach this point.
def saved(+ls: W.Locals,ptr: Nat,line: W.Slot,xs: List<&2,Nat>,+k: Nat,+cap: Nat,at: Nat,+by: Nat) -> W.Locals:
  +end = Nat.add(k,by)
  +base = entered(ls,ptr,line,xs,cap,at,by)
  +length : W.Locals = W.SetAt{17n,W.Used{k,cap},W.SetAt{5n,W.Used{k,cap},W.SetAt{4n,W.Flag{False{}},base}}}
  +total : W.Locals = W.SetAt{20n,W.Long{by},W.SetAt{19n,W.Used{end,cap},W.SetAt{18n,W.Used64{end,cap},length}}}
  W.SetAt{23n,W.Frontier{end,cap},W.SetAt{22n,W.Frontier{k,cap},W.SetAt{21n,W.Pool{},total}}}

def copied(rest: W.Code,c: Call,bytes: W.Slot) -> W.Flow:
  match c:
    case Copy{p,_,+ls,ptr,line,m,sp,+xs,ys,+k,+cap,top,mem,at,by}:
      inside = saved(ls,ptr,line,xs,k,cap,at,by)
      step = W.write_bytes(bytes,W.Frontier{k,cap},inside,W.EmptyStack{},state(sp,xs,ys,k,cap,top,mem))
      I.path(W.resume(D.proceed(p,rest,step,m,10n),ls))

def guard(t: Bool,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,t,f,W.Trap{})

def bounds(+part: Bool,+all: Bool,f: W.Flow) -> W.Flow:
  guard(part,guard(all,guard(part,guard(all,guard(all,f)))))

def prepared(c: Call,f: W.Flow) -> W.Flow:
  match c:
    case Copy{_,_,_,_,_,_,_,_,_,k,+cap,_,_,_,+by}:
      bounds(Nat.is_le(by,cap),Nat.is_le(Nat.add(k,by),cap),f)

def published(c: Call,+data: List<&2,Nat>) -> W.Flow:
  match c:
    case Copy{_,_,ls,_,_,_,sp,xs,+ys,+k,+cap,top,mem,_,by}:
      ok = Bool.and(Nat.is_eq(k,S.count(ys)),Nat.is_le(Nat.add(k,S.count(data)),cap))
      guard(ok,W.Run{ls,W.EmptyStack{},state(sp,xs,S.concat(ys,data),Nat.add(k,by),cap,top,mem)})

# Split at the copy, so we can substitute the proved contents of the
# frame before the second half of the helper inspects the payload.
def Begin(body: W.Code,rest: W.Code,+c: Call) -> Data:
  {I.path(send(body,c)) == prepared(c,copied(rest,c,source(c))) : W.Flow}

def End(rest: W.Code,+c: Call,+data: List<&2,Nat>) -> Data:
  {copied(rest,c,W.Parcel{data}) == published(c,data) : W.Flow}

def Helper(+body: W.Code,+rest: W.Code) -> Type:
  (@+c:Call -> Begin(body,rest,c)) & (@+c:Call -> @+data:List<&2,Nat> -> End(rest,c,data))

def posted(+body: W.Code,+rest: W.Code,+c: Call,+data: List<&2,Nat>,proof: Helper(body,rest),
           load: {source(c) == W.Parcel{data} : W.Slot}) ->
  {I.path(send(body,c)) == prepared(c,published(c,data)) : W.Flow}:
  (before,after) = proof
  %Equal.sym(W.Flow,I.path(send(body,c)),prepared(c,copied(rest,c,source(c))),before(c)) :
    {_ == prepared(c,published(c,data)) : W.Flow}
  %Equal.sym(W.Slot,source(c),W.Parcel{data},load) :
    {prepared(c,copied(rest,c,_)) == prepared(c,published(c,data)) : W.Flow}
  %Equal.sym(W.Flow,copied(rest,c,W.Parcel{data}),published(c,data),after(c,data)) :
    {prepared(c,_) == prepared(c,published(c,data)) : W.Flow}
  {==}

def complete(sp: W.Slot,xs: List<&2,Nat>,+ys: List<&2,Nat>,cap: Nat,top: Nat,mem: W.Locals) -> W.State:
  state(sp,xs,ys,S.count(ys),cap,top,mem)

def enough(+all: Bool,+k: Nat,f: W.Flow) -> W.Flow:
  bounds(True{},all,guard(Bool.and(Nat.is_eq(k,k),all),f))

def allowed(+by: Nat,+k: Nat,+cap: Nat,+f: W.Flow,
            fit: G.Le(Nat.add(k,by),cap) & G.Le(Nat.add(k,by),cap)) ->
  {bounds(Nat.is_le(by,cap),Nat.is_le(Nat.add(k,by),cap),
    guard(Bool.and(Nat.is_eq(k,k),Nat.is_le(Nat.add(k,by),cap)),f)) == f : W.Flow}:
  (a,b) = fit
  +by_ok = H.le(by,cap,G.chain(by,Nat.add(k,by),cap,Text.after_prefix(k,by),a))
  +all = Nat.is_le(Nat.add(k,by),cap)
  %Equal.sym(Bool,Nat.is_le(by,cap),True{},by_ok) :
    {bounds(_,all,guard(Bool.and(Nat.is_eq(k,k),all),f)) == f : W.Flow}
  %Equal.sym(Bool,all,True{},H.le(Nat.add(k,by),cap,b)) :
    {enough(_,k,f) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},Seq.reflexive(k)) :
    {guard(Bool.and(_,True{}),f) == f : W.Flow}
  {==}

def append(+p: D.Site,+id: W.Immediate,+body: W.Code,+rest: W.Code,+ls: W.Locals,+ptr: Nat,+line: W.Slot,
           +m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+top: Nat,
           +mem: W.Locals,+at: Nat,+data: List<&2,Nat>,proof: Helper(body,rest),
           room: G.Le(Nat.add(at,S.count(data)),top),fit: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {I.path(send(body,Copy{p,id,ls,ptr,line,m,sp,xs,ys,S.count(ys),cap,top,D.digits(data,at,mem),at,S.count(data)})) ==
   W.Run{ls,W.EmptyStack{},complete(sp,xs,S.concat(ys,data),cap,top,D.digits(data,at,mem))} : W.Flow}:
  +k = S.count(ys)
  +n = S.count(data)
  +table = D.digits(data,at,mem)
  +c : Call = Copy{p,id,ls,ptr,line,m,sp,xs,ys,k,cap,top,table,at,n}
  +written = S.concat(ys,data)
  +last : W.Flow = W.Run{ls,W.EmptyStack{},state(sp,xs,written,Nat.add(k,n),cap,top,table)}
  +buf : I.Buffer = I.Output{sp,xs,ys,k,k,cap}
  load : {source(c) == W.Parcel{data} : W.Slot} = Bytes.gathered(data,at,top,mem,buf,room)
  %Equal.sym(Nat,S.count(written),Nat.add(k,n),Store.count(ys,data)) :
    {I.path(send(body,c)) == W.Run{ls,W.EmptyStack{},state(sp,xs,written,_,cap,top,table)} : W.Flow}
  %Equal.sym(W.Flow,I.path(send(body,c)),prepared(c,published(c,data)),posted(body,rest,c,data,proof,load)) :
    {_ == last : W.Flow}
  allowed(n,k,cap,last,C.twice(Nat.add(k,n),1n+cap,fit))
