import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineLiteral.bend as L
import ./InlinePush.bend as P
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./InlineView.bend as V
import ./Links.bend as Use
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Store.bend as Store
import ./Wasm.bend as W


# These formatters append literal views and signed decimal fields.
# Only their register allocation, capacity, and field source differ.
type Layout is Data:
  Thread{}
  Stage{}
  Declarations{}

def frame(h: Layout) -> Nat:
  match h:
    case Thread{}: 4n
    case Stage{}: 2n
    case Declarations{}: 2n

def dest(h: Layout) -> Nat:
  match h:
    case Thread{}: 5n
    case Stage{}: 3n
    case Declarations{}: 3n

def cursor(h: Layout) -> Nat:
  match h:
    case Thread{}: 8n
    case Stage{}: 6n
    case Declarations{}: 6n

def digit(h: Layout) -> Nat:
  match h:
    case Thread{}: 9n
    case Stage{}: 7n
    case Declarations{}: 7n

def sign(h: Layout) -> Nat:
  match h:
    case Thread{}: 7n
    case Stage{}: 5n
    case Declarations{}: 5n

def end_slot(h: Layout) -> Nat:
  match h:
    case Thread{}: 6n
    case Stage{}: 4n
    case Declarations{}: 4n

def cap(h: Layout) -> Nat:
  match h:
    case Thread{}: 405n
    case Stage{}: 542n
    case Declarations{}: 582n

def top(h: Layout) -> Nat:
  match h:
    case Thread{}: 160n
    case Stage{}: 64n
    case Declarations{}: 160n

def wide(h: Layout) -> Bool:
  match h:
    case Thread{}: True{}
    case Stage{}: False{}
    case Declarations{}: True{}

def site(+h: Layout) -> D.Site:
  D.Site{0n,Nat.sub(top(h),21n),top(h)}

def closing(h: Layout) -> W.Code:
  W.Step{W.Get{frame(h)},W.Step{W.WriteFrame{},W.End{}}}

def rest(h: Layout) -> D.Rest:
  D.Later{closing(h),D.Returns{}}

def place(h: Layout) -> V.Site:
  match h:
    case Thread{}: V.At{5n,9n,6n,7n,W.Small32{105n},W.Small{105n},W.Groups{126n,23n}}
    case Stage{}:
      V.At{3n,7n,4n,5n,W.Large32{W.Groups{4n,4n}},W.Large{W.number(W.Groups{4n,4n})},W.Groups{126n,23n}}
    case Declarations{}:
      V.At{3n,7n,4n,5n,W.Large32{W.Groups{1n,2n}},W.Large{W.number(W.Groups{1n,2n})},W.Groups{126n,23n}}

def buffer(+h: Layout,xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals) -> W.State:
  A.complete(W.Saved{},xs,ys,cap(h),top(h),mem)

def start(+h: Layout,ls: W.Locals,xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals) -> W.Flow:
  T.run(ls,buffer(h,xs,ys,mem))

def run(+h: Layout,code: W.Code,ls: W.Locals,xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals,m: Nat) -> S.Value:
  R.after(site(h),rest(h),code,start(h,ls,xs,ys,mem),m)

# Preserve exactly the inputs needed to load subsequent numbers. The
# output is always a separate register, even when the input is a record.
def Inputs(h: Layout,+base: W.Locals,+ls: W.Locals) -> Type:
  match h:
    case Thread{}:
      {W.get(ls,1n) == W.get(base,1n) : W.Slot} &
      {W.get(ls,2n) == W.get(base,2n) : W.Slot} &
      {W.get(ls,3n) == W.get(base,3n) : W.Slot}
    case Stage{}: {W.get(ls,0n) == W.get(base,0n) : W.Slot}
    case Declarations{}: {W.get(ls,1n) == W.get(base,1n) : W.Slot}

def Stable(+h: Layout,+base: W.Locals,ptr: Nat,xs: List<&2,Nat>,+ls: W.Locals) -> Type:
  {W.shared(ls) == W.shared(base) : W.Locals} &
  Inputs(h,base,ls) &
  {W.get(ls,frame(h)) == W.Frame{0n} : W.Slot} &
  {W.get(ls,dest(h)) == A.out(ptr,xs,cap(h)) : W.Slot}

def twice(+h: Layout,+base: W.Locals,+ls: W.Locals,input: Inputs(h,base,ls)) ->
  Inputs(h,base,ls) & Inputs(h,base,ls):
  match h:
    case Thread{}:
      (+one,+two,three) = input
      +three : {W.get(ls,3n) == W.get(base,3n) : W.Slot} = three
      ((one,two,three),(one,two,three))
    case Stage{}:
      +zero : {W.get(ls,0n) == W.get(base,0n) : W.Slot} = input
      (zero,zero)
    case Declarations{}:
      +one : {W.get(ls,1n) == W.get(base,1n) : W.Slot} = input
      (one,one)

# Each continuation can start with any scratch contents. It sees the
# actual bytes appended by the preceding field and a bound on their count.
def Writes(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,
           +code: W.Code,+m: Nat,+zs: List<&2,Nat>) -> Type:
  @+ls: W.Locals -> @+mem: W.Locals -> Stable(h,base,ptr,xs,ls) -> G.Le(S.count(ys),n) ->
    {run(h,code,ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,zs}} : S.Value}

def inside(+h: Layout) -> {Nat.is_le(0n,top(h)) == True{} : Bool}:
  match h:
    case Thread{}: {==}
    case Stage{}: {==}
    case Declarations{}: {==}

def closer(+h: Layout,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
           saved_frame: {W.get(ls,frame(h)) == W.Frame{0n} : W.Slot}) ->
  {run(h,W.End{},ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  +st = buffer(h,xs,ys,mem)
  %Equal.sym(W.Slot,W.get(ls,frame(h)),W.Frame{0n},saved_frame) :
    {R.after(site(h),D.Returns{},W.Step{W.WriteFrame{},W.End{}},W.push(_,ls,W.EmptyStack{},st),m) ==
     S.Good{S.Buffer{xs,ys}} : S.Value}
  %Equal.sym(Bool,Nat.is_le(0n,top(h)),True{},inside(h)) :
    {S.choose(S.bit(_),W.observe_write(W.Unknown{},xs,ys,S.count(ys),S.count(ys),cap(h)),S.Fault{}) ==
      S.Good{S.Buffer{xs,ys}} : S.Value}
  P.observed(xs,ys,cap(h))

def close_at(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+m: Nat,
             +ls: W.Locals,+mem: W.Locals,stable: Stable(h,base,ptr,xs,ls)) ->
  {run(h,W.End{},ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  (_,_,base_frame,_) = stable
  closer(h,ls,xs,ys,mem,m,base_frame)

def last(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+m: Nat) ->
  Writes(h,base,ptr,xs,ys,n,W.End{},m,ys):
  +ls => +mem => stable => _ => close_at(h,base,ptr,xs,ys,m,ls,mem,stable)

def common(+ls: W.Locals,+a: Nat,+b: Nat,+c: Nat,+n: Nat) ->
  {W.read_view(ls,a,b,c,n) == W.read_view(W.shared(ls),a,b,c,n) : W.Slot}:
  match ls:
    case W.SetAt{_,_,+prev}: common(prev,a,b,c,n)
    case W.BaseLocals{}: {==}
    case W.EmptyPages{}: {==}
    case W.ImageAt{_,_,_,_,_,_}: {==}
    case W.FlagAt{_,_,_,_,_}: {==}
    case W.VariablesAt{_,_,_}: {==}
    case W.AnswersAt{_,_,_}: {==}
    case W.GlobalView{_,_,_,_,_}: {==}

def view(+base: W.Locals,+ls: W.Locals,+a: Nat,+b: Nat,+c: Nat,+n: Nat,+slot: W.Slot,
         shared: {W.shared(ls) == W.shared(base) : W.Locals},
         given: {W.read_view(W.shared(base),a,b,c,n) == slot : W.Slot}) ->
  {W.read_view(ls,a,b,c,n) == slot : W.Slot}:
  Equal.trans(W.Slot,W.read_view(ls,a,b,c,n),W.read_view(W.shared(ls),a,b,c,n),slot,
    common(ls,a,b,c,n),
    %Equal.sym(W.Locals,W.shared(ls),W.shared(base),shared) : {W.read_view(_,a,b,c,n) == slot : W.Slot}
    given)

def unpacked(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,
             +addr: Nat,+data: List<&2,Nat>,stable: Stable(h,base,ptr,xs,ls)) ->
  Stable(h,base,ptr,xs,V.slots(place(h),ls,addr,data)):
  match h:
    case Thread{}: stable
    case Stage{}: stable
    case Declarations{}: stable

def receiver(+h: Layout,+p: D.Site,+ls: W.Locals,+ptr: Nat,+m: Nat,+sp: W.Slot,
             +xs: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+addr: Nat,+data: List<&2,Nat>) ->
  {V.dest(place(h),V.Input{p,ls,ptr,m,sp,xs,ys,cap(h),top(h),mem,addr,data}) == W.get(ls,dest(h)) : W.Slot}:
  match h:
    case Thread{}: {==}
    case Stage{}: {==}
    case Declarations{}: {==}

def literal_at(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+tail: W.Code,
            +m: Nat,+zs: List<&2,Nat>,+body: W.Code,+a: Nat,+b: Nat,+c: Nat,+addr: Nat,+data: List<&2,Nat>,
            layout: V.Layout(place(h),body),proof: L.Helper(body),
            given: {W.read_view(W.shared(base),a,b,c,S.count(data)) == W.Packed{addr,S.count(data),data} : W.Slot},
            enough: G.Le(Nat.add(n,S.count(data)),cap(h)),
            later: Writes(h,base,ptr,xs,S.concat(ys,data),Nat.add(n,S.count(data)),tail,m,zs),
            +ls: W.Locals,+mem: W.Locals,stable: Stable(h,base,ptr,xs,ls),fit: G.Le(S.count(ys),n)) ->
  {run(h,J.emit(V.lead(place(h),body,a,b,c,S.count(data)),tail),ls,xs,ys,mem,m) ==
   S.Good{S.Buffer{xs,zs}} : S.Value}:
  (+shared,inputs,base_frame,out) = stable
  +saved : W.Slot = A.out(ptr,xs,cap(h))
  +held : {W.get(ls,dest(h)) == saved : W.Slot} = out
  +prefix = V.lead(place(h),body,a,b,c,S.count(data))
  +input = start(h,ls,xs,ys,mem)
  +ns = V.slots(place(h),ls,addr,data)
  +more = S.concat(ys,data)
  +output = start(h,ns,xs,more,mem)
  +k = S.count(data)
  +end = Nat.add(n,k)
  +used = Nat.add(S.count(ys),k)
  Use.twice(G.Le(used,end),{R.after(site(h),rest(h),J.emit(prefix,tail),input,m) == S.Good{S.Buffer{xs,zs}} : S.Value},
    C.twice(used,1n+end,G.right(k,S.count(ys),n,fit)),room => next =>
    input_view = view(base,ls,a,b,c,k,W.Packed{addr,k,data},shared,given)
    proof0 = V.append(site(h),place(h),body,a,b,c,k,ls,ptr,m,W.Saved{},xs,ys,cap(h),top(h),mem,
      addr,data,layout,proof,input_view,
      Equal.trans(W.Slot,V.dest(place(h),V.Input{site(h),ls,ptr,m,W.Saved{},xs,ys,cap(h),top(h),mem,addr,data}),
        W.get(ls,dest(h)),saved,receiver(h,site(h),ls,ptr,m,W.Saved{},xs,ys,mem,addr,data),held),
      G.chain(used,end,cap(h),room,enough))
    Equal.trans(S.Value,R.after(site(h),rest(h),J.emit(prefix,tail),input,m),
      R.after(site(h),rest(h),tail,output,m),S.Good{S.Buffer{xs,zs}},
      R.forward(site(h),rest(h),prefix,tail,input,output,m,proof0),
      later(ns,mem,unpacked(h,base,ptr,xs,ls,addr,data,(shared,inputs,base_frame,held)),
        %Equal.sym(Nat,S.count(more),used,Store.count(ys,data)) : G.Le(_,end)
        next)))

def literal(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+tail: W.Code,
            +m: Nat,+zs: List<&2,Nat>,+body: W.Code,+a: Nat,+b: Nat,+c: Nat,+addr: Nat,+data: List<&2,Nat>,
            layout: V.Layout(place(h),body),proof: L.Helper(body),
            given: {W.read_view(W.shared(base),a,b,c,S.count(data)) == W.Packed{addr,S.count(data),data} : W.Slot},
            enough: G.Le(Nat.add(n,S.count(data)),cap(h)),
            later: Writes(h,base,ptr,xs,S.concat(ys,data),Nat.add(n,S.count(data)),tail,m,zs)) ->
  Writes(h,base,ptr,xs,ys,n,J.emit(V.lead(place(h),body,a,b,c,S.count(data)),tail),m,zs):
  +ls => +mem => stable => fit =>
    literal_at(h,base,ptr,xs,ys,n,tail,m,zs,body,a,b,c,addr,data,layout,proof,given,enough,later,ls,mem,stable,fit)

def ready(+h: Layout,ls: W.Locals,a: Nat,x: Nat) -> W.Locals:
  W.SetAt{sign(h),W.Flag{False{}},W.SetAt{end_slot(h),W.Frame{a},W.SetAt{digit(h),I.slot(wide(h),x),ls}}}

def begun(+h: Layout,ls: W.Locals,+a: Nat,+x: Nat) -> W.Locals:
  F.begun(wide(h),cursor(h),digit(h),sign(h),end_slot(h),ready(h,ls,a,x),a,x)

def same_image(+h: Layout,+ls: W.Locals,+x: Nat,b: Bool) ->
  {W.shared(F.converted(wide(h),digit(h),sign(h),b,ls,x)) == W.shared(ls) : W.Locals}:
  match b:
    case True{}: {==}
    case False{}: {==}

def prior(+h: Layout,+before: W.Locals,+after: W.Locals,kept: I.kept(cursor(h),digit(h),before,after)) ->
  {W.shared(after) == W.shared(before) : W.Locals}:
  (p,_) = kept
  p

def held(+h: Layout,+k: Nat,+a: Nat,+x: Nat,+w: W.Slot,+ls: W.Locals,+ns: W.Locals,
         track: I.tracked(wide(h),cursor(h),digit(h),begun(h,ls,a,x),ns),
         +ki: F.different(k,cursor(h)),+kj: F.different(k,digit(h)),ks: F.different(k,sign(h)),+uk: F.different(end_slot(h),k),
         value: {W.get(ready(h,ls,a,x),k) == w : W.Slot}) ->
  {W.get(X.saved(end_slot(h),S.count(S.signed_digits(x)),ns),k) == w : W.Slot}:
  +b = Z.high(63n,x)
  +first = ready(h,ls,a,x)
  +middle = F.converted(wide(h),digit(h),sign(h),b,first,x)
  +end = Nat.add(32n,a)
  +base = F.saved(cursor(h),end_slot(h),end,middle)
  X.retained(end_slot(h),k,ns,S.count(S.signed_digits(x)),w,uk,
    Format.read(wide(h),cursor(h),digit(h),k,base,ns,w,track,ki,kj,
      F.preserved(cursor(h),end_slot(h),k,end,middle,w,ki,uk,
        Equal.trans(W.Slot,W.get(middle,k),W.get(first,k),w,F.unchanged(wide(h),digit(h),sign(h),k,b,first,x,kj,ks),value))))

def held_inputs(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+ns: W.Locals,+a: Nat,+x: Nat,
         +track: I.tracked(wide(h),cursor(h),digit(h),begun(h,ls,a,x),ns),inputs: Inputs(h,base,ls),
         base_frame: {W.get(ls,frame(h)) == W.Frame{0n} : W.Slot},
         out: {W.get(ls,dest(h)) == A.out(ptr,xs,cap(h)) : W.Slot},
         memory: {W.shared(ns) == W.shared(base) : W.Locals}) ->
  Stable(h,base,ptr,xs,X.saved(end_slot(h),S.count(S.signed_digits(x)),ns)):
  match h:
    case Thread{}:
      (one,two,three) = inputs
      (memory,
       (held(Thread{},1n,a,x,W.get(base,1n),ls,ns,track,{==},{==},{==},{==},one),
        held(Thread{},2n,a,x,W.get(base,2n),ls,ns,track,{==},{==},{==},{==},two),
        held(Thread{},3n,a,x,W.get(base,3n),ls,ns,track,{==},{==},{==},{==},three)),
       held(Thread{},4n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},base_frame),
       held(Thread{},5n,a,x,A.out(ptr,xs,405n),ls,ns,track,{==},{==},{==},{==},out))
    case Stage{}:
      (memory,
       held(Stage{},0n,a,x,W.get(base,0n),ls,ns,track,{==},{==},{==},{==},inputs),
       held(Stage{},2n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},base_frame),
       held(Stage{},3n,a,x,A.out(ptr,xs,542n),ls,ns,track,{==},{==},{==},{==},out))
    case Declarations{}:
      (memory,
       held(Declarations{},1n,a,x,W.get(base,1n),ls,ns,track,{==},{==},{==},{==},inputs),
       held(Declarations{},2n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},base_frame),
       held(Declarations{},3n,a,x,A.out(ptr,xs,582n),ls,ns,track,{==},{==},{==},{==},out))

def kept(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+ns: W.Locals,+a: Nat,+x: Nat,
         +track: I.tracked(wide(h),cursor(h),digit(h),begun(h,ls,a,x),ns),stable: Stable(h,base,ptr,xs,ls)) ->
  Stable(h,base,ptr,xs,X.saved(end_slot(h),S.count(S.signed_digits(x)),ns)):
  (shared,inputs,base_frame,out) = stable
  +first = begun(h,ls,a,x)
  same = prior(h,first,ns,I.visible(wide(h),cursor(h),digit(h),first,ns,track))
  memory = Equal.trans(W.Locals,W.shared(ns),W.shared(first),W.shared(base),same,
    Equal.trans(W.Locals,W.shared(first),W.shared(ls),W.shared(base),
      same_image(h,ready(h,ls,a,x),x,Z.high(63n,x)),shared))
  held_inputs(h,base,ptr,xs,ls,ns,a,x,track,inputs,base_frame,out,memory)

# A parametric format theorem. The caller supplies the instruction
# sequence with this particular suffix and its proof for any inputs.
def Field(+h: Layout,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+a: Nat,+x: Nat,
          +code: W.Code,+tail: W.Code,+m: Nat) -> Type:
  @+ls:W.Locals -> @+mem:W.Locals -> {W.get(ls,dest(h)) == A.out(ptr,xs,cap(h)) : W.Slot} ->
    G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),cap(h)) ->
    Format.Appended(wide(h),site(h),rest(h),cursor(h),digit(h),end_slot(h),begun(h,ls,a,x),tail,
      W.Saved{},xs,ys,cap(h),top(h),Nat.add(32n,a),mem,S.signed_digits(x),m,
      run(h,code,ready(h,ls,a,x),xs,ys,mem,m))

def continue_at(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,
                +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+a: Nat,+x: Nat,
                +ls: W.Locals,+mem: W.Locals,+v: S.Value,stable: Stable(h,base,ptr,xs,ls),
                fit: G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),Nat.add(n,21n)),
                proof: Format.Appended(wide(h),site(h),rest(h),cursor(h),digit(h),end_slot(h),begun(h,ls,a,x),tail,
                  W.Saved{},xs,ys,cap(h),top(h),Nat.add(32n,a),mem,S.signed_digits(x),m,v),
                later: Writes(h,base,ptr,xs,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs)) ->
  {v == S.Good{S.Buffer{xs,zs}} : S.Value}:
  (+at,+ns,done,_,_,_,history) = proof
  +data = S.signed_digits(x)
  +more = S.concat(ys,data)
  +saved = X.saved(end_slot(h),S.count(data),ns)
  +frame = D.digits(data,at,mem)
  Equal.trans(S.Value,v,run(h,tail,saved,xs,more,frame,m),S.Good{S.Buffer{xs,zs}},done,
    later(saved,frame,kept(h,base,ptr,xs,ls,ns,a,x,history,stable),
      %Equal.sym(Nat,S.count(more),Nat.add(S.count(ys),S.count(data)),Store.count(ys,data)) :
        G.Le(_,Nat.add(n,21n))
      fit))

# The code preparing a field can read a parameter or a record, and
# chooses a fresh 32-byte section of the same scratch frame.
def Load(+h: Layout,+base: W.Locals,+x: Nat,+a: Nat,+prefix: J.Prefix) -> Type:
  @+ls:W.Locals -> @+st:W.State -> @+m:Nat ->
    Inputs(h,base,ls) -> {W.get(ls,frame(h)) == W.Frame{0n} : W.Slot} ->
    {I.path(D.proceed(site(h),J.emit(prefix,W.End{}),T.run(ls,st),m,10n)) ==
     T.run(ready(h,ls,a,x),st) : W.Flow}

def number_at(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+code: W.Code,
              +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+prefix: J.Prefix,+a: Nat,+x: Nat,
              load: Load(h,base,x,a,prefix),field: Field(h,ptr,xs,ys,a,x,code,tail,m),
              enough: G.Le(Nat.add(n,21n),cap(h)),
              later: Writes(h,base,ptr,xs,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs),
              +ls: W.Locals,+mem: W.Locals,stable: Stable(h,base,ptr,xs,ls),fit: G.Le(S.count(ys),n)) ->
  {run(h,J.emit(prefix,code),ls,xs,ys,mem,m) == S.Good{S.Buffer{xs,zs}} : S.Value}:
  (shared,inputs,+base_frame,out) = stable
  +held : {W.get(ls,dest(h)) == A.out(ptr,xs,cap(h)) : W.Slot} = out
  +first = prefix
  +input = start(h,ls,xs,ys,mem)
  +prepared = ready(h,ls,a,x)
  +output = start(h,prepared,xs,ys,mem)
  +end = Nat.add(n,21n)
  +used = Nat.add(S.count(ys),S.count(S.signed_digits(x)))
  Use.twice(Inputs(h,base,ls),{R.after(site(h),rest(h),J.emit(first,code),input,m) == S.Good{S.Buffer{xs,zs}} : S.Value},
    twice(h,base,ls,inputs),before => after =>
  Use.twice(G.Le(used,end),{R.after(site(h),rest(h),J.emit(first,code),input,m) == S.Good{S.Buffer{xs,zs}} : S.Value},
    C.twice(used,1n+end,Format.space(x,S.count(ys),end,G.right(21n,S.count(ys),n,fit))),room => next =>
    Equal.trans(S.Value,R.after(site(h),rest(h),J.emit(first,code),input,m),
      R.after(site(h),rest(h),code,output,m),S.Good{S.Buffer{xs,zs}},
      R.forward(site(h),rest(h),first,code,input,output,m,
        load(ls,buffer(h,xs,ys,mem),m,before,base_frame)),
      continue_at(h,base,ptr,xs,ys,n,tail,m,zs,a,x,ls,mem,R.after(site(h),rest(h),code,output,m),
        (shared,after,base_frame,held),next,field(ls,mem,held,G.chain(used,end,cap(h),room,enough)),later))))

def number(+h: Layout,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+code: W.Code,
           +tail: W.Code,+m: Nat,+zs: List<&2,Nat>,+prefix: J.Prefix,+a: Nat,+x: Nat,
           load: Load(h,base,x,a,prefix),field: Field(h,ptr,xs,ys,a,x,code,tail,m),
           enough: G.Le(Nat.add(n,21n),cap(h)),
           later: Writes(h,base,ptr,xs,S.concat(ys,S.signed_digits(x)),Nat.add(n,21n),tail,m,zs)) ->
  Writes(h,base,ptr,xs,ys,n,J.emit(prefix,code),m,zs):
  +ls => +mem => stable => fit =>
    number_at(h,base,ptr,xs,ys,n,code,tail,m,zs,prefix,a,x,load,field,enough,later,ls,mem,stable,fit)
