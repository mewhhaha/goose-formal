import Base
import ./Bounds.bend as B
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./DecimalWrite.bend as Text
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlinePush.bend as P
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./Signed.bend as Z
import ./Store.bend as Store
import ./Target.bend as Target
import ./Threshold.bend as H
import ./Wasm.bend as W

# One input byte slice followed by '=', a signed word and a newline.
# The capacity is relative to the original prefix, not to an empty buffer.
def capacity(tag: List<&2,Nat>) -> Nat:
  Nat.add(66n,S.count(tag))

def field(tag: List<&2,Nat>) -> List<&2,Nat>:
  S.append(tag,61n)

def message(tag: List<&2,Nat>,x: Nat) -> List<&2,Nat>:
  S.concat(field(tag),S.signed_digits(x))

def result(xs: List<&2,Nat>,tag: List<&2,Nat>,x: Nat) -> S.Atom:
  S.Buffer{xs,S.append(message(tag,x),10n)}

def view(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,b: Bool) -> S.Value:
  S.bind(S.within(b,S.Good{S.Buffer{xs,tag}}),
    +v => S.bind(S.apply(~S.push,v,S.word(61n)),
      +out => S.bind(S.apply(~S.splice,out,S.signed_text(S.word(x))),
        +more => S.bind(S.apply(~S.push,more,S.word(10n)),+last => last))))

def source(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat) ->
  {view(xs,tag,x,Nat.is_eq(S.count(tag),S.count(tag))) == S.Good{result(xs,tag,x)} : S.Value}:
  +n = S.count(tag)
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {view(xs,tag,x,_) == S.Good{result(xs,tag,x)} : S.Value}
  {==}

def enough(+tag: List<&2,Nat>) -> G.Le(Nat.add(S.count(field(tag)),21n),Nat.add(65n,S.count(tag))):
  +n = S.count(tag)
  %Equal.sym(Nat,S.count(field(tag)),1n+n,P.count(tag,61n)) :
    G.Le(Nat.add(_,21n),Nat.add(65n,n))
  %Equal.sym(Nat,Nat.add(1n+n,21n),Nat.add(21n,1n+n),B.swap(1n+n,21n)) :
    G.Le(_,Nat.add(65n,n))
  Text.after_prefix(43n,Nat.add(22n,n))

def fits(+tag: List<&2,Nat>,+x: Nat) -> G.Le(Nat.add(S.count(field(tag)),S.count(S.signed_digits(x))),capacity(tag)):
  +n = S.count(field(tag))
  Format.space(x,n,capacity(tag),B.weaken(Nat.add(n,21n),capacity(tag),enough(tag)))

def spare(+tag: List<&2,Nat>,+x: Nat) -> G.Le(1n+S.count(message(tag,x)),capacity(tag)):
  +head = field(tag)
  +zs = S.signed_digits(x)
  %Equal.sym(Nat,S.count(message(tag,x)),Nat.add(S.count(head),S.count(zs)),Store.count(head,zs)) :
    G.Le(1n+_,capacity(tag))
  Format.space(x,S.count(head),Nat.add(65n,S.count(tag)),enough(tag))

# The frame prologue, one block, and restoration of the saved pointer.
def site() -> D.Site:
  D.Site{0n,11n,48n}

def closing() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.WriteFrame{},W.End{}}}

def rest() -> D.Rest:
  D.Later{closing(),D.Returns{}}

def block() -> W.Code:
  Cut.block(20n,Target.code())

def opened(body: W.Code) -> W.Code:
  Cut.take(20n,Target.code(),W.Block{body,closing()})

def start(+xs: List<&2,Nat>,+tag: List<&2,Nat>,x: Nat,ptr: Nat,addr: Nat) -> W.Locals:
  W.SetAt{4n,W.Frame{32n},W.SetAt{3n,W.Frame{0n},Target.inputs(xs,tag,x,ptr,addr)}}

def seed(+xs: List<&2,Nat>,+tag: List<&2,Nat>,x: Nat,ptr: Nat,addr: Nat) -> W.Flow:
  T.run(start(xs,tag,x,ptr,addr),A.complete(W.Saved{},xs,[],capacity(tag),32n,W.BaseLocals{}))

def begin(+body: W.Code,+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat) ->
  {W.run(opened(body),Target.inputs(xs,tag,x,ptr,addr),m) ==
   R.after(site(),rest(),body,seed(xs,tag,x,ptr,addr),m) : S.Value}:
  {==}

# The two inline writes preceding the format call.
def lead() -> J.Prefix:
  J.prefix(Cut.take(147n,block(),W.End{}))

def tail() -> W.Code:
  Cut.after(169n,block())

def packed(+xs: List<&2,Nat>,+tag: List<&2,Nat>,x: Nat,+ptr: Nat,+addr: Nat) -> W.Locals:
  +n = S.count(tag)
  +cap = capacity(tag)
  +init = start(xs,tag,x,ptr,addr)
  first : W.Locals = W.SetAt{10n,W.Packed{addr,n,tag},W.SetAt{4n,A.out(ptr,xs,cap),init}}
  held : W.Locals = W.SetAt{11n,W.Long{n},W.SetAt{6n,W.Used{n,cap},W.SetAt{11n,W.Used64{n,cap},W.SetAt{5n,W.Offset{n},first}}}}
  W.SetAt{9n,W.Frontier{n,cap},W.SetAt{8n,W.Frontier{0n,cap},W.SetAt{7n,W.Pool{},held}}}

def pushed(+ptr: Nat,+xs: List<&2,Nat>,+n: Nat,+cap: Nat,b: Nat,ls: W.Locals) -> W.Locals:
  held : W.Locals = W.SetAt{10n,W.Long{1n},W.SetAt{6n,W.Used{1n+n,cap},W.SetAt{5n,W.Small{b},W.SetAt{4n,A.out(ptr,xs,cap),ls}}}}
  W.SetAt{9n,W.Frontier{Nat.add(n,1n),cap},W.SetAt{8n,W.Frontier{n,cap},W.SetAt{7n,W.Pool{},held}}}

def ready(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,addr: Nat) -> W.Locals:
  +cap = capacity(tag)
  ls = pushed(ptr,xs,S.count(tag),cap,61n,packed(xs,tag,x,ptr,addr))
  W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{0n},W.SetAt{10n,W.Wide{x},W.SetAt{4n,A.out(ptr,xs,cap),ls}}}}

def current(+xs: List<&2,Nat>,+tag: List<&2,Nat>,x: Nat,ptr: Nat,addr: Nat) -> W.Flow:
  T.run(ready(xs,tag,x,ptr,addr),A.complete(W.Saved{},xs,field(tag),capacity(tag),32n,W.BaseLocals{}))

def checks(+part: Bool,+same: Bool,+less: Bool,+one: Bool,f: W.Flow) -> W.Flow:
  A.bounds(part,part,A.guard(same,A.guard(part,P.pushed(less,one,same,f))))

def checked(+n: Nat,+cap: Nat,f: W.Flow) -> W.Flow:
  checks(Nat.is_le(n,cap),Nat.is_eq(n,n),Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),f)

def accept(+n: Nat,+f: W.Flow) ->
  {checked(n,Nat.add(66n,n),f) == f : W.Flow}:
  +cap = Nat.add(66n,n)
  +under = Nat.is_lt(n,cap)
  +ok = Nat.is_le(Nat.add(n,1n),cap)
  %Equal.sym(Bool,Nat.is_le(n,cap),True{},H.le(n,cap,Text.after_prefix(66n,n))) :
    {checks(_,Nat.is_eq(n,n),under,ok,f) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {checks(True{},_,under,ok,f) == f : W.Flow}
  %Seq.reflexive(n) : {P.pushed(under,ok,_,f) == f : W.Flow}
  P.allowed(n,cap,f,C.twice(1n+n,1n+cap,Text.after_prefix(65n,n)))

def prefix(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat) ->
  {I.path(D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,x,ptr,addr),m,10n)) ==
   checked(S.count(tag),capacity(tag),
     T.run(ready(xs,tag,x,ptr,addr),P.longer(xs,tag,capacity(tag),32n,W.BaseLocals{},61n))) : W.Flow}:
  {==}

def prepared(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat) ->
  {I.path(D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,x,ptr,addr),m,10n)) == current(xs,tag,x,ptr,addr) : W.Flow}:
  +ns = ready(xs,tag,x,ptr,addr)
  +cap = capacity(tag)
  +st = P.longer(xs,tag,cap,32n,W.BaseLocals{},61n)
  +got = T.run(ns,st)
  +run = D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,x,ptr,addr),m,10n)
  %P.counters(xs,tag,cap,32n,W.BaseLocals{},61n) :
    {I.path(run) == T.run(ns,_) : W.Flow}
  Equal.trans(W.Flow,I.path(run),checked(S.count(tag),cap,got),got,
    prefix(xs,tag,x,ptr,addr,m),accept(S.count(tag),got))

# The final push reads only the original output pointer. It must not
# overwrite local 3, which the epilogue uses to restore the stack.
def ending(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,mem: W.Locals) -> W.Flow:
  T.run(pushed(ptr,xs,S.count(ys),cap,10n,ls),P.longer(xs,ys,cap,32n,mem,10n))

def newline(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
            out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot}) ->
  {I.path(D.proceed(site(),tail(),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)) ==
   P.pushed(Nat.is_lt(S.count(ys),cap),Nat.is_le(Nat.add(S.count(ys),1n),cap),Nat.is_eq(S.count(ys),S.count(ys)),
     ending(ls,ptr,xs,ys,cap,mem)) : W.Flow}:
  +n = S.count(ys)
  +st = A.complete(W.Saved{},xs,ys,cap,32n,mem)
  +last = ending(ls,ptr,xs,ys,cap,mem)
  %Equal.sym(W.Slot,W.get(ls,0n),A.out(ptr,xs,cap),out) :
    {I.path(D.proceed(site(),Cut.after(1n,tail()),W.push(_,ls,W.EmptyStack{},st),m,10n)) ==
      P.pushed(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),last) : W.Flow}
  {==}

def closed(+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
           frame: {W.get(ls,3n) == W.Frame{0n} : W.Slot}) ->
  {D.settle(site(),rest(),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n) ==
   S.Good{S.Buffer{xs,ys}} : S.Value}:
  +st = A.complete(W.Saved{},xs,ys,cap,32n,mem)
  %Equal.sym(W.Slot,W.get(ls,3n),W.Frame{0n},frame) :
    {R.after(site(),D.Returns{},W.Step{W.WriteFrame{},W.End{}},W.push(_,ls,W.EmptyStack{},st),m) ==
     S.Good{S.Buffer{xs,ys}} : S.Value}
  P.observed(xs,ys,cap)

def suffix(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
           out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot},
           frame: {W.get(ls,3n) == W.Frame{0n} : W.Slot},room: G.Le(1n+S.count(ys),cap)) ->
  {R.after(site(),rest(),tail(),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m) ==
   S.Good{S.Buffer{xs,S.append(ys,10n)}} : S.Value}:
  +n = S.count(ys)
  +new = S.append(ys,10n)
  +answer : S.Value = S.Good{S.Buffer{xs,new}}
  +last = ending(ls,ptr,xs,ys,cap,mem)
  +st = A.complete(W.Saved{},xs,ys,cap,32n,mem)
  +run = D.proceed(site(),tail(),T.run(ls,st),m,10n)
  +ns = pushed(ptr,xs,n,cap,10n,ls)
  +checked = P.pushed(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),last)
  +done = D.settle(site(),rest(),last,m,10n)
  proof = Equal.trans(W.Flow,I.path(run),checked,last,newline(ls,ptr,xs,ys,cap,mem,m,out),
    P.allowed(n,cap,last,C.twice(1n+n,1n+cap,room)))
  %Equal.sym(S.Value,D.settle(site(),rest(),run,m,10n),done,R.finish(site(),rest(),run,last,m,proof)) :
    {_ == answer : S.Value}
  %Equal.sym(W.State,P.longer(xs,ys,cap,32n,mem,10n),A.complete(W.Saved{},xs,new,cap,32n,mem),
    P.counters(xs,ys,cap,32n,mem,10n)) :
    {D.settle(site(),rest(),T.run(ns,_),m,10n) == answer : S.Value}
  closed(ns,xs,new,cap,mem,m,frame)

def begun(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,addr: Nat) -> W.Locals:
  F.begun(True{},7n,10n,6n,5n,ready(xs,tag,x,ptr,addr),0n,x)

# The input buffer and saved frame are both below the temporaries.
def held(+k: Nat,+x: Nat,+w: W.Slot,+ls: W.Locals,+ns: W.Locals,
         track: I.tracked(True{},7n,10n,F.begun(True{},7n,10n,6n,5n,ls,0n,x),ns),
         +ki: F.different(k,7n),+kj: F.different(k,10n),ks: F.different(k,6n),+uk: F.different(5n,k),
         value: {W.get(ls,k) == w : W.Slot}) ->
  {W.get(X.saved(5n,S.count(S.signed_digits(x)),ns),k) == w : W.Slot}:
  +b = Z.high(63n,x)
  +middle = F.converted(True{},10n,6n,b,ls,x)
  +base = F.saved(7n,5n,32n,middle)
  X.retained(5n,k,ns,S.count(S.signed_digits(x)),w,uk,
    Format.read(True{},7n,10n,k,base,ns,w,track,ki,kj,
      F.preserved(7n,5n,k,32n,middle,w,ki,uk,
        Equal.trans(W.Slot,W.get(middle,k),W.get(ls,k),w,F.unchanged(True{},10n,6n,k,b,ls,x,kj,ks),value))))

def Appended(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat,v: S.Value) -> Type:
  Format.Appended(True{},site(),rest(),7n,10n,5n,begun(xs,tag,x,ptr,addr),tail(),
    W.Saved{},xs,field(tag),capacity(tag),32n,32n,W.BaseLocals{},S.signed_digits(x),m,v)

def finish(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat,+v: S.Value,
           proof: Appended(xs,tag,x,ptr,addr,m,v)) ->
  {v == S.Good{result(xs,tag,x)} : S.Value}:
  (+at,+ls,done,_,_,_,prior) = proof
  +cap = capacity(tag)
  +zs = message(tag,x)
  +base = ready(xs,tag,x,ptr,addr)
  +data = S.signed_digits(x)
  +mem = D.digits(data,at,W.BaseLocals{})
  +ns = X.saved(5n,S.count(data),ls)
  +end = T.run(ns,A.complete(W.Saved{},xs,zs,cap,32n,mem))
  +track : I.tracked(True{},7n,10n,begun(xs,tag,x,ptr,addr),ls) = prior
  Equal.trans(S.Value,v,R.after(site(),rest(),tail(),end,m),S.Good{result(xs,tag,x)},done,
    suffix(ns,ptr,xs,zs,cap,mem,m,
      held(0n,x,A.out(ptr,xs,cap),base,ls,track,{==},{==},{==},{==},{==}),
      held(3n,x,W.Frame{0n},base,ls,track,{==},{==},{==},{==},{==}),spare(tag,x)))

# The equation with Target.code is checked after putting the quoted
# prefix, actual signed format site, tail and epilogue back together.
def written(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+x: Nat,+ptr: Nat,+addr: Nat,+m: Nat,+code: W.Code,
            link: {Target.code() == opened(J.emit(lead(),code)) : W.Code},
            proof: Appended(xs,tag,x,ptr,addr,m,R.after(site(),rest(),code,current(xs,tag,x,ptr,addr),m))) ->
  {W.run(Target.code(),Target.inputs(xs,tag,x,ptr,addr),m) == S.Good{result(xs,tag,x)} : S.Value}:
  +ls = Target.inputs(xs,tag,x,ptr,addr)
  +ops = J.emit(lead(),code)
  +entry = seed(xs,tag,x,ptr,addr)
  +start = R.after(site(),rest(),ops,entry,m)
  +mid = R.after(site(),rest(),code,current(xs,tag,x,ptr,addr),m)
  +out : S.Value = S.Good{result(xs,tag,x)}
  %Equal.sym(W.Code,Target.code(),opened(ops),link) :
    {W.run(_,ls,m) == out : S.Value}
  %Equal.sym(S.Value,W.run(opened(ops),ls,m),start,begin(ops,xs,tag,x,ptr,addr,m)) :
    {_ == out : S.Value}
  Equal.trans(S.Value,start,mid,out,
    R.forward(site(),rest(),lead(),code,entry,current(xs,tag,x,ptr,addr),m,prepared(xs,tag,x,ptr,addr,m)),
    finish(xs,tag,x,ptr,addr,m,mid,proof))
