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

# Count the added bytes in the tag, separators, signed decimal length,
# payload and final newline. The caller retains the original buffer.
def capacity(tag: List<&2,Nat>,data: List<&2,Nat>) -> Nat:
  Nat.add(Nat.add(67n,S.count(tag)),S.count(data))

def field(tag: List<&2,Nat>) -> List<&2,Nat>:
  S.append(tag,61n)

def message(tag: List<&2,Nat>,x: Nat) -> List<&2,Nat>:
  S.concat(field(tag),S.signed_digits(x))

def enough(+tag: List<&2,Nat>) -> G.Le(Nat.add(S.count(field(tag)),21n),Nat.add(65n,S.count(tag))):
  +n = S.count(tag)
  %Equal.sym(Nat,S.count(field(tag)),1n+n,P.count(tag,61n)) :
    G.Le(Nat.add(_,21n),Nat.add(65n,n))
  %Equal.sym(Nat,Nat.add(1n+n,21n),Nat.add(21n,1n+n),B.swap(1n+n,21n)) :
    G.Le(_,Nat.add(65n,n))
  Text.after_prefix(43n,Nat.add(22n,n))

def head(tag: List<&2,Nat>,+data: List<&2,Nat>) -> List<&2,Nat>:
  S.append(message(tag,S.count(data)),58n)

def result(xs: List<&2,Nat>,tag: List<&2,Nat>,+data: List<&2,Nat>) -> S.Atom:
  S.Buffer{xs,S.append(S.concat(head(tag,data),data),10n)}

def payload(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,ok: Bool) -> S.Value:
  S.bind(S.within(ok,S.Good{S.Buffer{xs,S.concat(head(tag,data),data)}}),
    +more => S.bind(S.apply(~S.push,more,S.word(10n)),+last => last))

def complete(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  {payload(xs,tag,data,Nat.is_eq(S.count(data),S.count(data))) == S.Good{result(xs,tag,data)} : S.Value}:
  +n = S.count(data)
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {payload(xs,tag,data,_) == S.Good{result(xs,tag,data)} : S.Value}
  {==}

def view(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,ok: Bool) -> S.Value:
  S.bind(S.within(ok,S.Good{S.Buffer{xs,tag}}),
    +a => S.bind(S.apply(~S.push,a,S.word(61n)),
      +b => S.bind(S.apply(~S.splice,b,S.signed_text(S.word(S.count(data)))),
        +c => S.bind(S.apply(~S.push,c,S.word(58n)),
          +d => S.bind(S.apply(~S.splice,d,S.view(data)),
            +e => S.bind(S.apply(~S.push,e,S.word(10n)),+last => last))))))

def source(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  {view(xs,tag,data,Nat.is_eq(S.count(tag),S.count(tag))) == S.Good{result(xs,tag,data)} : S.Value}:
  +n = S.count(tag)
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {view(xs,tag,data,_) == S.Good{result(xs,tag,data)} : S.Value}
  complete(xs,tag,data)

def extra(+n: Nat,+size: Nat) -> G.Le(n,Nat.add(n,size)):
  %Equal.sym(Nat,Nat.add(n,size),Nat.add(size,n),B.swap(n,size)) : G.Le(n,_)
  Text.after_prefix(size,n)

def room(+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  G.Le(Nat.add(66n,S.count(tag)),capacity(tag,data)):
  +n = Nat.add(66n,S.count(tag))
  B.weaken(n,1n+Nat.add(n,S.count(data)),extra(n,S.count(data)))

def fits(+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  G.Le(Nat.add(S.count(field(tag)),S.count(S.signed_digits(S.count(data)))),capacity(tag,data)):
  +n = S.count(field(tag))
  +size = Nat.add(65n,S.count(tag))
  Format.space(S.count(data),n,capacity(tag,data),
    G.chain(Nat.add(n,21n),1n+size,capacity(tag,data),
      B.weaken(Nat.add(n,21n),1n+size,enough(tag)),room(tag,data)))

def colon_room(+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  G.Le(1n+S.count(message(tag,S.count(data))),Nat.add(66n,S.count(tag))):
  +a = field(tag)
  +b = S.signed_digits(S.count(data))
  %Equal.sym(Nat,S.count(message(tag,S.count(data))),Nat.add(S.count(a),S.count(b)),Store.count(a,b)) :
    G.Le(1n+_,Nat.add(66n,S.count(tag)))
  Format.space(S.count(data),S.count(a),Nat.add(65n,S.count(tag)),enough(tag))

def copy_room(+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  G.Le(1n+Nat.add(S.count(head(tag,data)),S.count(data)),capacity(tag,data)):
  +prior = message(tag,S.count(data))
  %Equal.sym(Nat,S.count(head(tag,data)),1n+S.count(prior),P.count(prior,58n)) :
    G.Le(1n+Nat.add(_,S.count(data)),capacity(tag,data))
  G.right(S.count(data),1n+S.count(prior),Nat.add(66n,S.count(tag)),colon_room(tag,data))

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

def start(+xs: List<&2,Nat>,+tag: List<&2,Nat>,data: List<&2,Nat>,ptr: Nat,addr: Nat,value: Nat) -> W.Locals:
  W.SetAt{4n,W.Frame{32n},W.SetAt{3n,W.Frame{0n},Target.inputs(xs,tag,data,ptr,addr,value)}}

def seed(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,ptr: Nat,addr: Nat,value: Nat) -> W.Flow:
  T.run(start(xs,tag,data,ptr,addr,value),A.complete(W.Saved{},xs,[],capacity(tag,data),32n,W.BaseLocals{}))

def begin(+body: W.Code,+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat) ->
  {W.run(opened(body),Target.inputs(xs,tag,data,ptr,addr,value),m) ==
   R.after(site(),rest(),body,seed(xs,tag,data,ptr,addr,value),m) : S.Value}:
  {==}

# The packed slice append and the following one-byte push.
def lead() -> J.Prefix:
  J.prefix(Cut.take(149n,block(),W.End{}))

def packed(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,addr: Nat,+cap: Nat,ls: W.Locals) -> W.Locals:
  +n = S.count(ys)
  +by = S.count(data)
  +size = Nat.add(n,by)
  first : W.Locals = W.SetAt{10n,W.Packed{addr,by,data},W.SetAt{4n,A.out(ptr,xs,cap),ls}}
  held : W.Locals = W.SetAt{11n,W.Long{by},W.SetAt{6n,W.Used{size,cap},W.SetAt{11n,W.Used64{size,cap},W.SetAt{5n,W.Offset{by},first}}}}
  W.SetAt{9n,W.Frontier{size,cap},W.SetAt{8n,W.Frontier{n,cap},W.SetAt{7n,W.Pool{},held}}}

def pushed(+ptr: Nat,+xs: List<&2,Nat>,+n: Nat,+cap: Nat,b: Nat,ls: W.Locals) -> W.Locals:
  held : W.Locals = W.SetAt{10n,W.Long{1n},W.SetAt{6n,W.Used{1n+n,cap},W.SetAt{5n,W.Small{b},W.SetAt{4n,A.out(ptr,xs,cap),ls}}}}
  W.SetAt{9n,W.Frontier{Nat.add(n,1n),cap},W.SetAt{8n,W.Frontier{n,cap},W.SetAt{7n,W.Pool{},held}}}

def ready(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,value: Nat) -> W.Locals:
  +cap = capacity(tag,data)
  +init = start(xs,tag,data,ptr,addr,value)
  ls = pushed(ptr,xs,S.count(tag),cap,61n,packed(xs,[],tag,ptr,addr,cap,init))
  W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{0n},W.SetAt{10n,W.Long{S.count(data)},W.SetAt{4n,A.out(ptr,xs,cap),ls}}}}

def current(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,ptr: Nat,addr: Nat,value: Nat) -> W.Flow:
  T.run(ready(xs,tag,data,ptr,addr,value),A.complete(W.Saved{},xs,field(tag),capacity(tag,data),32n,W.BaseLocals{}))

def checks(+part: Bool,+same: Bool,+less: Bool,+one: Bool,f: W.Flow) -> W.Flow:
  A.bounds(part,part,A.guard(same,A.guard(part,P.pushed(less,one,same,f))))

def checked(+n: Nat,+cap: Nat,f: W.Flow) -> W.Flow:
  checks(Nat.is_le(n,cap),Nat.is_eq(n,n),Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),f)

def accept(+n: Nat,+cap: Nat,+f: W.Flow,space: G.Le(1n+n,cap) & G.Le(1n+n,cap)) ->
  {checked(n,cap,f) == f : W.Flow}:
  (first,second) = space
  +under = Nat.is_lt(n,cap)
  +ok = Nat.is_le(Nat.add(n,1n),cap)
  %Equal.sym(Bool,Nat.is_le(n,cap),True{},H.le(n,cap,G.chain(n,1n+n,cap,Text.after_prefix(1n,n),first))) :
    {checks(_,Nat.is_eq(n,n),under,ok,f) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {checks(True{},_,under,ok,f) == f : W.Flow}
  %Seq.reflexive(n) : {P.pushed(under,ok,_,f) == f : W.Flow}
  P.allowed(n,cap,f,C.twice(1n+n,1n+cap,second))

def prefix(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat) ->
  {I.path(D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,data,ptr,addr,value),m,10n)) ==
   checked(S.count(tag),capacity(tag,data),
     T.run(ready(xs,tag,data,ptr,addr,value),P.longer(xs,tag,capacity(tag,data),32n,W.BaseLocals{},61n))) : W.Flow}:
  {==}

def prepared(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat) ->
  {I.path(D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,data,ptr,addr,value),m,10n)) == current(xs,tag,data,ptr,addr,value) : W.Flow}:
  +ns = ready(xs,tag,data,ptr,addr,value)
  +cap = capacity(tag,data)
  +st = P.longer(xs,tag,cap,32n,W.BaseLocals{},61n)
  +got = T.run(ns,st)
  +run = D.proceed(site(),J.emit(lead(),W.End{}),seed(xs,tag,data,ptr,addr,value),m,10n)
  %P.counters(xs,tag,cap,32n,W.BaseLocals{},61n) :
    {I.path(run) == T.run(ns,_) : W.Flow}
  Equal.trans(W.Flow,I.path(run),checked(S.count(tag),cap,got),got,
    prefix(xs,tag,data,ptr,addr,value,m),accept(S.count(tag),cap,got,
      C.twice(1n+S.count(tag),1n+cap,G.chain(1n+S.count(tag),Nat.add(66n,S.count(tag)),cap,
        Text.after_prefix(65n,1n+S.count(tag)),room(tag,data)))))

# The epilogue is preceded by a separator, one bulk copy and a newline.
def colon() -> J.Prefix:
  J.prefix(Cut.take(62n,Cut.after(171n,block()),W.End{}))

def copy() -> J.Prefix:
  J.prefix(Cut.take(75n,Cut.after(233n,block()),W.End{}))

def tail() -> W.Code:
  Cut.after(308n,block())

def remaining() -> W.Code:
  J.emit(colon(),J.emit(copy(),tail()))

# Emit the separator and retain the slice for the following bulk copy.
def advanced(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,mem: W.Locals) -> W.Flow:
  T.run(pushed(ptr,xs,S.count(ys),cap,58n,ls),P.longer(xs,ys,cap,32n,mem,58n))

def separator(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
            out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot}) ->
  {I.path(D.proceed(site(),J.emit(colon(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)) ==
   P.pushed(Nat.is_lt(S.count(ys),cap),Nat.is_le(Nat.add(S.count(ys),1n),cap),Nat.is_eq(S.count(ys),S.count(ys)),
     advanced(ls,ptr,xs,ys,cap,mem)) : W.Flow}:
  +n = S.count(ys)
  +st = A.complete(W.Saved{},xs,ys,cap,32n,mem)
  +last = advanced(ls,ptr,xs,ys,cap,mem)
  %Equal.sym(W.Slot,W.get(ls,0n),A.out(ptr,xs,cap),out) :
    {I.path(D.proceed(site(),Cut.after(1n,J.emit(colon(),W.End{})),W.push(_,ls,W.EmptyStack{},st),m,10n)) ==
      P.pushed(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),last) : W.Flow}
  {==}

def separated(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
              out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot},room: G.Le(1n+S.count(ys),cap)) ->
  {I.path(D.proceed(site(),J.emit(colon(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)) ==
   T.run(pushed(ptr,xs,S.count(ys),cap,58n,ls),A.complete(W.Saved{},xs,S.append(ys,58n),cap,32n,mem)) : W.Flow}:
  +n = S.count(ys)
  +end = advanced(ls,ptr,xs,ys,cap,mem)
  +run = D.proceed(site(),J.emit(colon(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)
  +ns = pushed(ptr,xs,n,cap,58n,ls)
  +checked = P.pushed(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),end)
  %P.counters(xs,ys,cap,32n,mem,58n) :
    {I.path(run) == T.run(ns,_) : W.Flow}
  Equal.trans(W.Flow,I.path(run),checked,end,separator(ls,ptr,xs,ys,cap,mem,m,out),
    P.allowed(n,cap,end,C.twice(1n+n,1n+cap,room)))

def copying(+by: Nat,+n: Nat,+cap: Nat,same: Bool,f: W.Flow) -> W.Flow:
  +all = Nat.is_le(Nat.add(n,by),cap)
  A.bounds(Nat.is_le(by,cap),all,A.guard(same,A.guard(Bool.and(Nat.is_eq(n,n),all),f)))

def allowed_copy(+by: Nat,+n: Nat,+cap: Nat,+f: W.Flow,room: G.Le(Nat.add(n,by),cap)) ->
  {copying(by,n,cap,Nat.is_eq(by,by),f) == f : W.Flow}:
  %Equal.sym(Bool,Nat.is_eq(by,by),True{},Seq.reflexive(by)) :
    {copying(by,n,cap,_,f) == f : W.Flow}
  A.allowed(by,n,cap,f,C.twice(Nat.add(n,by),1n+cap,room))

def appended(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,
             +data: List<&2,Nat>,addr: Nat) -> W.Flow:
  +size = Nat.add(S.count(ys),S.count(data))
  T.run(packed(xs,ys,data,ptr,addr,cap,ls),A.state(W.Saved{},xs,S.concat(ys,data),size,cap,32n,mem))

def bulk(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
         +data: List<&2,Nat>,+addr: Nat,out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot},
         input: {W.get(ls,2n) == W.Packed{addr,S.count(data),data} : W.Slot}) ->
  {I.path(D.proceed(site(),J.emit(copy(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)) ==
   copying(S.count(data),S.count(ys),cap,Nat.is_eq(S.count(data),S.count(data)),appended(ls,ptr,xs,ys,cap,mem,data,addr)) : W.Flow}:
  +by = S.count(data)
  +st = A.complete(W.Saved{},xs,ys,cap,32n,mem)
  +part = J.emit(copy(),W.End{})
  +ns : W.Locals = W.SetAt{4n,A.out(ptr,xs,cap),ls}
  +end = copying(by,S.count(ys),cap,Nat.is_eq(by,by),appended(ls,ptr,xs,ys,cap,mem,data,addr))
  %Equal.sym(W.Slot,W.get(ls,0n),A.out(ptr,xs,cap),out) :
    {I.path(D.proceed(site(),Cut.after(1n,part),W.push(_,ls,W.EmptyStack{},st),m,10n)) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Packed{addr,by,data},input) :
    {I.path(D.proceed(site(),Cut.after(5n,part),W.push(_,ns,W.EmptyStack{},st),m,10n)) == end : W.Flow}
  {==}

def copied(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
           +data: List<&2,Nat>,+addr: Nat,out: {W.get(ls,0n) == A.out(ptr,xs,cap) : W.Slot},
           input: {W.get(ls,2n) == W.Packed{addr,S.count(data),data} : W.Slot},
           room: G.Le(Nat.add(S.count(ys),S.count(data)),cap)) ->
  {I.path(D.proceed(site(),J.emit(copy(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)) ==
   T.run(packed(xs,ys,data,ptr,addr,cap,ls),A.complete(W.Saved{},xs,S.concat(ys,data),cap,32n,mem)) : W.Flow}:
  +by = S.count(data)
  +n = S.count(ys)
  +run = D.proceed(site(),J.emit(copy(),W.End{}),T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem)),m,10n)
  +ns = packed(xs,ys,data,ptr,addr,cap,ls)
  +end = appended(ls,ptr,xs,ys,cap,mem,data,addr)
  %Equal.sym(Nat,S.count(S.concat(ys,data)),Nat.add(n,by),Store.count(ys,data)) :
    {I.path(run) == T.run(ns,A.state(W.Saved{},xs,S.concat(ys,data),_,cap,32n,mem)) : W.Flow}
  Equal.trans(W.Flow,I.path(run),copying(by,n,cap,Nat.is_eq(by,by),end),end,
    bulk(ls,ptr,xs,ys,cap,mem,m,data,addr,out,input),allowed_copy(by,n,cap,end,room))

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


def begun(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,ptr: Nat,addr: Nat,value: Nat) -> W.Locals:
  F.begun(False{},7n,10n,6n,5n,ready(xs,tag,data,ptr,addr,value),0n,S.count(data))

# Formatting the count must preserve the output, frame and input slice.
def held(+k: Nat,+x: Nat,+w: W.Slot,+ls: W.Locals,+ns: W.Locals,
         track: I.tracked(False{},7n,10n,F.begun(False{},7n,10n,6n,5n,ls,0n,x),ns),
         +ki: F.different(k,7n),+kj: F.different(k,10n),ks: F.different(k,6n),+uk: F.different(5n,k),
         value: {W.get(ls,k) == w : W.Slot}) ->
  {W.get(X.saved(5n,S.count(S.signed_digits(x)),ns),k) == w : W.Slot}:
  +b = Z.high(63n,x)
  +middle = F.converted(False{},10n,6n,b,ls,x)
  +base = F.saved(7n,5n,32n,middle)
  X.retained(5n,k,ns,S.count(S.signed_digits(x)),w,uk,
    Format.read(False{},7n,10n,k,base,ns,w,track,ki,kj,
      F.preserved(7n,5n,k,32n,middle,w,ki,uk,
        Equal.trans(W.Slot,W.get(middle,k),W.get(ls,k),w,F.unchanged(False{},10n,6n,k,b,ls,x,kj,ks),value))))

def Appended(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat,v: S.Value) -> Type:
  Format.Appended(False{},site(),rest(),7n,10n,5n,begun(xs,tag,data,ptr,addr,value),remaining(),
    W.Saved{},xs,field(tag),capacity(tag,data),32n,32n,W.BaseLocals{},S.signed_digits(S.count(data)),m,v)

def space(+tag: List<&2,Nat>,+data: List<&2,Nat>) ->
  G.Le(1n+S.count(S.concat(head(tag,data),data)),capacity(tag,data)):
  +ys = head(tag,data)
  %Equal.sym(Nat,S.count(S.concat(ys,data)),Nat.add(S.count(ys),S.count(data)),Store.count(ys,data)) :
    G.Le(1n+_,capacity(tag,data))
  copy_room(tag,data)

def after_count(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+value: Nat,+m: Nat,
                +ns: W.Locals,+mem: W.Locals,+out: {W.get(ns,0n) == A.out(ptr,xs,capacity(tag,data)) : W.Slot},
                input: {W.get(ns,2n) == W.Packed{value,S.count(data),data} : W.Slot},
                frame: {W.get(ns,3n) == W.Frame{0n} : W.Slot}) ->
  {R.after(site(),rest(),remaining(),T.run(ns,A.complete(W.Saved{},xs,message(tag,S.count(data)),capacity(tag,data),32n,mem)),m) ==
   S.Good{result(xs,tag,data)} : S.Value}:
  +cap = capacity(tag,data)
  +n = S.count(data)
  +zs = message(tag,n)
  +ys = head(tag,data)
  +added = S.concat(ys,data)
  +start = T.run(ns,A.complete(W.Saved{},xs,zs,cap,32n,mem))
  +ls = pushed(ptr,xs,S.count(zs),cap,58n,ns)
  +middle = T.run(ls,A.complete(W.Saved{},xs,ys,cap,32n,mem))
  +last = packed(xs,ys,data,ptr,value,cap,ls)
  +finish = T.run(last,A.complete(W.Saved{},xs,added,cap,32n,mem))
  +copy_tail = J.emit(copy(),tail())
  +answer : S.Value = S.Good{result(xs,tag,data)}
  opening = separated(ns,ptr,xs,zs,cap,mem,m,out,
    G.chain(1n+S.count(zs),Nat.add(66n,S.count(tag)),cap,colon_room(tag,data),room(tag,data)))
  sending = copied(ls,ptr,xs,ys,cap,mem,m,data,value,out,input,
    B.weaken(Nat.add(S.count(ys),n),cap,copy_room(tag,data)))
  Equal.trans(S.Value,R.after(site(),rest(),remaining(),start,m),R.after(site(),rest(),copy_tail,middle,m),answer,
    R.forward(site(),rest(),colon(),copy_tail,start,middle,m,opening),
    Equal.trans(S.Value,R.after(site(),rest(),copy_tail,middle,m),R.after(site(),rest(),tail(),finish,m),answer,
      R.forward(site(),rest(),copy(),tail(),middle,finish,m,sending),
      suffix(last,ptr,xs,added,cap,mem,m,out,frame,space(tag,data))))

def finish(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat,+v: S.Value,
           proof: Appended(xs,tag,data,ptr,addr,value,m,v)) ->
  {v == S.Good{result(xs,tag,data)} : S.Value}:
  (+at,+ls,done,_,_,_,prior) = proof
  +cap = capacity(tag,data)
  +n = S.count(data)
  +base = ready(xs,tag,data,ptr,addr,value)
  +digits = S.signed_digits(n)
  +mem = D.digits(digits,at,W.BaseLocals{})
  +ns = X.saved(5n,S.count(digits),ls)
  +end = T.run(ns,A.complete(W.Saved{},xs,message(tag,n),cap,32n,mem))
  +track : I.tracked(False{},7n,10n,begun(xs,tag,data,ptr,addr,value),ls) = prior
  Equal.trans(S.Value,v,R.after(site(),rest(),remaining(),end,m),S.Good{result(xs,tag,data)},done,
    after_count(xs,tag,data,ptr,value,m,ns,mem,
      held(0n,n,A.out(ptr,xs,cap),base,ls,track,{==},{==},{==},{==},{==}),
      held(2n,n,W.Packed{value,n,data},base,ls,track,{==},{==},{==},{==},{==}),
      held(3n,n,W.Frame{0n},base,ls,track,{==},{==},{==},{==},{==})))

# The equation with Target.code is checked after putting the quoted
# prefix, decimal count site, tail and epilogue back together.
def written(+xs: List<&2,Nat>,+tag: List<&2,Nat>,+data: List<&2,Nat>,+ptr: Nat,+addr: Nat,+value: Nat,+m: Nat,+code: W.Code,
            link: {Target.code() == opened(J.emit(lead(),code)) : W.Code},
            proof: Appended(xs,tag,data,ptr,addr,value,m,R.after(site(),rest(),code,current(xs,tag,data,ptr,addr,value),m))) ->
  {W.run(Target.code(),Target.inputs(xs,tag,data,ptr,addr,value),m) == S.Good{result(xs,tag,data)} : S.Value}:
  +ls = Target.inputs(xs,tag,data,ptr,addr,value)
  +ops = J.emit(lead(),code)
  +entry = seed(xs,tag,data,ptr,addr,value)
  +start = R.after(site(),rest(),ops,entry,m)
  +mid = R.after(site(),rest(),code,current(xs,tag,data,ptr,addr,value),m)
  +out : S.Value = S.Good{result(xs,tag,data)}
  %Equal.sym(W.Code,Target.code(),opened(ops),link) :
    {W.run(_,ls,m) == out : S.Value}
  %Equal.sym(S.Value,W.run(opened(ops),ls,m),start,begin(ops,xs,tag,data,ptr,addr,value,m)) :
    {_ == out : S.Value}
  Equal.trans(S.Value,start,mid,out,
    R.forward(site(),rest(),lead(),code,entry,current(xs,tag,data,ptr,addr,value),m,prepared(xs,tag,data,ptr,addr,value,m)),
    finish(xs,tag,data,ptr,addr,value,m,mid,proof))
