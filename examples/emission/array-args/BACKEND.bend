import Base
import ./ArrayArgsFields.bend as Fields
import ./ArrayArgsFrame.bend as H
import ./ArrayArgsLoad.bend as Load
import ./ArrayArgsRoute.bend as Route
import ./ArrayArgsText.bend as Text
import ./Capture.bend as Capture
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Goose.bend as Gs
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineLiteral.bend as L
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineView.bend as V
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# All five appends call the same linked function. Its instruction 61
# performs the copy, and the remaining code updates the pool and length.
def append_body() -> W.Code:
  Target.callee3070()

def after_copy() -> W.Code:
  Cut.after(62n,append_body())

def before(+c: A.Call) -> A.Begin(append_body(),after_copy(),c):
  match c:
    case A.Copy{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def after(+c: A.Call,+zs: List<&2,Nat>) -> A.End(after_copy(),c,zs):
  match c:
    case A.Copy{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def helper() -> A.Helper(append_body(),after_copy()):
  (+c => before(c),+c => +xs => after(c,xs))

def view(+c: L.Call) ->
  {I.path(L.send(append_body(),c)) == L.written(c) : W.Flow}:
  match c:
    case L.View{_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def view_proof() -> L.Helper(append_body()):
  +c => view(c)

def header(+first: Bool,+e: V.Input) -> V.Header(H.place(first),append_body(),e):
  match first e:
    case True{} V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}
    case False{} V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def call(+first: Bool,+e: V.Input) -> V.Call(H.place(first),append_body(),e):
  match first e:
    case True{} V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}
    case False{} V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def layout(+first: Bool) -> V.Layout(H.place(first),append_body()):
  (+e => header(first,e),+e => call(first,e))

# Before the second number, the three forwarding calls must preserve
# the saved row address and then the address of its count field.
def access() -> Load.Access(Target.callee3069()):
  +ls => +pre => +ys => +mem => +m => {==}

# The packed table load distinguishes an empty writer from one with
# bytes already appended. In both cases the frame and buffer survive.
def direct(+n: Nat,+r: Nat,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,
           +ls: W.Locals,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat) ->
  {Load.called(Target.callee2828(),r,h,d,xs,i,ls,A.state(W.Saved{},pre,ys,n,194n,280n,mem),m) ==
   Load.result(xs,i,ls,A.state(W.Saved{},pre,ys,n,194n,280n,mem)) : W.Flow}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def prefix() -> Load.Call(Target.callee2828()):
  +r => +h => +d => +xs => +i => +ls => +pre => +ys => +mem => +m =>
    direct(S.count(ys),r,h,d,xs,i,ls,pre,ys,mem,m)

def decimal(+first: Bool,tail: W.Code) -> W.Code:
  +i = H.cursor(first)
  +u = H.end_slot(first)
  F.body(i,3n,H.sign(first),u,I.body(i,3n),
    X.finish(i,u,10n,W.Small32{56n},W.Groups{126n,23n},append_body(),tail))

def schedule(+first: Bool) -> R.Site(H.cursor(first),3n,I.body(H.cursor(first),3n)):
  match first:
    case True{}: ({==},+ls => +st => input => +m => {==})
    case False{}: ({==},+ls => +st => input => +m => {==})

# Keep the code abstract until it has been linked to the signed
# formatting theorem. Evaluating it here would enter the loop.
def field_at(+first: Bool,+ptr: Nat,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+a: Nat,+x: Nat,
             +code: W.Code,+tail: W.Code,+m: Nat,+ls: W.Locals,+mem: W.Locals,
             link: {decimal(first,tail) == code : W.Code},
             slots: Format.Slots(H.cursor(first),3n,H.sign(first),H.end_slot(first),10n),
             loc: {W.get(H.ready(first,ls,a,x),H.end_slot(first)) == W.Frame{H.offset(first,a)} : W.Slot},
             num: {W.get(H.ready(first,ls,a,x),3n) == W.Long{x} : W.Slot},
             dest: {W.get(H.ready(first,ls,a,x),10n) == A.out(ptr,pre,194n) : W.Slot},
             budget: G.Le(Nat.add(32n,H.offset(first,a)),280n),
             room: G.Le(Nat.add(32n,H.offset(first,a)),280n),
             fit: G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),194n)) ->
  Format.Appended(False{},H.site(),H.rest(),H.cursor(first),3n,H.end_slot(first),H.begun(first,ls,a,x),tail,
    W.Saved{},pre,ys,194n,280n,Nat.add(32n,H.offset(first,a)),mem,S.signed_digits(x),m,
    H.run(code,H.ready(first,ls,a,x),pre,ys,mem,m)):
  +offset = H.offset(first,a)
  +end = Nat.add(32n,offset)
  +ns = H.ready(first,ls,a,x)
  %link :
    Format.Appended(False{},H.site(),H.rest(),H.cursor(first),3n,H.end_slot(first),H.begun(first,ls,a,x),tail,
      W.Saved{},pre,ys,194n,280n,end,mem,S.signed_digits(x),m,
      R.after(H.site(),H.rest(),_,H.start(ns,pre,ys,mem),m))
  Format.apply(False{},H.site(),H.rest(),H.cursor(first),3n,H.sign(first),H.end_slot(first),10n,
    I.body(H.cursor(first),3n),W.Small32{56n},W.Small{56n},W.Groups{126n,23n},append_body(),after_copy(),tail,
    ns,ptr,m,W.Saved{},pre,ys,194n,280n,offset,mem,x,schedule(first),slots,loc,num,dest,
    +addr => +data => +room0 => +at => +by => +locals => +st => k => bound => {==},
    helper(),budget,C.twice(end,281n,room),fit)

def kind(+ptr: Nat,+pre: List<&2,Nat>,+x: Nat,+tail: W.Code,+m: Nat) ->
  Fields.Field(True{},ptr,pre,[],180n,x,decimal(True{},tail),tail,m):
  +ls => +mem => out => fit =>
    field_at(True{},ptr,pre,[],180n,x,decimal(True{},tail),tail,m,ls,mem,{==},
      ({==},{==},{==},{==},{==},{==},{==},{==},{==},{==}),{==},{==},out,Unit{},Unit{},fit)

def later(+ptr: Nat,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+a: Nat,+x: Nat,+tail: W.Code,+m: Nat,
          budget: G.Le(Nat.add(32n,a),280n),room: G.Le(Nat.add(32n,a),280n)) ->
  Fields.Field(False{},ptr,pre,ys,a,x,decimal(False{},tail),tail,m):
  +ls => +mem => out => fit =>
    field_at(False{},ptr,pre,ys,a,x,decimal(False{},tail),tail,m,ls,mem,{==},
      ({==},{==},{==},{==},{==},{==},{==},{==},{==},{==}),{==},{==},out,budget,room,fit)

def last() -> W.Code:
  Fields.next(False{},Load.prefix(Target.callee2828()),decimal(False{},W.End{}))

def second_comma() -> W.Code:
  Fields.comma(False{},append_body(),last())

def middle() -> W.Code:
  Fields.next(True{},Load.count(Target.callee3069()),decimal(False{},second_comma()))

def first_comma() -> W.Code:
  Fields.comma(True{},append_body(),middle())

def fields() -> W.Code:
  decimal(True{},first_comma())

# Prefix lengths 0,21,22,43,44,65 are upper bounds. The state carries
# the exact byte counts of the fields and separators written so far.
def prefix_at(+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,
              +size: Nat,+m: Nat,
              read: Fields.Read(False{},base,pre,count,ys,m,Load.prefix(Target.callee2828()),size)) ->
  Fields.Writes(False{},base,ptr,pre,count,ys,44n,last(),m,S.concat(ys,S.signed_digits(size))):
  +out = S.concat(ys,S.signed_digits(size))
  Fields.following(False{},base,ptr,pre,count,ys,44n,decimal(False{},W.End{}),W.End{},
    m,out,Load.prefix(Target.callee2828()),size,read,
    later(ptr,pre,ys,Load.at(False{}),size,W.End{},m,Unit{},Unit{}),Unit{},
    Fields.last(base,ptr,pre,count,out,65n,m))

def tail(+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,
         +size: Nat,+image: Nat,+m: Nat,
         given: {W.read_view(W.shared(base),10n,64n,5n,1n) == W.Packed{image,1n,[44n]} : W.Slot},
         read: Fields.Read(False{},base,pre,count,S.concat(ys,[44n]),m,Load.prefix(Target.callee2828()),size)) ->
  Fields.Writes(False{},base,ptr,pre,count,ys,43n,second_comma(),m,
    S.concat(S.concat(ys,[44n]),S.signed_digits(size))):
  +pair = S.concat(ys,[44n])
  Fields.separator(False{},base,ptr,pre,count,ys,43n,last(),m,
    S.concat(pair,S.signed_digits(size)),append_body(),image,layout(False{}),view_proof(),given,Unit{},
    prefix_at(base,ptr,pre,count,pair,size,m,read))

def count_at(+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+ys: List<&2,Nat>,
             +size: Nat,+image: Nat,+m: Nat,
             given: {W.read_view(W.shared(base),10n,64n,5n,1n) == W.Packed{image,1n,[44n]} : W.Slot},
             read: Fields.Read(False{},base,pre,count,S.concat(S.concat(ys,S.signed_digits(count)),[44n]),m,
               Load.prefix(Target.callee2828()),size)) ->
  Fields.Writes(True{},base,ptr,pre,count,ys,22n,middle(),m,
    S.concat(S.concat(S.concat(ys,S.signed_digits(count)),[44n]),S.signed_digits(size))):
  +two = S.concat(ys,S.signed_digits(count))
  +out = S.concat(S.concat(two,[44n]),S.signed_digits(size))
  Fields.following(True{},base,ptr,pre,count,ys,22n,decimal(False{},second_comma()),second_comma(),
    m,out,Load.count(Target.callee3069()),count,
    +ls => +mem => _ => _ => row => saved =>
      Load.read_count(Target.callee3069(),count,ls,pre,ys,mem,m,access(),row,saved),
    later(ptr,pre,ys,Load.at(True{}),count,second_comma(),m,Unit{},Unit{}),Unit{},
    tail(base,ptr,pre,count,two,size,image,m,given,read))

def pair(x: Nat,count: Nat) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(S.signed_digits(x),[44n]),S.signed_digits(count)),[44n])

def rest(+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+x: Nat,
         +size: Nat,+image: Nat,+m: Nat,
         +given: {W.read_view(W.shared(base),10n,64n,5n,1n) == W.Packed{image,1n,[44n]} : W.Slot},
         read: Fields.Read(False{},base,pre,count,pair(x,count),m,Load.prefix(Target.callee2828()),size)) ->
  Fields.Writes(True{},base,ptr,pre,count,S.signed_digits(x),21n,first_comma(),m,Text.output(x,count,size)):
  +one = S.signed_digits(x)
  Fields.separator(True{},base,ptr,pre,count,one,21n,middle(),m,Text.output(x,count,size),
    append_body(),image,layout(True{}),view_proof(),given,Unit{},
    count_at(base,ptr,pre,count,S.concat(one,[44n]),size,image,m,given,read))

def write(+base: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+count: Nat,+x: Nat,+size: Nat,
          +code: W.Code,+m: Nat,+ls: W.Locals,+mem: W.Locals,
          link: {decimal(True{},first_comma()) == code : W.Code},
          stable: H.Stable(True{},base,ptr,pre,ls),saved: H.Count(True{},mem,count),
          more: Fields.Writes(True{},base,ptr,pre,count,S.signed_digits(x),21n,first_comma(),m,Text.output(x,count,size))) ->
  {H.run(code,H.ready(True{},ls,180n,x),pre,[],mem,m) == Route.output(pre,x,count,size) : S.Value}:
  %link :
    {H.run(_,H.ready(True{},ls,180n,x),pre,[],mem,m) == S.Good{S.Buffer{pre,Text.output(x,count,size)}} : S.Value}
  Fields.number(True{},base,ptr,pre,count,[],0n,decimal(True{},first_comma()),first_comma(),m,
    Text.output(x,count,size),180n,x,kind(ptr,pre,x,first_comma(),m),Unit{},more,ls,mem,stable,saved,Unit{})

def script(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,Nat>,+p2: Nat,+ptr1: Nat,
           +record: Nat,+data0: Nat,+header0: Nat,+image0: Nat,+m: Nat) ->
  Route.Writes(Nat.cmp(p2,S.rows(p0)),Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0),ptr1,p1,
    S.cell(S.row_at(p0,p2),2n),Load.size(p0,p2),Route.snapshot(S.row_at(p0,p2)),fields(),m):
  +base = Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0)
  +t = S.row_at(p0,p2)
  +count = S.cell(t,2n)
  +size = Load.size(p0,p2)
  +ls => +x => ok => stable =>
    write(base,ptr1,p1,count,x,size,fields(),m,ls,Route.snapshot(t),{==},stable,{==},
      rest(base,ptr1,p1,count,x,size,image0,m,{==},
        +ns => +mem => rec => idx => _ => _ =>
          Load.read_prefix(Target.callee2828(),record,header0,data0,p0,p2,ns,p1,pair(x,count),mem,m,prefix(),rec,idx,ok)))

def head() -> J.Prefix:
  J.prefix(Cut.take(60n,Cut.block(21n,Target.code()),W.End{}))

def opened(tail: W.Code) -> W.Code:
  Cut.take(21n,Target.code(),W.Block{tail,H.closing()})

def linked() -> {Target.code() == opened(J.emit(head(),fields())) : W.Code}:
  {==}

def run(+code: W.Code,+base: W.Locals,m: Nat) -> S.Value:
  W.observe(W.limited_in(code,W.Run{base,W.EmptyStack{},W.initial(W.get(base,1n))},m,10n,W.allowance(code)))

def begin(+tail: W.Code,+p0: List<&2,List<&2,Nat>>,+p1: List<&2,Nat>,+p2: Nat,+ptr1: Nat,
          +record: Nat,+data0: Nat,+header0: Nat,+image0: Nat,+m: Nat) ->
  {run(opened(tail),Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0),m) ==
   R.after(H.site(),H.rest(),tail,H.start(
     Route.frame(Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0)),p1,[],W.BaseLocals{}),m) : S.Value}:
  {==}

def select(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,Nat>,+p2: Nat,+ptr1: Nat,
           +record: Nat,+data0: Nat,+header0: Nat,+image0: Nat,+m: Nat) ->
  {I.path(D.proceed(H.site(),J.emit(head(),W.End{}),H.start(
     Route.frame(Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0)),p1,[],W.BaseLocals{}),m,10n)) ==
   Route.machine(p0,p1,p2,Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0),ptr1,record,header0,data0) : W.Flow}:
  {==}

# Keep the tail abstract while replacing the code and advancing past
# the row copy. This avoids unfolding the three decimal loops together.
def conclude(+code: W.Code,+body: W.Code,+base: W.Locals,+m: Nat,+first: S.Value,+second: S.Value,
             +answer: S.Value,+actual: S.Value,link: {code == body : W.Code},
             intro: {run(body,base,m) == first : S.Value},
             select: {first == second : S.Value},writes: {second == answer : S.Value},
             source: {actual == answer : S.Value}) ->
  {W.observe(W.limited_in(code,W.Run{base,W.EmptyStack{},W.initial(W.get(base,1n))},m,10n,W.allowance(code))) ==
   actual : S.Value}:
  %Equal.sym(W.Code,code,body,link) : {run(_,base,m) == actual : S.Value}
  Equal.trans(S.Value,run(body,base,m),first,actual,intro,
    Equal.trans(S.Value,first,second,actual,select,
      Equal.trans(S.Value,second,answer,actual,writes,Equal.sym(S.Value,actual,answer,source))))

def Target.execution(p0,p1,p2,ptr1,record,data0,header0,image0,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +ptr1 = ptr1
  +record = record
  +data0 = data0
  +header0 = header0
  +image0 = image0
  +m = m
  +base = Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0)
  +start = H.start(Route.frame(base),p1,[],W.BaseLocals{})
  +ready = Route.machine(p0,p1,p2,base,ptr1,record,header0,data0)
  +tail = J.emit(head(),fields())
  conclude(Target.code(),opened(tail),base,m,
    R.after(H.site(),H.rest(),tail,start,m),R.after(H.site(),H.rest(),fields(),ready,m),
    Text.text(p0,p1,p2),Gs.eval(Capture.tree(),Capture.inputs(p0,p1,p2),S.Modulo{m}),linked(),
    begin(tail,p0,p1,p2,ptr1,record,data0,header0,image0,m),
    R.forward(H.site(),H.rest(),head(),fields(),start,ready,m,select(p0,p1,p2,ptr1,record,data0,header0,image0,m)),
    Route.apply(p0,p1,p2,base,ptr1,record,header0,data0,fields(),m,
      script(p0,p1,p2,ptr1,record,data0,header0,image0,m)),
    Text.source(p0,p1,p2,m))
