import Base
import ./Target.bend as Target
import ./StorageTypeFlow.bend as F
import ./StorageTypeFinish.bend as End
import ./StorageTypeText.bend as Text
import ./StorageRoute.bend as Route
import ./CodeSplit.bend as Cut
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineLiteral.bend as L
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as Start
import ./InlineTail.bend as T
import ./InlineView.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Capture.bend as C
import ./Goose.bend as G

# The signed fragment is the same at both sites except for the line
# number in the append. Both call the helper from this module.
def number(line: Nat,tail: W.Code) -> W.Code:
  Start.body(7n,11n,6n,4n,I.body(7n,11n),
    X.finish(7n,4n,3n,W.Large32{W.Groups{line,4n}},W.Groups{126n,23n},Target.callee3070(),tail))

def tail() -> W.Code:
  J.emit(End.suffix(Target.callee3070()),End.out())

def quantity() -> W.Code:
  number(15n,tail())

def generic() -> W.Code:
  number(16n,W.End{})

def rest() -> W.Code:
  Cut.after(62n,Target.callee3070())

def leading(+c: A.Call) -> A.Begin(Target.callee3070(),rest(),c):
  match c:
    case A.Copy{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def following(+c: A.Call,+zs: List<&2,Nat>) -> A.End(rest(),c,zs):
  match c:
    case A.Copy{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def helper() -> A.Helper(Target.callee3070(),rest()):
  (+c => leading(c),+c => +zs => following(c,zs))

def view(+c: L.Call) ->
  {I.path(L.send(Target.callee3070(),c)) == L.written(c) : W.Flow}:
  match c:
    case L.View{_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def header(+e: V.Input) -> V.Header(End.place(),Target.callee3070(),e):
  match e:
    case V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def call(+e: V.Input) -> V.Call(End.place(),Target.callee3070(),e):
  match e:
    case V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}

def layout() -> V.Layout(End.place(),Target.callee3070()):
  (+e => header(e),+e => call(e))

def site() -> R.Site(7n,11n,I.body(7n,11n)):
  ({==}, +ls => +st => first => +m => {==})

def slots() -> Format.Slots(7n,11n,6n,4n,3n):
  ({==},{==},{==},{==},{==},{==},{==},{==},{==},{==})
def container() -> W.Code:
  Cut.block(0n,Cut.block(20n,Target.code()))

def alternative() -> W.Code:
  Cut.block(1n,container())

def middle() -> W.Code:
  Cut.block(0n,alternative())

def base() -> W.Code:
  Cut.after(1n,alternative())

def fall(generic: W.Code) -> W.Code:
  Cut.take(26n,base(),generic)

def opened(quantity: W.Code,generic: W.Code) -> W.Code:
  +branch : W.Code = W.Block{W.Block{Cut.take(74n,middle(),quantity),fall(generic)},W.End{}}
  +head : W.Code = W.Block{Cut.block(0n,container()),branch}
  Cut.take(20n,Target.code(),W.Block{W.Block{head,F.skip()},F.closing()})

def linked() ->
  {Target.code() == opened(quantity(),generic()) : W.Code}:
  {==}

def emit_id(+ls: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+image: Nat,+id: Nat,+m: Nat,
            frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot}) ->
  {F.id_field(generic(),ls,ptr,pre,image,id,m) == S.Good{S.Buffer{pre,Text.generic(id)}} : S.Value}:
  +ns = F.ready(F.literal(ls,ptr,pre,image,F.plain(),3n),32n,id)
  +start = T.run(ns,End.buffer(pre,F.plain(),W.BaseLocals{}))
  +answer = R.after(F.site(),F.later(),generic(),start,m)
  spelling = Format.apply(False{},F.site(),F.later(),7n,11n,6n,4n,3n,I.body(7n,11n),
    W.Large32{W.Groups{16n,4n}},W.Large{W.number(W.Groups{16n,4n})},W.Groups{126n,23n},
    Target.callee3070(),rest(),W.End{},ns,ptr,m,W.Saved{},pre,F.plain(),70n,64n,32n,W.BaseLocals{},id,
    site(),slots(),{==},{==},{==},+addr => +data => +room => +at => +by => +locals => +st => k => bound => {==},
    helper(),Unit{},(Unit{},Unit{}),Format.space(id,3n,70n,Unit{}))
  Equal.trans(S.Value,F.id_field(generic(),ls,ptr,pre,image,id,m),answer,S.Good{S.Buffer{pre,Text.generic(id)}},
    F.resume(D.proceed(F.site(),generic(),start,m,10n),m),End.plain(ns,pre,id,m,answer,frame,spelling))

def emit_width(+ls: W.Locals,+ptr: Nat,+pre: List<&2,Nat>,+image: Nat,+h: W.Slot,+row: W.Slot,+n: Nat,
               +m: Nat,+addr: Nat,frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot},input: End.image(W.shared(ls),addr)) ->
  {F.width_field(quantity(),fall(generic()),ls,ptr,pre,image,h,row,n,m) ==
   S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value}:
  +first = F.literal(ls,ptr,pre,image,F.sized(),4n)
  +x = S.multiply(64n,n,8n)
  +ns = F.ready(W.SetAt{11n,row,W.SetAt{4n,h,first}},0n,x)
  +start = T.run(ns,End.buffer(pre,F.sized(),W.BaseLocals{}))
  +more = fall(generic())
  +r : D.Rest = D.Later{more,F.later()}
  +answer = R.after(F.site(),r,quantity(),start,m)
  spelling = Format.apply(False{},F.site(),r,7n,11n,6n,4n,3n,I.body(7n,11n),
    W.Large32{W.Groups{15n,4n}},W.Large{W.number(W.Groups{15n,4n})},W.Groups{126n,23n},
    Target.callee3070(),rest(),tail(),ns,ptr,m,W.Saved{},pre,F.sized(),70n,64n,0n,W.BaseLocals{},x,
    site(),slots(),{==},{==},{==},+ad => +data => +room => +at => +by => +locals => +st => k => bound => {==},
    helper(),Unit{},(Unit{},Unit{}),Format.space(x,4n,70n,Unit{}))
  Equal.trans(S.Value,F.width_field(quantity(),more,ls,ptr,pre,image,h,row,n,m),answer,
    S.Good{S.Buffer{pre,Text.integer(n)}},
    F.resume(D.proceed(F.site(),more,W.leave(D.proceed(F.site(),quantity(),start,m,10n)),m,10n),m),
    End.integer(Target.callee3070(),Cut.after(1n,more),ns,pre,n,ptr,m,addr,answer,layout(),+c => view(c),
      input,frame,{==},spelling))

def current(+p0: List<&2,List<&2,Nat>>,p1: List<&2,Nat>,p2: Nat,ptr1: Nat,record: Nat,
            data0: Nat,header0: Nat,image0: Nat,image1: Nat,m: Nat,q: W.Code,+g: W.Code) -> F.Context:
  +i = S.bits64(p2)
  +cells = S.row_at(p0,i)
  +row = F.row_slot(data0,p0)
  +h : W.Slot = W.Header{header0,row}
  F.Inputs{q,g,fall(g),ptr1,p1,F.record(record,h),h,row,image0,image1,
           i,S.cell(cells,0n),S.cell(cells,11n),m}

def arrive(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,Nat>,+p2: Nat,+ptr1: Nat,+record: Nat,
           +data0: Nat,+header0: Nat,+image0: Nat,+image1: Nat,+image2: Nat,+image3: Nat,+m: Nat,
           +q: W.Code,+g: W.Code) ->
  {W.observe(W.limited_in(opened(q,g),
      W.Run{Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3),
        W.EmptyStack{},W.initial(W.get(Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3),1n))},
      m,10n,64n)) ==
   F.arrive(current(p0,p1,p2,ptr1,record,data0,header0,image0,image1,m,q,g),
      Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3),S.rows(p0)) : S.Value}:
  {==}

# Five of the six reachable cases reach a number site. The remaining
# case wrote the whole literal before either loop was entered.
def Plain(+g: W.Code,+ptr: Nat,+pre: List<&2,Nat>,+image0: Nat,+i: Nat,+m: Nat) -> Type:
  @+ls:W.Locals -> {W.get(ls,5n) == W.Frame{0n} : W.Slot} ->
    {F.id_field(g,ls,ptr,pre,image0,i,m) == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value}

def any_id(+ptr: Nat,+pre: List<&2,Nat>,+image0: Nat,+i: Nat,+m: Nat) -> Plain(generic(),ptr,pre,image0,i,m):
  +ls => frame => emit_id(ls,ptr,pre,image0,i,m,frame)

def resolved(+q: W.Code,+g: W.Code,+f: W.Code,+base: W.Locals,+pre: List<&2,Nat>,+ptr: Nat,+rec: W.Slot,+h: W.Slot,
             +row: W.Slot,+image0: Nat,+image1: Nat,+image2: Nat,+i: Nat,+k: Nat,+n: Nat,+len: Nat,+m: Nat,
             input: End.image(W.shared(base),image2),
             negative: Plain(g,ptr,pre,image0,i,m),
             below: Plain(g,ptr,pre,image0,i,m),
             normal: Plain(g,ptr,pre,image0,i,m),
             past: Plain(g,ptr,pre,image0,i,m),
             sized: @+ls:W.Locals -> {W.get(ls,5n) == W.Frame{0n} : W.Slot} -> End.image(W.shared(ls),image2) ->
               {F.width_field(q,f,ls,ptr,pre,image1,h,row,n,m) == S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value}) ->
  {F.arrive(F.Inputs{q,g,f,ptr,pre,rec,h,row,image0,image1,i,k,n,m},base,len) ==
   Route.selected(Z.compare(i,0n),Z.compare(i,len),Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)),Nat.is_eq(n,0n),pre,i,n) : S.Value}:
  +ctx : F.Context = F.Inputs{q,g,f,ptr,pre,rec,h,row,image0,image1,i,k,n,m}
  +ls = F.start(base,rec,i)
  +kind = F.first_kind(ls,h,row,k)
  +test = F.first_width(kind,h,row,n)
  +a = F.first_false(ls)
  +b : W.Locals = W.SetAt{11n,row,W.SetAt{3n,h,test}}
  +d : W.Locals = W.SetAt{3n,W.Flag{False{}},kind}
  +e = F.first_false(W.SetAt{10n,h,ls})
  +width = F.second_width(F.second_kind(F.restart(b,rec,i),h,row,k),h,row,n)
  +short = F.second_width(F.second_kind(F.restart(test,rec,i),h,row,k),h,row,n)
  +other : W.Locals = W.SetAt{4n,W.Flag{False{}},F.second_kind(F.restart(d,rec,i),h,row,k)}
  Route.choose(Z.compare(i,0n),Z.compare(i,len),Nat.cmp(i,len),Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)),Nat.is_eq(n,0n),
    pre,i,n,F.paths(ctx,a),F.paths(ctx,b),F.paths(ctx,test),F.paths(ctx,d),F.paths(ctx,e),Text.allowed(i,len),
    negative(F.second_false(F.restart(a,rec,i)),{==}),sized(width,{==},input),below(short,{==}),normal(other,{==}),
    past(F.second_false(W.SetAt{9n,h,F.restart(e,rec,i)}),{==}))

def concluded(+code: W.Code,+body: W.Code,+ls: W.Locals,+m: Nat,+first: S.Value,+answer: S.Value,+actual: S.Value,
              link: {code == body : W.Code},
              room: {W.allowance(body) == 64n : Nat},
              intro: {W.observe(W.limited_in(body,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,1n))},m,10n,64n)) ==
                      first : S.Value},
              fields: {first == answer : S.Value},source: {actual == answer : S.Value}) ->
  {W.observe(W.limited_in(code,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,1n))},m,10n,W.allowance(code))) == actual : S.Value}:
  %Equal.sym(W.Code,code,body,link) :
    {W.observe(W.limited_in(_,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,1n))},m,10n,W.allowance(_))) == actual : S.Value}
  %Equal.sym(Nat,W.allowance(body),64n,room) :
    {W.observe(W.limited_in(body,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,1n))},m,10n,_)) == actual : S.Value}
  Equal.trans(S.Value,W.observe(W.limited_in(body,W.Run{ls,W.EmptyStack{},W.initial(W.get(ls,1n))},m,10n,64n)),
    first,actual,intro,Equal.trans(S.Value,first,answer,actual,fields,Equal.sym(S.Value,actual,answer,source)))

def Target.execution(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +ptr1 = ptr1
  +record = record
  +data0 = data0
  +header0 = header0
  +image0 = image0
  +image1 = image1
  +image2 = image2
  +image3 = image3
  +m = m
  +base = Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3)
  +i = S.bits64(p2)
  +cells = S.row_at(p0,i)
  +row = F.row_slot(data0,p0)
  +h : W.Slot = W.Header{header0,row}
  +ctx = current(p0,p1,p2,ptr1,record,data0,header0,image0,image1,m,quantity(),generic())
  concluded(Target.code(),opened(quantity(),generic()),Target.inputs(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3),
    m,F.arrive(ctx,base,S.rows(p0)),Text.text(p0,p1,p2),G.eval(C.tree(),C.inputs(p0,p1,p2),S.Modulo{m}),linked(),{==},
    arrive(p0,p1,p2,ptr1,record,data0,header0,image0,image1,image2,image3,m,quantity(),generic()),
    resolved(quantity(),generic(),fall(generic()),base,p1,ptr1,F.record(record,h),h,row,image0,image1,image2,i,
      S.cell(cells,0n),S.cell(cells,11n),S.rows(p0),m,{==},
      any_id(ptr1,p1,image0,i,m),any_id(ptr1,p1,image0,i,m),any_id(ptr1,p1,image0,i,m),any_id(ptr1,p1,image0,i,m),
      +ls => frame => input => emit_width(ls,ptr1,p1,image1,h,row,S.cell(cells,11n),m,image2,frame,input)),
    Text.source(p0,p1,p2,m))
