import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bits
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./DiagnosticFailure.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticSites.bend as N
import ./DiagnosticThread.bend as H
import ./DiagnosticAvailable.bend as D
import ./Visit.bend as V
import ./Target.bend as T

# Split the inlined type test and error handler at their original
# block boundaries. Later type cases remain in the full quotation.
def report(tail: W.Code) -> W.Code:
  W.Block{T.print_parallel(),J.emit(J.prefix(T.print_send()),tail)}

def failure(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.print_args()),W.Block{report(tail),exit})

def guarded_flags(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.print_flags()),failure(tail,exit))

def references(tail: W.Code,exit: W.Code,plain: W.Code) -> W.Code:
  J.emit(J.prefix(T.print_ref()),W.Block{guarded_flags(tail,exit),plain})

def lookup() -> W.Code:
  W.Block{T.print_range(),T.print_kind()}

def body(tail: W.Code,exit: W.Code,plain: W.Code,other: W.Code) -> W.Code:
  J.emit(J.prefix(T.print_load()),W.Block{lookup(),W.Block{references(tail,exit,plain),other}})

def code(tail: W.Code,exit: W.Code,plain: W.Code,other: W.Code,close: W.Code) -> W.Code:
  J.emit(J.prefix(T.print_frame()),W.Block{body(tail,exit,plain,other),close})

def prefix() -> W.Code:
  code(W.End{},W.End{},W.End{},W.End{},W.End{})

# Each type row has a kind at byte zero and flags at byte 40.
def types(t: H.Table) -> W.Slot:
  match t:
    case H.Table{_,base,xs}: W.Rows{base,180n,W.Column{0n,0n,W.Word{},W.Column{40n,1n,W.Word{},W.Unknown{}}},xs}

def context(+c: N.Context,+t: H.Table) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{20n,H.header(t,types(t)),V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.print_text(),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,t: H.Table,ns: D.Nodes) -> W.Slot:
  A.program(context(c,t),ns)

def kind(t: H.Table,i: Nat) -> Nat:
  H.field(H.rows(t),i,0n)

def optional(t: H.Table,i: Nat) -> Bool:
  Nat.is_ne(Bits.masked(64n,H.field(H.rows(t),i,1n),2n),0n)

def text(q: Nat) -> W.Slot:
  W.Packed{q,55n,T.print_text()}

type Args is Data:
  Given{module: W.Slot,ptr: Nat,fields: W.Slot,value: Nat}

def record(a: Args) -> W.Slot:
  match a:
    case Given{_,ptr,rest,_}: W.Record{ptr,0n,W.Cell{97n,W.Flag{False{}},rest}}

def module(a: Args) -> W.Slot:
  match a:
    case Given{u,_,_,_}: u

def value(a: Args) -> Nat:
  match a:
    case Given{_,_,_,x}: x

def inputs(p: W.Slot,+a: Args,i: Nat,node: Nat,q: Nat) -> W.Locals:
  zero : W.Locals = W.ImageAt{82n,17n,5n,q,T.print_text(),W.BaseLocals{}}
  W.SetAt{5n,W.Long{node},W.SetAt{4n,W.Long{value(a)},W.SetAt{3n,W.Long{i},
    W.SetAt{2n,record(a),W.SetAt{1n,module(a),W.SetAt{0n,p,zero}}}}}}

def state() -> W.State:
  W.Copying{W.Saved{},40n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def jump(ls: W.Locals,k: Nat) -> W.Flow:
  W.Jump{k,ls,state()}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{19n,W.Frame{15n},W.SetAt{18n,W.Frame{12n},W.SetAt{17n,W.Frame{10n},
    W.SetAt{16n,W.Frame{5n},W.SetAt{15n,W.Frame{2n},W.SetAt{14n,W.Frame{0n},
      W.SetAt{14n,W.Frame{40n},W.SetAt{13n,W.Frame{0n},ls}}}}}}}}

def loaded(p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{21n,W.Flag{False{}},W.SetAt{8n,W.Long{i},W.SetAt{20n,p,framed(ls)}}}

def ready(+p: W.Slot,a: Args,+i: Nat,node: Nat,q: Nat) -> W.Locals:
  loaded(p,i,inputs(p,a,i,node,q))

def frame(+ls: W.Locals,+m: Nat) ->
  {A.run(T.print_frame(),A.begin(ls),m) == live(framed(ls)) : W.Flow}:
  {==}

def copied(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_load(),live(framed(inputs(program(c,t,ns),a,i,node,q))),m) ==
   live(ready(program(c,t,ns),a,i,node,q)) : W.Flow}:
  {==}

def header(+t: H.Table) -> W.Slot:
  H.header(t,types(t))

def seen(t: H.Table,ls: W.Locals) -> W.Locals:
  W.SetAt{22n,header(t),ls}

def unknown(ls: W.Locals) -> W.Flow:
  jump(W.SetAt{6n,W.Long{0n},ls},1n)

def wide(t: H.Table,i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,S.rows(H.rows(t))))

def limits(+ls: W.Locals,t: H.Table,neg: Bool,beyond: Bool) -> W.Flow:
  +next = seen(t,ls)
  Bool.pick(W.Flow,neg,unknown(ls),Bool.pick(W.Flow,Bool.not(beyond),jump(next,0n),unknown(next)))

def guarded(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_range(),live(ready(program(c,t,ns),a,i,node,q)),m) ==
   limits(ready(program(c,t,ns),a,i,node,q),t,H.negative(i),wide(t,i)) : W.Flow}:
  match t:
    case H.Table{h,d,xs}: {==}

def typed(+t: H.Table,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{kind(t,i)},W.SetAt{9n,types(t),W.SetAt{20n,header(t),seen(t,ls)}}}

def fetched(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_kind(),live(seen(t,ready(program(c,t,ns),a,i,node,q))),m) ==
   Bool.pick(W.Flow,H.inside(H.rows(t),i),jump(typed(t,i,ready(program(c,t,ns),a,i,node,q)),0n),W.Trap{}) : W.Flow}:
  match t:
    case H.Table{h,d,xs}: {==}

def reference(+ls: W.Locals,other: Bool) -> W.Flow:
  Bool.pick(W.Flow,other,jump(ls,0n),live(ls))

def tested(+t: H.Table,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.print_ref(),live(typed(t,i,ls)),m) ==
   reference(typed(t,i,ls),Nat.is_ne(kind(t,i),7n)) : W.Flow}:
  {==}

def checked(+t: H.Table,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,types(t),W.SetAt{20n,header(t),typed(t,i,ls)}}

def flagged(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_flags(),live(typed(t,i,ready(program(c,t,ns),a,i,node,q))),m) ==
   H.bounded(H.rows(t),i,reference(checked(t,i,ready(program(c,t,ns),a,i,node,q)),Bool.not(optional(t,i)))) : W.Flow}:
  match t:
    case H.Table{h,d,xs}: {==}

def args(p: W.Slot,a: Args,node: Nat,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{22n,W.Flag{False{}},W.SetAt{9n,text(q),W.SetAt{8n,W.Long{node},
    W.SetAt{21n,record(a),W.SetAt{20n,p,ls}}}}}

def operands(p: W.Slot,node: Nat,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{node},W.Push{p,W.EmptyStack{}}}}

def final(+p: W.Slot,t: H.Table,+a: Args,+i: Nat,+node: Nat,+q: Nat) -> W.Locals:
  args(p,a,node,q,checked(t,i,ready(p,a,i,node,q)))

def out(+p: W.Slot,t: H.Table,a: Args,i: Nat,+node: Nat,+q: Nat) -> W.Flow:
  W.Run{final(p,t,a,i,node,q),operands(p,node,q),state()}

def prepared(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_args(),live(checked(t,i,ready(program(c,t,ns),a,i,node,q))),m) ==
   live(final(program(c,t,ns),t,a,i,node,q)) : W.Flow}:
  match a:
    case Given{u,ptr,fields,x}: {==}

def serial(+p: W.Slot,+a: Args,+node: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.print_parallel(),live(args(p,a,node,q,ls)),m) ==
   jump(args(p,a,node,q,ls),0n) : W.Flow}:
  match a:
    case Given{u,ptr,fields,x}: {==}

def sent(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.print_send(),live(final(program(c,t,ns),t,a,i,node,q)),m) ==
   out(program(c,t,ns),t,a,i,node,q) : W.Flow}:
  {==}

def forwarded(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {A.run(failure(W.End{},W.End{}),live(checked(t,i,ready(program(c,t,ns),a,i,node,q))),m) ==
   out(program(c,t,ns),t,a,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +ls = checked(t,i,ready(p,a,i,node,q))
  +next = args(p,a,node,q,ls)
  +end = out(p,t,a,i,node,q)
  E.sequence(J.prefix(T.print_args()),W.Block{report(W.End{}),W.End{}},live(ls),live(next),end,m,
    prepared(c,t,ns,a,i,node,q,m),
    E.block(report(W.End{}),W.End{},next,state(),end,end,m,
      E.block(T.print_parallel(),T.print_send(),next,state(),jump(next,0n),end,m,
        serial(p,a,node,q,ls,m),{==},sent(c,t,ns,a,i,node,q,m)),{==},{==}))

def valid(+t: H.Table,+i: Nat) -> Data:
  +Sigma<{H.negative(i) == False{} : Bool}, _ =>
    +Sigma<{wide(t,i) == False{} : Bool}, _ => {H.inside(H.rows(t),i) == True{} : Bool}>>

def sends(+t: H.Table,+i: Nat) -> Data:
  +Sigma<valid(t,i), _ =>
    +Sigma<{Nat.is_ne(kind(t,i),7n) == False{} : Bool}, _ => {optional(t,i) == True{} : Bool}>>

def indexed(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
            pos: {H.negative(i) == False{} : Bool},small: {wide(t,i) == False{} : Bool}) ->
  {A.run(T.print_range(),live(ready(program(c,t,ns),a,i,node,q)),m) ==
   jump(seen(t,ready(program(c,t,ns),a,i,node,q)),0n) : W.Flow}:
  +ls = ready(program(c,t,ns),a,i,node,q)
  +end = jump(seen(t,ls),0n)
  %Equal.sym(W.Flow,A.run(T.print_range(),live(ls),m),limits(ls,t,H.negative(i),wide(t,i)),
    guarded(c,t,ns,a,i,node,q,m)) : {_ == end : W.Flow}
  %Equal.sym(Bool,H.negative(i),False{},pos) : {limits(ls,t,_,wide(t,i)) == end : W.Flow}
  %Equal.sym(Bool,wide(t,i),False{},small) : {limits(ls,t,False{},_) == end : W.Flow}
  {==}

def read(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
         ok: valid(t,i)) ->
  {A.run(lookup(),live(ready(program(c,t,ns),a,i,node,q)),m) ==
   jump(typed(t,i,ready(program(c,t,ns),a,i,node,q)),0n) : W.Flow}:
  (pos,pair) = ok
  (small,inside) = pair
  +ls = ready(program(c,t,ns),a,i,node,q)
  +end = jump(typed(t,i,ls),0n)
  +next = seen(t,ls)
  %inside : {A.run(lookup(),live(ls),m) == Bool.pick(W.Flow,_,end,W.Trap{}) : W.Flow}
  E.block(T.print_range(),T.print_kind(),ls,state(),jump(next,0n),Bool.pick(W.Flow,H.inside(H.rows(t),i),end,W.Trap{}),m,
    indexed(c,t,ns,a,i,node,q,m,pos,small),{==},fetched(c,t,ns,a,i,node,q,m))

def matched(+t: H.Table,+i: Nat,+ls: W.Locals,+m: Nat,ref: {Nat.is_ne(kind(t,i),7n) == False{} : Bool}) ->
  {A.run(T.print_ref(),live(typed(t,i,ls)),m) == live(typed(t,i,ls)) : W.Flow}:
  %ref : {A.run(T.print_ref(),live(typed(t,i,ls)),m) == reference(typed(t,i,ls),_) : W.Flow}
  tested(t,i,ls,m)

def required(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
             inside: {H.inside(H.rows(t),i) == True{} : Bool},yes: {optional(t,i) == True{} : Bool}) ->
  {A.run(T.print_flags(),live(typed(t,i,ready(program(c,t,ns),a,i,node,q))),m) ==
   live(checked(t,i,ready(program(c,t,ns),a,i,node,q))) : W.Flow}:
  +ls = ready(program(c,t,ns),a,i,node,q)
  +end = checked(t,i,ls)
  +r = reference(end,Bool.not(optional(t,i)))
  %Equal.sym(W.Flow,A.run(T.print_flags(),live(typed(t,i,ls)),m),H.bounded(H.rows(t),i,r),
    flagged(c,t,ns,a,i,node,q,m)) : {_ == live(end) : W.Flow}
  %Equal.sym(W.Flow,H.bounded(H.rows(t),i,r),r,H.safe(H.rows(t),i,r,inside)) : {_ == live(end) : W.Flow}
  %Equal.sym(Bool,optional(t,i),True{},yes) : {reference(end,Bool.not(_)) == live(end) : W.Flow}
  {==}

def optional_reference(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
                       inside: {H.inside(H.rows(t),i) == True{} : Bool},
                       ref: {Nat.is_ne(kind(t,i),7n) == False{} : Bool},yes: {optional(t,i) == True{} : Bool}) ->
  {A.run(references(W.End{},W.End{},W.End{}),live(typed(t,i,ready(program(c,t,ns),a,i,node,q))),m) ==
   out(program(c,t,ns),t,a,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +ls = ready(p,a,i,node,q)
  +next = typed(t,i,ls)
  +end = out(p,t,a,i,node,q)
  +test = guarded_flags(W.End{},W.End{})
  E.sequence(J.prefix(T.print_ref()),W.Block{test,W.End{}},live(next),live(next),end,m,
    matched(t,i,ls,m,ref),
    E.block(test,W.End{},next,state(),end,end,m,
      E.sequence(J.prefix(T.print_flags()),failure(W.End{},W.End{}),live(next),live(checked(t,i,ls)),end,m,
        required(c,t,ns,a,i,node,q,m,inside,yes),forwarded(c,t,ns,a,i,node,q,m)),{==},{==}))

def in_range(+t: H.Table,+i: Nat,ok: valid(t,i)) ->
  {H.inside(H.rows(t),i) == True{} : Bool}:
  (_,pair) = ok
  (_,inside) = pair
  inside

def delivered(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
              +ok: sends(t,i)) ->
  {A.run(prefix(),A.begin(inputs(program(c,t,ns),a,i,node,q)),m) == out(program(c,t,ns),t,a,i,node,q) : W.Flow}:
  (+v,ref,yes) = ok
  inside = in_range(t,i,v)
  +p = program(c,t,ns)
  +ls = inputs(p,a,i,node,q)
  +first = framed(ls)
  +loaded = ready(p,a,i,node,q)
  +next = typed(t,i,loaded)
  +end = out(p,t,a,i,node,q)
  +test = references(W.End{},W.End{},W.End{})
  +inner = body(W.End{},W.End{},W.End{},W.End{})
  +after : W.Code = W.Block{test,W.End{}}
  E.sequence(J.prefix(T.print_frame()),W.Block{inner,W.End{}},A.begin(ls),live(first),end,m,
    frame(ls,m),
    E.block(inner,W.End{},first,state(),end,end,m,
      E.sequence(J.prefix(T.print_load()),W.Block{lookup(),after},live(first),live(loaded),end,m,
        copied(c,t,ns,a,i,node,q,m),
        E.block(lookup(),after,loaded,state(),jump(next,0n),end,m,
          read(c,t,ns,a,i,node,q,m,v),{==},
          E.block(test,W.End{},next,state(),end,end,m,
            optional_reference(c,t,ns,a,i,node,q,m,inside,ref,yes),{==},{==}))),{==},{==}))

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

def plain() -> W.Code:
  Cut.after(5n,Cut.block(7n,Cut.block(50n,T.print_code())))

def other() -> W.Code:
  Cut.after(8n,Cut.block(50n,T.print_code()))

def split() ->
  {code(invoke(),T.print_exit(),plain(),other(),T.print_close()) == T.print_code() : W.Code}:
  {==}
