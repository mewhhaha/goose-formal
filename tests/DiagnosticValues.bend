import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./DiagnosticFailure.bend as A
import ./DiagnosticExpectStop.bend as M
import ./DiagnosticSites.bend as N
import ./DiagnosticThread.bend as H
import ./DiagnosticAvailable.bend as D
import ./Visit.bend as V
import ./Target.bend as T

# The optimized caller reserves 456 bytes. Both calls share this frame
# until the report starts its own stack discipline.
def exec(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,456n)

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(exec(code,f,m))

def sequence(+p: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {run(J.emit(p,W.End{}),f,m) == g : W.Flow},b: {run(t,g,m) == out : W.Flow}) ->
  {run(J.emit(p,t),f,m) == out : W.Flow}:
  +first = exec(J.emit(p,W.End{}),f,m)
  %Equal.sym(W.Flow,exec(J.emit(p,t),f,m),exec(t,first,m),J.compose_in(p,t,f,m,10n,456n)) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,run(t,first,m),run(t,g,m),out,F.exec_in(t,first,m,g,456n,a),b)

def block(+code: W.Code,+tail: W.Code,+ls: W.Locals,+s: W.State,+g: W.Flow,+out: W.Flow,+m: Nat,
          a: {run(code,W.Run{ls,W.EmptyStack{},s},m) == g : W.Flow},end: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {run(tail,W.leave(g),m) == out : W.Flow}) ->
  {run(W.Block{code,tail},W.Run{ls,W.EmptyStack{},s},m) == out : W.Flow}:
  +first = exec(code,W.Run{ls,W.EmptyStack{},s},m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),end)
  Equal.trans(W.Flow,run(tail,W.leave(first),m),run(tail,W.leave(g),m),out,
    F.exec_in(tail,W.leave(first),m,W.leave(g),456n,ok),b)

def types(t: H.Table) -> W.Slot:
  match t:
    case H.Table{_,base,xs}: W.Rows{base,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

def context(+c: N.Context,+t: H.Table) -> N.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{20n,H.header(t,types(t)),V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.values_text(),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context,t: H.Table,ns: D.Nodes) -> W.Slot:
  A.program(context(c,t),ns)

def kind(t: H.Table,i: Nat) -> Nat:
  H.field(H.rows(t),i,0n)

def base(q: Nat) -> W.Locals:
  W.ImageAt{69n,13n,5n,q,T.values_text(),W.BaseLocals{}}

type Args is Data:
  Given{module: W.Slot,ptr: Nat,fields: W.Slot,slot: Nat}

def record(a: Args) -> W.Slot:
  match a:
    case Given{_,ptr,rest,_}: W.Record{ptr,0n,W.Cell{97n,W.Flag{False{}},rest}}

def module(a: Args) -> W.Slot:
  match a:
    case Given{u,_,_,_}: u

def slot(a: Args) -> Nat:
  match a:
    case Given{_,_,_,x}: x

def inputs(p: W.Slot,+a: Args,first: Nat,i: Nat,node: Nat,q: Nat) -> W.Locals:
  W.SetAt{6n,W.Long{node},W.SetAt{5n,W.Long{slot(a)},W.SetAt{4n,W.Long{i},W.SetAt{3n,W.Long{first},
    W.SetAt{2n,record(a),W.SetAt{1n,module(a),W.SetAt{0n,p,base(q)}}}}}}}

def state() -> W.State:
  W.Copying{W.Saved{},456n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def jump(ls: W.Locals,k: Nat) -> W.Flow:
  W.Jump{k,ls,state()}

def reserved(ls: W.Locals) -> W.Locals:
  W.SetAt{42n,W.Frame{201n},W.SetAt{41n,W.Frame{134n},
    W.SetAt{40n,W.Frame{67n},W.SetAt{39n,W.Frame{0n},W.SetAt{39n,W.Frame{456n},W.SetAt{38n,W.Frame{0n},ls}}}}}}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{43n,W.Frame{268n},reserved(ls)}

def pushed(p: W.Slot,i: Nat,ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Long{i},W.Push{p,W.EmptyStack{}}},state()}

def frame(+ls: W.Locals,+m: Nat) ->
  {run(T.values_frame(),A.begin(ls),m) == live(reserved(ls)) : W.Flow}:
  {==}

# This last address is 4 modulo 8. The word-copy rule requires
# alignment. Use the existing byte-offset rule on exactly these four
# instructions, with no row or pending write at either end.
def shift(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Copying{W.Saved{},456n,W.Unknown{}}}:
      st = W.index_state(state(),W.Unknown{},W.Unknown{})
      start : W.Flow = W.Run{ls,W.EmptyStack{},st}
      F.path(W.dispatch(~W.note_advance,~W.bounded,~W.ordinary_call,T.values_offset(),start,m,10n,10n,456n))
    case _: W.Trap{}

def restore(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Linking{st,W.Unknown{},Nil{},W.Unknown{}}}: W.Run{ls,W.EmptyStack{},st}
    case _: W.Trap{}

def addressed(+ls: W.Locals,+m: Nat) ->
  {restore(shift(live(reserved(ls)),m)) == live(framed(ls)) : W.Flow}:
  {==}

def loaded(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_args(),live(framed(inputs(program(c,t,ns),a,first,i,node,q))),m) ==
   pushed(program(c,t,ns),i,framed(inputs(program(c,t,ns),a,first,i,node,q))) : W.Flow}:
  {==}

def actual(p: W.Slot,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{0n,p,W.SetAt{1n,W.Long{i},base(q)}}

def saved(ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Saved{},ls}

def plain(i: Nat) -> Bool:
  Cmp.is_gt(S.against(1n,i))

def regular(+ls: W.Locals,yes: Bool) -> W.Flow:
  Bool.pick(W.Flow,yes,jump(ls,0n),live(ls))

def sp(+ls: W.Locals,+m: Nat) ->
  {run(T.values_sp(),live(ls),m) == live(saved(ls)) : W.Flow}:
  {==}

def tested(+p: W.Slot,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_mode(),live(saved(actual(p,i,q))),m) ==
   regular(saved(actual(p,i,q)),plain(i)) : W.Flow}:
  {==}

# The compiler inlines cg_type_kind twice. Each access uses the
# parameter again and distinct locals for its index and loaded kind.
def range(second: Bool) -> W.Code:
  Bool.pick(W.Code,second,T.values_again(),T.values_range())

def fetch(second: Bool) -> W.Code:
  Bool.pick(W.Code,second,T.values_read(),T.values_kind())

def lookup(+second: Bool) -> W.Code:
  W.Block{range(second),fetch(second)}

def copied(second: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  reg = Bool.pick(Nat,second,3n,5n)
  W.SetAt{10n,W.Flag{False{}},W.SetAt{reg,W.Long{i},W.SetAt{9n,p,ls}}}

def header(+t: H.Table) -> W.Slot:
  H.header(t,types(t))

def seen(t: H.Table,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,header(t),ls}

def unknown(second: Bool,ls: W.Locals) -> W.Flow:
  jump(W.SetAt{Bool.pick(Nat,second,4n,3n),W.Long{0n},ls},1n)

def wide(t: H.Table,i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,S.rows(H.rows(t))))

def limits(+second: Bool,+ls: W.Locals,t: H.Table,neg: Bool,beyond: Bool) -> W.Flow:
  +next = seen(t,ls)
  Bool.pick(W.Flow,neg,unknown(second,ls),Bool.pick(W.Flow,Bool.not(beyond),jump(next,0n),unknown(second,next)))

def guarded(+second: Bool,+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {run(range(second),live(copied(second,program(c,t,ns),i,ls)),m) ==
   limits(second,copied(second,program(c,t,ns),i,ls),t,H.negative(i),wide(t,i)) : W.Flow}:
  match second t:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

def typed(+second: Bool,+t: H.Table,i: Nat,ls: W.Locals) -> W.Locals:
  dest = Bool.pick(Nat,second,4n,3n)
  temp = Bool.pick(Nat,second,5n,6n)
  W.SetAt{dest,W.Long{kind(t,i)},W.SetAt{temp,types(t),W.SetAt{9n,header(t),seen(t,ls)}}}

def fetched(+second: Bool,+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {run(fetch(second),live(seen(t,copied(second,program(c,t,ns),i,ls))),m) ==
   Bool.pick(W.Flow,H.inside(H.rows(t),i),jump(typed(second,t,i,copied(second,program(c,t,ns),i,ls)),0n),W.Trap{}) : W.Flow}:
  match second t:
    case False{} H.Table{h,d,xs}: {==}
    case True{} H.Table{h,d,xs}: {==}

def valid(+t: H.Table,+i: Nat) -> Data:
  +Sigma<{H.negative(i) == False{} : Bool}, _ =>
    +Sigma<{wide(t,i) == False{} : Bool}, _ => {H.inside(H.rows(t),i) == True{} : Bool}>>

def indexed(+second: Bool,+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+ls: W.Locals,+m: Nat,
            pos: {H.negative(i) == False{} : Bool},small: {wide(t,i) == False{} : Bool}) ->
  {run(range(second),live(copied(second,program(c,t,ns),i,ls)),m) ==
   jump(seen(t,copied(second,program(c,t,ns),i,ls)),0n) : W.Flow}:
  +before = copied(second,program(c,t,ns),i,ls)
  +end = jump(seen(t,before),0n)
  %Equal.sym(W.Flow,run(range(second),live(before),m),limits(second,before,t,H.negative(i),wide(t,i)),
    guarded(second,c,t,ns,i,ls,m)) : {_ == end : W.Flow}
  %Equal.sym(Bool,H.negative(i),False{},pos) : {limits(second,before,t,_,wide(t,i)) == end : W.Flow}
  %Equal.sym(Bool,wide(t,i),False{},small) : {limits(second,before,t,False{},_) == end : W.Flow}
  {==}

def read(+second: Bool,+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+ls: W.Locals,+m: Nat,
         ok: valid(t,i)) ->
  {run(lookup(second),live(copied(second,program(c,t,ns),i,ls)),m) ==
   jump(typed(second,t,i,copied(second,program(c,t,ns),i,ls)),0n) : W.Flow}:
  (pos,pair) = ok
  (small,inside) = pair
  +before = copied(second,program(c,t,ns),i,ls)
  +end = jump(typed(second,t,i,before),0n)
  +next = seen(t,before)
  %inside : {run(lookup(second),live(before),m) == Bool.pick(W.Flow,_,end,W.Trap{}) : W.Flow}
  block(range(second),fetch(second),before,state(),jump(next,0n),Bool.pick(W.Flow,H.inside(H.rows(t),i),end,W.Trap{}),m,
    indexed(second,c,t,ns,i,ls,m,pos,small),{==},fetched(second,c,t,ns,i,ls,m))

def second_pass(+p: W.Slot,+t: H.Table,+i: Nat,q: Nat) -> W.Locals:
  typed(False{},t,i,copied(False{},p,i,saved(actual(p,i,q))))

def counted(+p: W.Slot,+t: H.Table,+i: Nat,q: Nat) -> W.Locals:
  typed(True{},t,i,copied(True{},p,i,second_pass(p,t,i,q)))

def copied_first(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_first(),live(saved(actual(program(c,t,ns),i,q))),m) ==
   live(copied(False{},program(c,t,ns),i,saved(actual(program(c,t,ns),i,q)))) : W.Flow}:
  {==}

def copied_again(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_second(),live(second_pass(program(c,t,ns),t,i,q)),m) ==
   live(copied(True{},program(c,t,ns),i,second_pass(program(c,t,ns),t,i,q))) : W.Flow}:
  {==}

def leave(n: Nat,ls: W.Locals) -> W.Flow:
  jump(W.SetAt{2n,W.Long{n},ls},1n)

def otherwise(+ls: W.Locals,b: Bool,n: Nat) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(b),jump(ls,0n),leave(n,ls))

def void(+p: W.Slot,+t: H.Table,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_void(),live(second_pass(p,t,i,q)),m) ==
   otherwise(second_pass(p,t,i,q),Nat.is_eq(kind(t,i),1n),0n) : W.Flow}:
  {==}

def tuple(+p: W.Slot,+t: H.Table,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_tuple(),live(counted(p,t,i,q)),m) ==
   otherwise(counted(p,t,i,q),Nat.is_ne(kind(t,i),13n),1n) : W.Flow}:
  {==}

# The signed test for a result chain comes before the two type tests.
def explicit() -> W.Code:
  J.emit(J.prefix(T.values_mode()),T.values_chain())

def check_void() -> W.Code:
  J.emit(J.prefix(T.values_first()),W.Block{lookup(False{}),T.values_void()})

def check_tuple() -> W.Code:
  J.emit(J.prefix(T.values_second()),W.Block{lookup(True{}),T.values_tuple()})

def one() -> W.Code:
  W.Block{check_tuple(),T.values_list()}

def types_first() -> W.Code:
  W.Block{check_void(),one()}

def select() -> W.Code:
  W.Block{explicit(),types_first()}

def count() -> W.Code:
  J.emit(J.prefix(T.values_sp()),W.Block{select(),T.values_restore()})

def count_split() -> {count() == T.callee2465() : W.Code}:
  {==}

def scalar(+t: H.Table,+i: Nat) -> Data:
  +Sigma<{plain(i) == True{} : Bool}, _ =>
    +Sigma<valid(t,i), _ =>
      +Sigma<{Nat.is_eq(kind(t,i),1n) == False{} : Bool}, _ => {Nat.is_ne(kind(t,i),13n) == True{} : Bool}>>>

def skip(+p: W.Slot,+i: Nat,+q: Nat,+m: Nat,ok: {plain(i) == True{} : Bool}) ->
  {run(explicit(),live(saved(actual(p,i,q))),m) == jump(saved(actual(p,i,q)),0n) : W.Flow}:
  +ls = saved(actual(p,i,q))
  +next = jump(ls,0n)
  sequence(J.prefix(T.values_mode()),T.values_chain(),live(ls),next,next,m,
    %ok : {run(T.values_mode(),live(ls),m) == regular(ls,_) : W.Flow}
    tested(p,i,q,m),{==})

def nonvoid(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat,
            ok: valid(t,i),scalar: {Nat.is_eq(kind(t,i),1n) == False{} : Bool}) ->
  {run(check_void(),live(saved(actual(program(c,t,ns),i,q))),m) ==
   jump(second_pass(program(c,t,ns),t,i,q),0n) : W.Flow}:
  +p = program(c,t,ns)
  +ls = saved(actual(p,i,q))
  +next = copied(False{},p,i,ls)
  +after = second_pass(p,t,i,q)
  +end = jump(after,0n)
  sequence(J.prefix(T.values_first()),W.Block{lookup(False{}),T.values_void()},live(ls),live(next),end,m,
    copied_first(c,t,ns,i,q,m),
    block(lookup(False{}),T.values_void(),next,state(),end,end,m,
      read(False{},c,t,ns,i,ls,m,ok),{==},
      %scalar : {run(T.values_void(),live(after),m) == otherwise(after,_,0n) : W.Flow}
      void(p,t,i,q,m)))

def single(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat,
           ok: valid(t,i),scalar: {Nat.is_ne(kind(t,i),13n) == True{} : Bool}) ->
  {run(check_tuple(),live(second_pass(program(c,t,ns),t,i,q)),m) ==
   leave(1n,counted(program(c,t,ns),t,i,q)) : W.Flow}:
  +p = program(c,t,ns)
  +ls = second_pass(p,t,i,q)
  +next = copied(True{},p,i,ls)
  +after = counted(p,t,i,q)
  +end = leave(1n,after)
  sequence(J.prefix(T.values_second()),W.Block{lookup(True{}),T.values_tuple()},live(ls),live(next),end,m,
    copied_again(c,t,ns,i,q,m),
    block(lookup(True{}),T.values_tuple(),next,state(),jump(after,0n),end,m,
      read(True{},c,t,ns,i,ls,m,ok),{==},
      %scalar : {run(T.values_tuple(),live(after),m) == otherwise(after,_,1n) : W.Flow}
      tuple(p,t,i,q,m)))

def finished(p: W.Slot,t: H.Table,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{1n},counted(p,t,i,q)}

def answer(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Long{1n},W.EmptyStack{}},state()}

def counted_one(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat,
                ok: scalar(t,i)) ->
  {run(select(),live(saved(actual(program(c,t,ns),i,q))),m) ==
   jump(finished(program(c,t,ns),t,i,q),0n) : W.Flow}:
  (normal,rest) = ok
  (+index,pair) = rest
  (not_void,not_tuple) = pair
  +p = program(c,t,ns)
  +ls = saved(actual(p,i,q))
  +after = second_pass(p,t,i,q)
  +last = counted(p,t,i,q)
  +end = jump(finished(p,t,i,q),0n)
  block(explicit(),types_first(),ls,state(),jump(ls,0n),end,m,skip(p,i,q,m,normal),{==},
    block(check_void(),one(),ls,state(),jump(after,0n),end,m,nonvoid(c,t,ns,i,q,m,index,not_void),{==},
      block(check_tuple(),T.values_list(),after,state(),leave(1n,last),end,m,single(c,t,ns,i,q,m,index,not_tuple),{==},{==})))

def returned(+p: W.Slot,+t: H.Table,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_restore(),live(finished(p,t,i,q)),m) == answer(finished(p,t,i,q)) : W.Flow}:
  {==}

def arity(+c: N.Context,+t: H.Table,+ns: D.Nodes,+i: Nat,+q: Nat,+m: Nat,
          ok: scalar(t,i)) ->
  {run(T.callee2465(),live(actual(program(c,t,ns),i,q)),m) ==
   answer(finished(program(c,t,ns),t,i,q)) : W.Flow}:
  +p = program(c,t,ns)
  +ls = actual(p,i,q)
  +next = saved(ls)
  +last = finished(p,t,i,q)
  +end = answer(last)
  %count_split() : {run(_,live(ls),m) == end : W.Flow}
  sequence(J.prefix(T.values_sp()),W.Block{select(),T.values_restore()},live(ls),live(next),end,m,
    sp(ls,m),
    block(select(),T.values_restore(),next,state(),jump(last,0n),end,m,
      counted_one(c,t,ns,i,q,m,ok),{==},returned(p,t,i,q,m)))

def ask(tail: W.Code) -> W.Code:
  W.Call{T.values_helper(),2n,T.callee2465(),tail}

def report(tail: W.Code) -> W.Code:
  W.Block{T.values_parallel(),J.emit(J.prefix(T.values_send()),tail)}

def failure(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.values_load()),W.Block{report(tail),exit})

def missing(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.values_sign()),failure(tail,exit))

def zero() -> W.Code:
  J.emit(J.prefix(T.values_zero()),T.values_discard())

def inspect(tail: W.Code,exit: W.Code,rest: W.Code) -> W.Code:
  W.Block{zero(),W.Block{missing(tail,exit),rest}}

def caller(tail: W.Code,exit: W.Code,rest: W.Code) -> W.Code:
  J.emit(J.prefix(T.values_args()),ask(J.emit(J.prefix(T.values_save()),inspect(tail,exit,rest))))

def ready(p: W.Slot,a: Args,first: Nat,i: Nat,node: Nat,q: Nat) -> W.Locals:
  framed(inputs(p,a,first,i,node,q))

def checked(p: W.Slot,a: Args,first: Nat,i: Nat,node: Nat,q: Nat) -> W.Locals:
  W.SetAt{11n,W.Long{1n},ready(p,a,first,i,node,q)}

def called(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
           ok: scalar(t,i)) ->
  {run(ask(W.End{}),pushed(program(c,t,ns),i,ready(program(c,t,ns),a,first,i,node,q)),m) ==
   answer(ready(program(c,t,ns),a,first,i,node,q)) : W.Flow}:
  +p = program(c,t,ns)
  +ls = ready(p,a,first,i,node,q)
  %arity(c,t,ns,i,q,m,ok) :
    {run(ask(W.End{}),pushed(p,i,ls),m) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(exec(T.callee2465(),live(actual(p,i,q)),m),ls)

def nonzero(+ls: W.Locals,+m: Nat) ->
  {run(zero(),live(W.SetAt{11n,W.Long{1n},ls}),m) == jump(W.SetAt{11n,W.Long{1n},ls},0n) : W.Flow}:
  {==}

def sign(+p: W.Slot,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_sign(),live(checked(p,a,first,i,node,q)),m) ==
   regular(checked(p,a,first,i,node,q),H.present(first)) : W.Flow}:
  {==}

def text(q: Nat) -> W.Slot:
  W.Packed{q,28n,T.values_text()}

def args(p: W.Slot,a: Args,node: Nat,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{46n,W.Flag{False{}},W.SetAt{13n,text(q),W.SetAt{12n,W.Long{node},
    W.SetAt{45n,record(a),W.SetAt{44n,p,ls}}}}}

def operands(p: W.Slot,node: Nat,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{node},W.Push{p,W.EmptyStack{}}}}

def final(+p: W.Slot,+a: Args,first: Nat,+i: Nat,+node: Nat,+q: Nat) -> W.Locals:
  args(p,a,node,q,checked(p,a,first,i,node,q))

def out(+p: W.Slot,a: Args,first: Nat,i: Nat,+node: Nat,+q: Nat) -> W.Flow:
  W.Run{final(p,a,first,i,node,q),operands(p,node,q),state()}

def prepared(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_load(),live(checked(program(c,t,ns),a,first,i,node,q)),m) ==
   live(final(program(c,t,ns),a,first,i,node,q)) : W.Flow}:
  match a:
    case Given{u,ptr,fields,x}: {==}

def serial(+p: W.Slot,+a: Args,+node: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.values_parallel(),live(args(p,a,node,q,ls)),m) ==
   jump(args(p,a,node,q,ls),0n) : W.Flow}:
  match a:
    case Given{u,ptr,fields,x}: {==}

def sent(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {run(T.values_send(),live(final(program(c,t,ns),a,first,i,node,q)),m) ==
   out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  {==}

def forwarded(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat) ->
  {run(failure(W.End{},W.End{}),live(checked(program(c,t,ns),a,first,i,node,q)),m) ==
   out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +ls = checked(p,a,first,i,node,q)
  +next = args(p,a,node,q,ls)
  +end = out(p,a,first,i,node,q)
  sequence(J.prefix(T.values_load()),W.Block{report(W.End{}),W.End{}},live(ls),live(next),end,m,
    prepared(c,t,ns,a,first,i,node,q,m),
    block(report(W.End{}),W.End{},next,state(),end,end,m,
      block(T.values_parallel(),T.values_send(),next,state(),jump(next,0n),end,m,
        serial(p,a,node,q,ls,m),{==},sent(c,t,ns,a,first,i,node,q,m)),{==},{==}))

def sends(t: H.Table,i: Nat,first: Nat) -> Data:
  +Sigma<scalar(t,i), _ => {H.present(first) == False{} : Bool}>

def absent(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
           neg: {H.present(first) == False{} : Bool}) ->
  {run(missing(W.End{},W.End{}),live(checked(program(c,t,ns),a,first,i,node,q)),m) ==
   out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +ls = checked(p,a,first,i,node,q)
  sequence(J.prefix(T.values_sign()),failure(W.End{},W.End{}),live(ls),live(ls),out(p,a,first,i,node,q),m,
    %neg : {run(T.values_sign(),live(ls),m) == regular(ls,_) : W.Flow}
    sign(p,a,first,i,node,q,m),forwarded(c,t,ns,a,first,i,node,q,m))

def proceed(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
            neg: {H.present(first) == False{} : Bool}) ->
  {run(inspect(W.End{},W.End{},W.End{}),live(checked(program(c,t,ns),a,first,i,node,q)),m) ==
   out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +before = ready(p,a,first,i,node,q)
  +ls = checked(p,a,first,i,node,q)
  +end = out(p,a,first,i,node,q)
  +test = missing(W.End{},W.End{})
  block(zero(),W.Block{test,W.End{}},ls,state(),jump(ls,0n),end,m,nonzero(before,m),{==},
    block(test,W.End{},ls,state(),end,end,m,absent(c,t,ns,a,first,i,node,q,m,neg),{==},{==}))

def supplied(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
             ok: sends(t,i,first)) ->
  {run(caller(W.End{},W.End{},W.End{}),live(ready(program(c,t,ns),a,first,i,node,q)),m) ==
   out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  (ty,neg) = ok
  +p = program(c,t,ns)
  +ls = ready(p,a,first,i,node,q)
  +next = checked(p,a,first,i,node,q)
  +end = out(p,a,first,i,node,q)
  +test = inspect(W.End{},W.End{},W.End{})
  +rest = J.emit(J.prefix(T.values_save()),test)
  sequence(J.prefix(T.values_args()),ask(rest),live(ls),pushed(p,i,ls),end,m,
    loaded(c,t,ns,a,first,i,node,q,m),
    sequence(J.prefix(ask(W.End{})),rest,pushed(p,i,ls),answer(ls),end,m,
      called(c,t,ns,a,first,i,node,q,m,ty),
      sequence(J.prefix(T.values_save()),test,answer(ls),live(next),end,m,{==},
        proceed(c,t,ns,a,first,i,node,q,m,neg))))

def after(ls: W.Locals,+m: Nat) -> W.Flow:
  run(W.Block{caller(W.End{},W.End{},W.End{}),W.End{}},restore(shift(run(T.values_frame(),A.begin(ls),m),m)),m)

def delivered(+c: N.Context,+t: H.Table,+ns: D.Nodes,+a: Args,+first: Nat,+i: Nat,+node: Nat,+q: Nat,+m: Nat,
              ok: sends(t,i,first)) ->
  {after(inputs(program(c,t,ns),a,first,i,node,q),m) == out(program(c,t,ns),a,first,i,node,q) : W.Flow}:
  +p = program(c,t,ns)
  +ls = inputs(p,a,first,i,node,q)
  +end = out(p,a,first,i,node,q)
  +path = caller(W.End{},W.End{},W.End{})
  +code : W.Code = W.Block{path,W.End{}}
  %Equal.sym(W.Flow,run(T.values_frame(),A.begin(ls),m),live(reserved(ls)),frame(ls,m)) :
    {run(code,restore(shift(_,m)),m) == end : W.Flow}
  %Equal.sym(W.Flow,restore(shift(live(reserved(ls)),m)),live(framed(ls)),addressed(ls,m)) :
    {run(code,_,m) == end : W.Flow}
  block(path,W.End{},framed(ls),state(),end,end,m,supplied(c,t,ns,a,first,i,node,q,m,ok),{==},{==})

def budget() ->
  {W.allowance(T.values_code()) == 456n : Nat}:
  {==}

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

def rest() -> W.Code:
  Cut.after(6n,Cut.block(37n,T.values_code()))

def joined() -> W.Code:
  J.emit(J.prefix(T.values_frame()),J.emit(J.prefix(T.values_offset()),
    W.Block{caller(invoke(),T.values_exit(),rest()),T.values_close()}))

def split() ->
  {joined() == T.values_code() : W.Code}:
  {==}
