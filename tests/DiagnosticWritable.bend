import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticAccept.bend as E
import ./DiagnosticParser.bend as R
import ./LocationEntry.bend as L
import ./Visit.bend as V
import ./Target.bend as T
import ./CallerTarget.bend as C

import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as X
import ./DiagnosticExpectStop.bend as M
import ./SelectedFlow.bend as F

# Checker owns the two inline headers. The variable lookup returns
# an index into a different table, with a different physical stride.
type Checker is Data:
  At{ptr: Nat,slots: Nat,keys: List<&2,List<&2,Nat>>,data: Nat,vars: List<&2,List<&2,Nat>>,watch: Nat}

def keys(t: Checker) -> List<&2,List<&2,Nat>>:
  match t:
    case At{_,_,xs,_,_,_}: xs

def variables(t: Checker) -> List<&2,List<&2,Nat>>:
  match t:
    case At{_,_,_,_,ys,_}: ys

def watching(t: Checker) -> Bool:
  match t:
    case At{_,_,_,_,_,w}: H.present(w)

def index(t: Checker,r: Nat) -> Nat:
  H.field(keys(t),r,0n)

def used(+t: Checker,r: Nat) -> Nat:
  H.field(variables(t),index(t,r),10n)

def names(t: Checker) -> W.Slot:
  match t:
    case At{_,d,xs,_,_,_}: W.Rows{d,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

def table(t: Checker) -> W.Slot:
  match t:
    case At{_,_,_,e,ys,_}: W.Rows{e,131n,W.Column{52n,10n,W.Word{},W.Unknown{}},ys}

def address(t: Checker) -> Nat:
  match t:
    case At{p,_,_,_,_,_}: p

def watch_target(t: Checker) -> Nat:
  match t:
    case At{_,_,_,_,_,w}: w

def checker(+t: Checker,at: Nat) -> W.Slot:
  W.Record{address(t),at,W.Cell{92n,W.Inline{table(t)},
    W.Cell{116n,W.Inline{names(t)},W.Cell{2152n,W.Long{watch_target(t)},W.Unknown{}}}}}

def context(+c: N.Context) -> N.Context:
  +s = N.site(c)
  entry : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.writable_text(),1n}
  N.Chain{entry,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context) -> W.Slot:
  B.program(Y.caller(context(c)))

def base(q: Nat) -> W.Locals:
  W.ImageAt{113n,104n,2n,q,T.writable_text(),W.FlagAt{80n,32n,1n,False{},W.BaseLocals{}}}

def inputs(c: N.Context,t: Checker,r: Nat,k: Nat,q: Nat) -> W.Locals:
  image : W.Locals = base(q)
  W.SetAt{3n,W.Long{k},W.SetAt{2n,W.Long{r},W.SetAt{1n,checker(t,0n),W.SetAt{0n,program(c),image}}}}

def stack(c: N.Context,k: Nat,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,84n,T.writable_text()},W.Push{W.Long{k},W.Push{program(c),W.EmptyStack{}}}}

def push(ls: W.Locals,v: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}}

def started(+t: Checker,r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Flag{False{}},W.SetAt{5n,W.Long{r},W.SetAt{8n,checker(t,0n),ls}}}

def key(t: Checker,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,checker(t,116n),ls}

def saved(+t: Checker,r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{index(t,r)},W.SetAt{6n,names(t),W.SetAt{8n,checker(t,116n),ls}}}

def selected(c: N.Context,+t: Checker,+r: Nat,k: Nat,q: Nat) -> W.Locals:
  saved(t,r,key(t,started(t,r,inputs(c,t,r,k,q))))

def finish(c: N.Context,+t: Checker,r: Nat,k: Nat,q: Nat) -> W.Locals:
  W.SetAt{5n,table(t),W.SetAt{8n,checker(t,92n),selected(c,t,r,k,q)}}

def high(t: Checker,r: Nat) -> Bool:
  Cmp.is_ge(Z.compare(r,S.rows(keys(t))))

def matched(+t: Checker,+r: Nat) -> Data:
  +Sigma<{H.negative(r) == False{} : Bool}, _ =>
    +Sigma<{high(t,r) == False{} : Bool}, _ => {H.inside(keys(t),r) == True{} : Bool}>>

def checks(+t: Checker,+r: Nat) -> Data:
  +Sigma<matched(t,r), _ =>
    +Sigma<{H.present(index(t,r)) == True{} : Bool}, _ => {watching(t) == False{} : Bool}>>

def sends(+t: Checker,+r: Nat) -> Data:
  +Sigma<checks(t,r), _ =>
    +Sigma<{H.inside(variables(t),index(t,r)) == True{} : Bool}, _ => {H.present(used(t,r)) == True{} : Bool}>>

def limit() -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},T.writable_limit(),T.writable_missing()}

def test() -> W.Code:
  J.emit(J.prefix(T.writable_sign()),limit())

def lookup() -> W.Code:
  W.Block{test(),T.writable_found()}

def call(tail: W.Code) -> W.Code:
  W.Call{W.Groups{59n,4n},6n,T.callee571(),tail}

def observe(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.writable_note()),call(tail))

def proceed(tail: W.Code) -> W.Code:
  W.Block{T.writable_guard(),observe(tail)}

def begin(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.writable_start()),W.Block{lookup(),proceed(tail)})

def send(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.writable_check()),J.emit(J.prefix(T.writable_args()),tail))

def emit(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.writable_load()),send(tail))

def continuation() -> W.Code:
  W.Block{emit(W.Call{T.diagnose(),3n,C.code(),W.End{}}),T.writable_suffix()}

def split() ->
  {W.Block{begin(continuation()),W.End{}} == T.writable_code() : W.Code}:
  {==}

def initialized(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_start(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(started(t,r,inputs(c,t,r,k,q))) : W.Flow}:
  {==}

def sign(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.writable_sign(),A.begin(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{H.negative(r)}) : W.Flow}:
  {==}

def bound(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(limit(),push(started(t,r,ls),W.Flag{False{}}),m) ==
   Bool.pick(W.Flow,Bool.not(high(t,r)),H.jump(key(t,started(t,r,ls)),0n),
     H.jump(W.SetAt{4n,W.Limit{True{},0n},key(t,started(t,r,ls))},1n)) : W.Flow}:
  match t:
    case At{p,d,xs,e,ys,w}: {==}

def read(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.writable_found(),A.begin(key(t,started(t,r,ls))),m) ==
   Bool.pick(W.Flow,H.inside(keys(t),r),H.jump(saved(t,r,key(t,started(t,r,ls))),0n),W.Trap{}) : W.Flow}:
  match t:
    case At{p,d,xs,e,ys,w}: {==}

def passed_sign(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat,
                ok: {H.negative(r) == False{} : Bool}) ->
  {A.run(T.writable_sign(),A.begin(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{False{}}) : W.Flow}:
  %ok : {A.run(T.writable_sign(),A.begin(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{_}) : W.Flow}
  sign(t,r,ls,m)

def entered(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat,
            low: {H.negative(r) == False{} : Bool},ok: {high(t,r) == False{} : Bool}) ->
  {A.run(test(),A.begin(started(t,r,ls)),m) == H.jump(key(t,started(t,r,ls)),0n) : W.Flow}:
  +first = started(t,r,ls)
  +out = H.jump(key(t,first),0n)
  +back = H.jump(W.SetAt{4n,W.Limit{True{},0n},key(t,first)},1n)
  loaded : {A.run(limit(),push(first,W.Flag{False{}}),m) == out : W.Flow} =
    %ok : {A.run(limit(),push(first,W.Flag{False{}}),m) == Bool.pick(W.Flow,Bool.not(_),out,back) : W.Flow}
    bound(t,r,ls,m)
  E.sequence(J.prefix(T.writable_sign()),limit(),A.begin(first),push(first,W.Flag{False{}}),out,m,
    passed_sign(t,r,ls,m,low),loaded)

def found(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat,go: matched(t,r)) ->
  {A.run(lookup(),A.begin(started(t,r,ls)),m) == H.jump(saved(t,r,key(t,started(t,r,ls))),0n) : W.Flow}:
  (low,small,within) = go
  +first = started(t,r,ls)
  +loc = key(t,first)
  +out = H.jump(saved(t,r,loc),0n)
  value : {A.run(T.writable_found(),A.begin(loc),m) == out : W.Flow} =
    %within : {A.run(T.writable_found(),A.begin(loc),m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
    read(t,r,ls,m)
  E.block(test(),T.writable_found(),first,W.Plain{W.Saved{}},H.jump(loc,0n),out,m,
    entered(t,r,ls,m,low,small),{==},value)

def branch(+t: Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.writable_guard(),A.begin(saved(t,r,ls)),m) ==
   Bool.pick(W.Flow,H.present(index(t,r)),H.jump(saved(t,r,ls),0n),H.jump(saved(t,r,ls),1n)) : W.Flow}:
  {==}

# The observation helper receives all six actuals. It saves sixteen
# bytes, skips both watch operations, then restores its incoming frame.
def args(c: N.Context,+t: Checker,+r: Nat,k: Nat) -> W.Stack:
  W.Push{W.Long{k},W.Push{W.Small{3n},W.Push{W.Long{r},W.Push{W.Long{index(t,r)},
    W.Push{checker(t,0n),W.Push{program(c),W.EmptyStack{}}}}}}}

def supplied(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_note(),A.begin(selected(c,t,r,k,q)),m) ==
   W.Run{selected(c,t,r,k,q),args(c,t,r,k),W.Plain{W.Saved{}}} : W.Flow}:
  {==}

def child(c: N.Context,+t: Checker,+r: Nat,k: Nat,q: Nat) -> W.Locals:
  W.SetAt{0n,program(c),W.SetAt{1n,checker(t,0n),W.SetAt{2n,W.Long{index(t,r)},W.SetAt{3n,W.Long{r},
    W.SetAt{4n,W.Small{3n},W.SetAt{5n,W.Long{k},base(q)}}}}}}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Frame{16n},W.SetAt{6n,W.Frame{0n},ls}}

def masked(ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Small{3n},framed(ls)}

def held() -> W.State:
  W.Copying{W.Saved{},16n,W.Unknown{}}

def check() -> W.Code:
  J.emit(J.prefix(T.writable_watch()),T.writable_skip())

def flag() -> W.Code:
  W.Block{T.writable_flag(),W.Step{W.Br{0n},W.End{}}}

def rest() -> W.Code:
  W.Block{check(),flag()}

def inside() -> W.Code:
  J.emit(J.prefix(T.writable_mask()),rest())

def body() -> W.Code:
  W.Block{inside(),T.writable_restore()}

def helper() ->
  {J.emit(J.prefix(T.writable_frame()),body()) == T.callee571() : W.Code}:
  {==}

def frame(+ls: W.Locals,+m: Nat) ->
  {A.run(T.writable_frame(),A.begin(ls),m) == E.run(framed(ls),held()) : W.Flow}:
  {==}

def mask(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_mask(),E.run(framed(child(c,t,r,k,q)),held()),m) ==
   E.run(masked(child(c,t,r,k,q)),held()) : W.Flow}:
  {==}

def watch(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_watch(),E.run(masked(child(c,t,r,k,q)),held()),m) ==
   W.Run{masked(child(c,t,r,k,q)),W.Push{W.Flag{watching(t)},W.EmptyStack{}},held()} : W.Flow}:
  match t:
    case At{p,d,xs,e,ys,w}: {==}

def quiet(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_flag(),E.run(masked(child(c,t,r,k,q)),held()),m) ==
   W.Jump{0n,masked(child(c,t,r,k,q)),held()} : W.Flow}:
  {==}

def skipped(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {watching(t) == False{} : Bool}) ->
  {A.run(rest(),E.run(masked(child(c,t,r,k,q)),held()),m) == W.Jump{0n,masked(child(c,t,r,k,q)),held()} : W.Flow}:
  +ls = masked(child(c,t,r,k,q))
  +out : W.Flow = W.Jump{0n,ls,held()}
  +start = E.run(ls,held())
  test : {A.run(T.writable_watch(),start,m) == W.Run{ls,W.Push{W.Flag{False{}},W.EmptyStack{}},held()} : W.Flow} =
    %ok : {A.run(T.writable_watch(),start,m) == W.Run{ls,W.Push{W.Flag{_},W.EmptyStack{}},held()} : W.Flow}
    watch(c,t,r,k,q,m)
  E.block(check(),flag(),ls,held(),out,out,m,
    E.sequence(J.prefix(T.writable_watch()),T.writable_skip(),start,W.Run{ls,W.Push{W.Flag{False{}},W.EmptyStack{}},held()},
      out,m,test,{==}),{==},
    E.block(T.writable_flag(),W.Step{W.Br{0n},W.End{}},ls,held(),out,out,m,quiet(c,t,r,k,q,m),{==},{==}))

def returned(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {watching(t) == False{} : Bool}) ->
  {A.run(T.callee571(),A.begin(child(c,t,r,k,q)),m) == A.begin(masked(child(c,t,r,k,q))) : W.Flow}:
  +ls = child(c,t,r,k,q)
  +first = framed(ls)
  +out = A.begin(masked(ls))
  +g : W.Flow = W.Jump{0n,masked(ls),held()}
  %helper() : {A.run(_,A.begin(ls),m) == out : W.Flow}
  E.sequence(J.prefix(T.writable_frame()),body(),A.begin(ls),E.run(first,held()),out,m,frame(ls,m),
    E.block(inside(),T.writable_restore(),first,held(),g,out,m,
      E.sequence(J.prefix(T.writable_mask()),rest(),E.run(first,held()),E.run(masked(ls),held()),g,m,
        mask(c,t,r,k,q,m),skipped(c,t,r,k,q,m,ok)),{==},{==}))

def resumed(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {watching(t) == False{} : Bool}) ->
  {A.run(call(W.End{}),W.Run{selected(c,t,r,k,q),args(c,t,r,k),W.Plain{W.Saved{}}},m) ==
   A.begin(selected(c,t,r,k,q)) : W.Flow}:
  +caller = selected(c,t,r,k,q)
  +start = A.begin(child(c,t,r,k,q))
  %returned(c,t,r,k,q,m,ok) :
    {A.run(call(W.End{}),W.Run{caller,args(c,t,r,k),W.Plain{W.Saved{}}},m) == F.path(W.resume(_,caller)) : W.Flow}
  M.resumed(W.exec(T.callee571(),start,m),caller)

def advanced(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,go: checks(t,r)) ->
  {A.run(begin(W.End{}),A.begin(inputs(c,t,r,k,q)),m) == A.begin(selected(c,t,r,k,q)) : W.Flow}:
  (ok,nonnegative,idle) = go
  +ls = inputs(c,t,r,k,q)
  +first = started(t,r,ls)
  +next = selected(c,t,r,k,q)
  +s : W.State = W.Plain{W.Saved{}}
  +out = A.begin(next)
  yes : {A.run(T.writable_guard(),out,m) == H.jump(next,0n) : W.Flow} =
    %nonnegative : {A.run(T.writable_guard(),out,m) == Bool.pick(W.Flow,_,H.jump(next,0n),H.jump(next,1n)) : W.Flow}
    branch(t,r,key(t,first),m)
  E.sequence(J.prefix(T.writable_start()),W.Block{lookup(),proceed(W.End{})},A.begin(ls),A.begin(first),out,m,
    initialized(c,t,r,k,q,m),
    E.block(lookup(),proceed(W.End{}),first,s,H.jump(next,0n),out,m,found(t,r,ls,m,ok),{==},
      E.block(T.writable_guard(),observe(W.End{}),next,s,H.jump(next,0n),out,m,yes,{==},
        E.sequence(J.prefix(T.writable_note()),call(W.End{}),out,W.Run{next,args(c,t,r,k),s},out,m,
          supplied(c,t,r,k,q,m),resumed(c,t,r,k,q,m,idle)))))

def load(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_load(),A.begin(selected(c,t,r,k,q)),m) ==
   H.bounded(variables(t),index(t,r),push(finish(c,t,r,k,q),W.Long{used(t,r)})) : W.Flow}:
  match t:
    case At{p,d,xs,e,ys,w}: {==}

def tested(+ls: W.Locals,+x: Nat,+m: Nat) ->
  {A.run(T.writable_check(),push(ls,W.Long{x}),m) ==
   Bool.pick(W.Flow,Bool.not(H.present(x)),H.jump(ls,0n),A.begin(ls)) : W.Flow}:
  {==}

def pushed(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_args(),A.begin(finish(c,t,r,k,q)),m) ==
   W.Run{finish(c,t,r,k,q),stack(c,k,q),W.Plain{W.Saved{}}} : W.Flow}:
  {==}

def cut() -> W.Code:
  W.Block{emit(W.End{}),W.End{}}

def passed(c: N.Context,t: Checker,r: Nat,k: Nat,q: Nat,m: Nat) -> W.Flow:
  A.run(begin(cut()),A.begin(inputs(c,t,r,k,q)),m)

def chosen(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,go: sends(t,r)) ->
  {passed(c,t,r,k,q,m) == W.Run{finish(c,t,r,k,q),stack(c,k,q),W.Plain{W.Saved{}}} : W.Flow}:
  (ok,inbounds,yes) = go
  +ls = selected(c,t,r,k,q)
  +next = finish(c,t,r,k,q)
  +out : W.Flow = W.Run{next,stack(c,k,q),W.Plain{W.Saved{}}}
  +row = push(next,W.Long{used(t,r)})
  check : {A.run(T.writable_check(),row,m) == A.begin(next) : W.Flow} =
    %yes : {A.run(T.writable_check(),row,m) == Bool.pick(W.Flow,Bool.not(_),H.jump(next,0n),A.begin(next)) : W.Flow}
    tested(next,used(t,r),m)
  E.sequence(J.prefix(begin(W.End{})),cut(),A.begin(inputs(c,t,r,k,q)),A.begin(ls),out,m,advanced(c,t,r,k,q,m,ok),
    E.block(emit(W.End{}),W.End{},ls,W.Plain{W.Saved{}},out,out,m,
      E.sequence(J.prefix(T.writable_load()),send(W.End{}),A.begin(ls),row,out,m,
        Equal.trans(W.Flow,A.run(T.writable_load(),A.begin(ls),m),H.bounded(variables(t),index(t,r),row),row,
          load(c,t,r,k,q,m),H.safe(variables(t),index(t,r),row,inbounds)),
        E.sequence(J.prefix(T.writable_check()),T.writable_args(),row,A.begin(next),out,m,check,pushed(c,t,r,k,q,m))),
      {==},{==}))

def trapped(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: checks(t,r),bad: {H.inside(variables(t),index(t,r)) == False{} : Bool}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == W.Trap{} : W.Flow}:
  +initial = inputs(c,t,r,k,q)
  +ls = selected(c,t,r,k,q)
  +row = push(finish(c,t,r,k,q),W.Long{used(t,r)})
  +s : W.State = W.Plain{W.Saved{}}
  +invoke : W.Code = W.Call{T.diagnose(),3n,C.code(),W.End{}}
  %split() : {A.run(_,A.begin(initial),m) == W.Trap{} : W.Flow}
  E.block(begin(continuation()),W.End{},initial,s,W.Trap{},W.Trap{},m,
    E.sequence(J.prefix(begin(W.End{})),continuation(),A.begin(initial),A.begin(ls),W.Trap{},m,
      advanced(c,t,r,k,q,m,ok),
      E.block(emit(invoke),T.writable_suffix(),ls,s,W.Trap{},W.Trap{},m,
        E.sequence(J.prefix(T.writable_load()),send(invoke),A.begin(ls),W.Trap{},W.Trap{},m,
          Equal.trans(W.Flow,A.run(T.writable_load(),A.begin(ls),m),H.bounded(variables(t),index(t,r),row),W.Trap{},
            load(c,t,r,k,q,m),X.short(variables(t),index(t,r),row,bad)),{==}),{==},{==})),{==},{==})

# Negative and out-of-range keys both return the inlined -1.
# An in-range lookup can instead load a negative variable index.
def early(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,+out: W.Locals,
          reached: {A.run(lookup(),A.begin(started(t,r,inputs(c,t,r,k,q))),m) == H.jump(out,0n) : W.Flow},
          exits: {A.run(T.writable_guard(),A.begin(out),m) == H.jump(out,1n) : W.Flow}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(out) : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +s : W.State = W.Plain{W.Saved{}}
  +first = started(t,r,ls)
  +tail = proceed(continuation())
  +g = H.jump(out,0n)
  %split() : {A.run(_,A.begin(ls),m) == A.begin(out) : W.Flow}
  E.block(begin(continuation()),W.End{},ls,s,g,A.begin(out),m,
    E.sequence(J.prefix(T.writable_start()),W.Block{lookup(),tail},A.begin(ls),A.begin(first),g,m,
      initialized(c,t,r,k,q,m),
      E.block(lookup(),tail,first,s,g,g,m,reached,{==},
        E.block(T.writable_guard(),observe(continuation()),out,s,H.jump(out,1n),g,m,exits,{==},{==}))),
    {==},{==})

def negative(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
             ok: matched(t,r),bad: {H.present(index(t,r)) == False{} : Bool}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(selected(c,t,r,k,q)) : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +out = selected(c,t,r,k,q)
  back : {A.run(T.writable_guard(),A.begin(out),m) == H.jump(out,1n) : W.Flow} =
    %bad : {A.run(T.writable_guard(),A.begin(out),m) == Bool.pick(W.Flow,_,H.jump(out,0n),H.jump(out,1n)) : W.Flow}
    branch(t,r,key(t,started(t,r,ls)),m)
  early(c,t,r,k,q,m,out,found(t,r,ls,m,ok),back)

def missing(ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Limit{True{},0n},ls}

def absent(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,+ls: W.Locals,
           failed: {A.run(test(),A.begin(started(t,r,inputs(c,t,r,k,q))),m) == H.jump(missing(ls),1n) : W.Flow}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(missing(ls)) : W.Flow}:
  +start = started(t,r,inputs(c,t,r,k,q))
  +out = missing(ls)
  early(c,t,r,k,q,m,out,
    E.block(test(),T.writable_found(),start,W.Plain{W.Saved{}},H.jump(out,1n),H.jump(out,0n),m,failed,{==},{==}),
    {==})

def below(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,bad: {H.negative(r) == True{} : Bool}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(missing(started(t,r,inputs(c,t,r,k,q)))) : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +start = started(t,r,ls)
  low : {A.run(T.writable_sign(),A.begin(start),m) == push(start,W.Flag{True{}}) : W.Flow} =
    %bad : {A.run(T.writable_sign(),A.begin(start),m) == push(start,W.Flag{_}) : W.Flow}
    sign(t,r,ls,m)
  absent(c,t,r,k,q,m,start,
    E.sequence(J.prefix(T.writable_sign()),limit(),A.begin(start),push(start,W.Flag{True{}}),H.jump(missing(start),1n),m,low,{==}))

def beyond(+c: N.Context,+t: Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
           ok: {H.negative(r) == False{} : Bool},bad: {high(t,r) == True{} : Bool}) ->
  {A.run(T.writable_code(),A.begin(inputs(c,t,r,k,q)),m) == A.begin(missing(key(t,started(t,r,inputs(c,t,r,k,q))))) : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +first = started(t,r,ls)
  +next = key(t,first)
  +out = H.jump(missing(next),1n)
  high_key : {A.run(limit(),push(first,W.Flag{False{}}),m) == out : W.Flow} =
    %bad : {A.run(limit(),push(first,W.Flag{False{}}),m) == Bool.pick(W.Flow,Bool.not(_),H.jump(next,0n),out) : W.Flow}
    bound(t,r,ls,m)
  absent(c,t,r,k,q,m,next,
    E.sequence(J.prefix(T.writable_sign()),limit(),A.begin(first),push(first,W.Flag{False{}}),out,m,
      passed_sign(t,r,ls,m,ok),high_key))
