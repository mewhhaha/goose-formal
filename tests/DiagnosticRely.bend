import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticExpectStop.bend as X
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticWritable.bend as Q
import ./Target.bend as T
import ./CallerTarget.bend as C

# The checker tables have different strides. The copied field is
# writable_use at byte 36, not nonnegative_use at byte 52.
def columns() -> W.Slot:
  W.Column{36n,8n,W.Word{},W.Unknown{}}

def table(t: Q.Checker) -> W.Slot:
  match t:
    case Q.At{_,_,_,d,ys,_}: W.Rows{d,131n,columns(),ys}

def checker(+t: Q.Checker,at: Nat) -> W.Slot:
  W.Record{Q.address(t),at,W.Cell{92n,W.Inline{table(t)},
    W.Cell{116n,W.Inline{Q.names(t)},W.Cell{2152n,W.Long{Q.watch_target(t)},W.Unknown{}}}}}

def context(c: N.Context) -> N.Context:
  M.message(c,T.rely_text())

def program(c: N.Context) -> W.Slot:
  B.program(Y.caller(context(c)))

def base(q: Nat) -> W.Locals:
  W.ImageAt{25n,104n,2n,q,T.rely_text(),W.FlagAt{80n,32n,1n,False{},W.BaseLocals{}}}

def inputs(c: N.Context,t: Q.Checker,r: Nat,k: Nat,q: Nat) -> W.Locals:
  image : W.Locals = base(q)
  W.SetAt{3n,W.Long{k},W.SetAt{2n,W.Long{r},W.SetAt{1n,checker(t,0n),W.SetAt{0n,program(c),image}}}}

def stack(c: N.Context,k: Nat,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,88n,T.rely_text()},W.Push{W.Long{k},W.Push{program(c),W.EmptyStack{}}}}

def used(+t: Q.Checker,r: Nat) -> Nat:
  H.field(Q.variables(t),Q.index(t,r),8n)

def sends(+t: Q.Checker,+r: Nat) -> Data:
  +Sigma<Q.checks(t,r), _ =>
    +Sigma<{H.inside(Q.variables(t),Q.index(t,r)) == True{} : Bool}, _ => {H.negative(used(t,r)) == False{} : Bool}>>

# The row needs 136 bytes of scratch, including alignment.
# Use the ordinary interpreter's allowance from the original body.
def budget() -> {W.allowance(T.rely_code()) == 136n : Nat}:
  {==}

def exec(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,W.allowance(T.rely_code()))

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(exec(code,f,m))

def sequence(+p: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {run(J.emit(p,W.End{}),f,m) == g : W.Flow},b: {run(t,g,m) == out : W.Flow}) ->
  {run(J.emit(p,t),f,m) == out : W.Flow}:
  +first = exec(J.emit(p,W.End{}),f,m)
  %Equal.sym(W.Flow,exec(J.emit(p,t),f,m),exec(t,first,m),J.compose_in(p,t,f,m,10n,W.allowance(T.rely_code()))) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,run(t,first,m),run(t,g,m),out,F.exec_in(t,first,m,g,W.allowance(T.rely_code()),a),b)

def block(+code: W.Code,+tail: W.Code,+ls: W.Locals,+s: W.State,+g: W.Flow,+out: W.Flow,+m: Nat,
          a: {run(code,W.Run{ls,W.EmptyStack{},s},m) == g : W.Flow},end: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {run(tail,W.leave(g),m) == out : W.Flow}) ->
  {run(W.Block{code,tail},W.Run{ls,W.EmptyStack{},s},m) == out : W.Flow}:
  +first = exec(code,W.Run{ls,W.EmptyStack{},s},m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),end)
  Equal.trans(W.Flow,run(tail,W.leave(first),m),run(tail,W.leave(g),m),out,
    F.exec_in(tail,W.leave(first),m,W.leave(g),W.allowance(T.rely_code()),ok),b)

def state(data: W.Slot) -> W.State:
  W.Copying{W.Saved{},136n,data}

def live(ls: W.Locals,data: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(data)}

def empty(ls: W.Locals) -> W.Flow:
  live(ls,W.Unknown{})

def jump(ls: W.Locals,d: Nat) -> W.Flow:
  W.Jump{d,ls,state(W.Unknown{})}

def push(ls: W.Locals,v: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},state(W.Unknown{})}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Frame{0n},W.SetAt{10n,W.Frame{136n},W.SetAt{9n,W.Frame{0n},ls}}}

def seeded(r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{r},framed(ls)}

def started(t: Q.Checker,r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Flag{False{}},W.SetAt{6n,W.Long{r},W.SetAt{11n,checker(t,0n),ls}}}

def key(t: Q.Checker,ls: W.Locals) -> W.Locals:
  W.SetAt{13n,checker(t,116n),ls}

def saved(+t: Q.Checker,r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{Q.index(t,r)},W.SetAt{7n,Q.names(t),W.SetAt{11n,checker(t,116n),ls}}}

def selected(+t: Q.Checker,+r: Nat,ls: W.Locals) -> W.Locals:
  saved(t,r,key(t,started(t,r,ls)))

def kept(+t: Q.Checker,+r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{Q.index(t,r)},selected(t,r,ls)}

def pointer(t: Q.Checker,j: Nat) -> W.Slot:
  match t:
    case Q.At{p,d,xs,e,ys,w}: W.row_pointer(e,131n,columns(),ys,j)

def value(+t: Q.Checker,r: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,pointer(t,Q.index(t,r)),W.SetAt{7n,table(t),W.SetAt{12n,checker(t,92n),W.SetAt{11n,W.Frame{0n},ls}}}}

def row(+t: Q.Checker,r: Nat) -> W.Slot:
  W.project(columns(),S.row_at(Q.variables(t),Q.index(t,r)))

def first(c: N.Context,t: Q.Checker,+r: Nat,k: Nat,q: Nat) -> W.Locals:
  seeded(r,inputs(c,t,r,k,q))

def finish(c: N.Context,+t: Q.Checker,+r: Nat,k: Nat,q: Nat) -> W.Locals:
  value(t,r,kept(t,r,first(c,t,r,k,q)))

def limit() -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},T.rely_limit(),T.rely_missing()}

def test() -> W.Code:
  J.emit(J.prefix(T.rely_sign()),limit())

def lookup() -> W.Code:
  W.Block{test(),T.rely_found()}

def copy(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_copy()),J.emit(J.prefix(T.rely_note()),tail))

def proceed(tail: W.Code) -> W.Code:
  W.Block{T.rely_guard(),J.emit(J.prefix(T.rely_take()),copy(tail))}

def after(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_keep()),proceed(tail))

def start(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_start()),W.Block{lookup(),after(tail)})

def turn(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_test()),start(tail))

def report(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_load()),J.emit(J.prefix(T.rely_check()),J.emit(J.prefix(T.rely_args()),tail)))

def rest() -> W.Code:
  W.Block{report(W.Call{T.diagnose(),3n,C.code(),W.End{}}),T.rely_suffix()}

def before(body: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_seed()),W.Block{body,W.Step{W.Br{0n},W.End{}}})

def code(body: W.Code) -> W.Code:
  J.emit(J.prefix(T.rely_frame()),W.Block{before(body),T.rely_restore()})

def split() ->
  {code(W.Loop{turn(Q.call(rest())),W.End{}}) == T.rely_code() : W.Code}:
  {==}

def unfolded() ->
  {code(W.Block{W.unroll(1n,turn(Q.call(rest()))),W.End{}}) == W.budgeted(T.rely_code(),1n,0n,[]) : W.Code}:
  {==}

def reservation() ->
  {W.peak(W.stack_frames(code(W.Loop{turn(Q.call(W.End{})),W.End{}}))) == 152n : Nat}:
  {==}

def frame(+ls: W.Locals,+m: Nat) ->
  {run(T.rely_frame(),A.begin(ls),m) == empty(framed(ls)) : W.Flow}:
  {==}

def seed(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_seed(),empty(framed(inputs(c,t,r,k,q))),m) == empty(first(c,t,r,k,q)) : W.Flow}:
  {==}

def test_symbol(+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.rely_test(),empty(seeded(r,ls)),m) ==
   Bool.pick(W.Flow,H.negative(r),jump(seeded(r,ls),1n),empty(seeded(r,ls))) : W.Flow}:
  {==}

def initialized(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_start(),empty(first(c,t,r,k,q)),m) == empty(started(t,r,first(c,t,r,k,q))) : W.Flow}:
  {==}

def sign(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.rely_sign(),empty(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{H.negative(r)}) : W.Flow}:
  {==}

def bound(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(limit(),push(started(t,r,ls),W.Flag{False{}}),m) ==
   Bool.pick(W.Flow,Bool.not(Q.high(t,r)),jump(key(t,started(t,r,ls)),0n),
     jump(W.SetAt{4n,W.Limit{True{},0n},key(t,started(t,r,ls))},1n)) : W.Flow}:
  match t:
    case Q.At{p,d,xs,e,ys,w}: {==}

def read(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.rely_found(),empty(key(t,started(t,r,ls))),m) ==
   Bool.pick(W.Flow,H.inside(Q.keys(t),r),jump(saved(t,r,key(t,started(t,r,ls))),0n),W.Trap{}) : W.Flow}:
  match t:
    case Q.At{p,d,xs,e,ys,w}: {==}

def passed_sign(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat,
                ok: {H.negative(r) == False{} : Bool}) ->
  {run(T.rely_sign(),empty(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{False{}}) : W.Flow}:
  %ok : {run(T.rely_sign(),empty(started(t,r,ls)),m) == push(started(t,r,ls),W.Flag{_}) : W.Flow}
  sign(t,r,ls,m)

def entered(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat,
            low: {H.negative(r) == False{} : Bool},ok: {Q.high(t,r) == False{} : Bool}) ->
  {run(test(),empty(started(t,r,ls)),m) == jump(key(t,started(t,r,ls)),0n) : W.Flow}:
  +first = started(t,r,ls)
  +out = jump(key(t,first),0n)
  +back = jump(W.SetAt{4n,W.Limit{True{},0n},key(t,first)},1n)
  loaded : {run(limit(),push(first,W.Flag{False{}}),m) == out : W.Flow} =
    %ok : {run(limit(),push(first,W.Flag{False{}}),m) == Bool.pick(W.Flow,Bool.not(_),out,back) : W.Flow}
    bound(t,r,ls,m)
  sequence(J.prefix(T.rely_sign()),limit(),empty(first),push(first,W.Flag{False{}}),out,m,
    passed_sign(t,r,ls,m,low),loaded)

def found(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat,go: Q.matched(t,r)) ->
  {run(lookup(),empty(started(t,r,ls)),m) == jump(saved(t,r,key(t,started(t,r,ls))),0n) : W.Flow}:
  (low,small,within) = go
  +first = started(t,r,ls)
  +loc = key(t,first)
  +out = jump(saved(t,r,loc),0n)
  value : {run(T.rely_found(),empty(loc),m) == out : W.Flow} =
    %within : {run(T.rely_found(),empty(loc),m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
    read(t,r,ls,m)
  block(test(),T.rely_found(),first,state(W.Unknown{}),jump(loc,0n),out,m,
    entered(t,r,ls,m,low,small),{==},value)

def branch(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.rely_guard(),empty(kept(t,r,ls)),m) ==
   Bool.pick(W.Flow,H.present(Q.index(t,r)),jump(kept(t,r,ls),0n),jump(kept(t,r,ls),3n)) : W.Flow}:
  {==}

def take(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_take(),empty(kept(t,r,first(c,t,r,k,q))),m) ==
   H.bounded(Q.variables(t),Q.index(t,r),empty(finish(c,t,r,k,q))) : W.Flow}:
  match t:
    case Q.At{p,d,xs,e,ys,w}: {==}

def copied(+t: Q.Checker,+r: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.rely_copy(),empty(value(t,r,ls)),m) == live(value(t,r,ls),row(t,r)) : W.Flow}:
  match t:
    case Q.At{p,d,xs,e,ys,w}: {==}

def args(c: N.Context,+t: Q.Checker,+r: Nat,k: Nat) -> W.Stack:
  W.Push{W.Long{k},W.Push{W.Small{2n},W.Push{W.Long{r},W.Push{W.Long{Q.index(t,r)},
    W.Push{checker(t,0n),W.Push{program(c),W.EmptyStack{}}}}}}}

def supplied(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_note(),live(finish(c,t,r,k,q),row(t,r)),m) ==
   W.Run{finish(c,t,r,k,q),args(c,t,r,k),state(row(t,r))} : W.Flow}:
  {==}

# Compose through the unsigned table check, the entire row copy and
# the six arguments at the evaluation point of wchk_note_glob_use.
def offered(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,q: Nat) -> W.Flow:
  W.Run{finish(c,t,r,k,q),args(c,t,r,k),state(row(t,r))}

def transfer(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
             valid: {H.inside(Q.variables(t),Q.index(t,r)) == True{} : Bool}) ->
  {run(J.emit(J.prefix(T.rely_take()),copy(W.End{})),empty(kept(t,r,first(c,t,r,k,q))),m) ==
   offered(c,t,r,k,q) : W.Flow}:
  +ls = kept(t,r,first(c,t,r,k,q))
  +next = finish(c,t,r,k,q)
  +out = offered(c,t,r,k,q)
  yes = Equal.trans(W.Flow,run(T.rely_take(),empty(ls),m),H.bounded(Q.variables(t),Q.index(t,r),empty(next)),empty(next),
    take(c,t,r,k,q,m),H.safe(Q.variables(t),Q.index(t,r),empty(next),valid))
  sequence(J.prefix(T.rely_take()),copy(W.End{}),empty(ls),empty(next),out,m,yes,
    sequence(J.prefix(T.rely_copy()),T.rely_note(),empty(next),live(next,row(t,r)),out,m,
      copied(t,r,ls,m),supplied(c,t,r,k,q,m)))

def guarded(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            positive: {H.present(Q.index(t,r)) == True{} : Bool},
            valid: {H.inside(Q.variables(t),Q.index(t,r)) == True{} : Bool}) ->
  {run(after(W.End{}),empty(selected(t,r,first(c,t,r,k,q))),m) == offered(c,t,r,k,q) : W.Flow}:
  +ls = first(c,t,r,k,q)
  +next = kept(t,r,ls)
  +out = offered(c,t,r,k,q)
  yes : {run(T.rely_guard(),empty(next),m) == jump(next,0n) : W.Flow} =
    %positive : {run(T.rely_guard(),empty(next),m) == Bool.pick(W.Flow,_,jump(next,0n),jump(next,3n)) : W.Flow}
    branch(t,r,ls,m)
  sequence(J.prefix(T.rely_keep()),proceed(W.End{}),empty(selected(t,r,ls)),empty(next),out,m,{==},
    block(T.rely_guard(),J.emit(J.prefix(T.rely_take()),copy(W.End{})),next,state(W.Unknown{}),
      jump(next,0n),out,m,yes,{==},transfer(c,t,r,k,q,m,valid)))

def stepped(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: Q.matched(t,r), positive: {H.present(Q.index(t,r)) == True{} : Bool},
            valid: {H.inside(Q.variables(t),Q.index(t,r)) == True{} : Bool}) ->
  {run(turn(W.End{}),empty(first(c,t,r,k,q)),m) == offered(c,t,r,k,q) : W.Flow}:
  (+low,small,within) = ok
  +ls = first(c,t,r,k,q)
  +init = started(t,r,ls)
  +next = selected(t,r,ls)
  +out = offered(c,t,r,k,q)
  yes : {run(T.rely_test(),empty(ls),m) == empty(ls) : W.Flow} =
    %low : {run(T.rely_test(),empty(ls),m) == Bool.pick(W.Flow,_,jump(ls,1n),empty(ls)) : W.Flow}
    test_symbol(r,inputs(c,t,r,k,q),m)
  sequence(J.prefix(T.rely_test()),start(W.End{}),empty(ls),empty(ls),out,m,yes,
    sequence(J.prefix(T.rely_start()),W.Block{lookup(),after(W.End{})},empty(ls),empty(init),out,m,
      initialized(c,t,r,k,q,m),
      block(lookup(),after(W.End{}),init,state(W.Unknown{}),jump(next,0n),out,m,
        found(t,r,ls,m,(low,small,within)),{==},guarded(c,t,r,k,q,m,positive,valid))))

# The straight prefix runs to the first call inside the bounded
# iteration. split and unfolded retain the enclosing labels.
def prefix() -> W.Code:
  J.emit(J.prefix(T.rely_frame()),J.emit(J.prefix(T.rely_seed()),turn(W.End{})))

def reached(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: Q.matched(t,r), positive: {H.present(Q.index(t,r)) == True{} : Bool},
            valid: {H.inside(Q.variables(t),Q.index(t,r)) == True{} : Bool}) ->
  {run(prefix(),A.begin(inputs(c,t,r,k,q)),m) == offered(c,t,r,k,q) : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +out = offered(c,t,r,k,q)
  sequence(J.prefix(T.rely_frame()),J.emit(J.prefix(T.rely_seed()),turn(W.End{})),A.begin(ls),empty(framed(ls)),out,m,
    frame(ls,m),sequence(J.prefix(T.rely_seed()),turn(W.End{}),empty(framed(ls)),empty(first(c,t,r,k,q)),out,m,
      seed(c,t,r,k,q,m),stepped(c,t,r,k,q,m,ok,positive,valid)))

# Kind two, as opposed to the named writer's kind three. Both
# watcher guards are checked in the same quoted function.
def child(c: N.Context,+t: Q.Checker,+r: Nat,k: Nat,q: Nat) -> W.Locals:
  W.SetAt{0n,program(c),W.SetAt{1n,checker(t,0n),W.SetAt{2n,W.Long{Q.index(t,r)},W.SetAt{3n,W.Long{r},
    W.SetAt{4n,W.Small{2n},W.SetAt{5n,W.Long{k},base(q)}}}}}}

def masked(ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Small{2n},Q.framed(ls)}

def mask(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_mask(),E.run(Q.framed(child(c,t,r,k,q)),Q.held()),m) ==
   E.run(masked(child(c,t,r,k,q)),Q.held()) : W.Flow}:
  {==}

def watch(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_watch(),E.run(masked(child(c,t,r,k,q)),Q.held()),m) ==
   W.Run{masked(child(c,t,r,k,q)),W.Push{W.Flag{Q.watching(t)},W.EmptyStack{}},Q.held()} : W.Flow}:
  match t:
    case Q.At{p,d,xs,e,ys,w}: {==}

def quiet(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.writable_flag(),E.run(masked(child(c,t,r,k,q)),Q.held()),m) ==
   W.Jump{0n,masked(child(c,t,r,k,q)),Q.held()} : W.Flow}:
  {==}

def skipped(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {Q.watching(t) == False{} : Bool}) ->
  {A.run(Q.rest(),E.run(masked(child(c,t,r,k,q)),Q.held()),m) == W.Jump{0n,masked(child(c,t,r,k,q)),Q.held()} : W.Flow}:
  +ls = masked(child(c,t,r,k,q))
  +out : W.Flow = W.Jump{0n,ls,Q.held()}
  +start = E.run(ls,Q.held())
  test : {A.run(T.writable_watch(),start,m) == W.Run{ls,W.Push{W.Flag{False{}},W.EmptyStack{}},Q.held()} : W.Flow} =
    %ok : {A.run(T.writable_watch(),start,m) == W.Run{ls,W.Push{W.Flag{_},W.EmptyStack{}},Q.held()} : W.Flow}
    watch(c,t,r,k,q,m)
  E.block(Q.check(),Q.flag(),ls,Q.held(),out,out,m,
    E.sequence(J.prefix(T.writable_watch()),T.writable_skip(),start,W.Run{ls,W.Push{W.Flag{False{}},W.EmptyStack{}},Q.held()},
      out,m,test,{==}),{==},
    E.block(T.writable_flag(),W.Step{W.Br{0n},W.End{}},ls,Q.held(),out,out,m,quiet(c,t,r,k,q,m),{==},{==}))

def returned(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {Q.watching(t) == False{} : Bool}) ->
  {A.run(T.callee571(),A.begin(child(c,t,r,k,q)),m) == A.begin(masked(child(c,t,r,k,q))) : W.Flow}:
  +ls = child(c,t,r,k,q)
  +first = Q.framed(ls)
  +out = A.begin(masked(ls))
  +g : W.Flow = W.Jump{0n,masked(ls),Q.held()}
  %Q.helper() : {A.run(_,A.begin(ls),m) == out : W.Flow}
  E.sequence(J.prefix(T.writable_frame()),Q.body(),A.begin(ls),E.run(first,Q.held()),out,m,Q.frame(ls,m),
    E.block(Q.inside(),T.writable_restore(),first,Q.held(),g,out,m,
      E.sequence(J.prefix(T.writable_mask()),Q.rest(),E.run(first,Q.held()),E.run(masked(ls),Q.held()),g,m,
        mask(c,t,r,k,q,m),skipped(c,t,r,k,q,m,ok)),{==},{==}))

# Model the private child area explicitly. Only the six parameters
# and shared statics enter the child. No argument is a caller frame
# address. A fault, residual operand or unbalanced frame cannot resume.
def resume(f: W.Flow,data: W.Slot) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}: live(ls,data)
    case _: W.Trap{}

def observe(f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,s,W.Copying{W.Saved{},136n,data}}:
      resume(A.run(Q.call(W.End{}),W.Run{ls,s,W.Plain{W.Saved{}}},m),data)
    case _: W.Trap{}

def resumed(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,ok: {Q.watching(t) == False{} : Bool}) ->
  {observe(offered(c,t,r,k,q),m) == live(finish(c,t,r,k,q),row(t,r)) : W.Flow}:
  +caller = finish(c,t,r,k,q)
  +start = A.begin(child(c,t,r,k,q))
  +data = row(t,r)
  %returned(c,t,r,k,q,m,ok) :
    {observe(offered(c,t,r,k,q),m) == resume(F.path(W.resume(_,caller)),data) : W.Flow}
  %X.resumed(W.exec(T.callee571(),start,m),caller) :
    {observe(offered(c,t,r,k,q),m) == resume(_,data) : W.Flow}
  {==}

def pushed(ls: W.Locals,data: W.Slot,x: Nat) -> W.Flow:
  W.Run{ls,W.Push{W.Long{x},W.EmptyStack{}},state(data)}

def load(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_load(),live(finish(c,t,r,k,q),row(t,r)),m) ==
   pushed(finish(c,t,r,k,q),row(t,r),used(t,r)) : W.Flow}:
  {==}

def tested(+ls: W.Locals,+data: W.Slot,+x: Nat,+m: Nat) ->
  {run(T.rely_check(),pushed(ls,data,x),m) ==
   Bool.pick(W.Flow,H.negative(x),W.Jump{0n,ls,state(data)},live(ls,data)) : W.Flow}:
  {==}

def sent(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {run(T.rely_args(),live(finish(c,t,r,k,q),row(t,r)),m) ==
   W.Run{finish(c,t,r,k,q),stack(c,k,q),state(row(t,r))} : W.Flow}:
  {==}

def passed(c: N.Context,t: Q.Checker,r: Nat,k: Nat,q: Nat,+m: Nat) -> W.Flow:
  f = run(prefix(),A.begin(inputs(c,t,r,k,q)),m)
  run(report(W.End{}),observe(f,m),m)

def chosen(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,go: sends(t,r)) ->
  {passed(c,t,r,k,q,m) == W.Run{finish(c,t,r,k,q),stack(c,k,q),state(row(t,r))} : W.Flow}:
  ((ok,positive,idle),valid,yes) = go
  +ls = finish(c,t,r,k,q)
  +data = row(t,r)
  +out : W.Flow = W.Run{ls,stack(c,k,q),state(data)}
  +value = pushed(ls,data,used(t,r))
  check : {run(T.rely_check(),value,m) == live(ls,data) : W.Flow} =
    %yes : {run(T.rely_check(),value,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,state(data)},live(ls,data)) : W.Flow}
    tested(ls,data,used(t,r),m)
  %Equal.sym(W.Flow,run(prefix(),A.begin(inputs(c,t,r,k,q)),m),offered(c,t,r,k,q),
      reached(c,t,r,k,q,m,ok,positive,valid)) :
    {run(report(W.End{}),observe(_,m),m) == out : W.Flow}
  %Equal.sym(W.Flow,observe(offered(c,t,r,k,q),m),live(ls,data),resumed(c,t,r,k,q,m,idle)) :
    {run(report(W.End{}),_,m) == out : W.Flow}
  sequence(J.prefix(T.rely_load()),J.emit(J.prefix(T.rely_check()),T.rely_args()),live(ls,data),value,out,m,
    load(c,t,r,k,q,m),
    sequence(J.prefix(T.rely_check()),T.rely_args(),value,live(ls,data),out,m,check,sent(c,t,r,k,q,m)))
