import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticBreak.bend as K
import ./SelectedFlow.bend as F
import ./Target.bend as T

# The caller reserves more than the default 48-byte scratch area.
# Use the ordinary interpreter's allowance from the original body.
def budget() -> {W.allowance(T.yield_code()) == 96n : Nat}:
  {==}

def exec(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,96n)

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(exec(code,f,m))

def sequence(+p: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {run(J.emit(p,W.End{}),f,m) == g : W.Flow},b: {run(t,g,m) == out : W.Flow}) ->
  {run(J.emit(p,t),f,m) == out : W.Flow}:
  +first = exec(J.emit(p,W.End{}),f,m)
  %Equal.sym(W.Flow,exec(J.emit(p,t),f,m),exec(t,first,m),J.compose_in(p,t,f,m,10n,96n)) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,run(t,first,m),run(t,g,m),out,F.exec_in(t,first,m,g,96n,a),b)

def block(+code: W.Code,+tail: W.Code,+ls: W.Locals,+s: W.State,+g: W.Flow,+out: W.Flow,+m: Nat,
          a: {run(code,W.Run{ls,W.EmptyStack{},s},m) == g : W.Flow},end: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {run(tail,W.leave(g),m) == out : W.Flow}) ->
  {run(W.Block{code,tail},W.Run{ls,W.EmptyStack{},s},m) == out : W.Flow}:
  +first = exec(code,W.Run{ls,W.EmptyStack{},s},m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),end)
  Equal.trans(W.Flow,run(tail,W.leave(first),m),run(tail,W.leave(g),m),out,
    F.exec_in(tail,W.leave(first),m,W.leave(g),96n,ok),b)

# The negative instance short-circuits both auxiliary tests, but
# only after the node address has been formed and bounds checked.
def report(tail: W.Code) -> W.Code:
  W.Block{T.yield_parallel(),J.emit(J.prefix(T.yield_send()),tail)}

def failure(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.yield_args()),W.Block{report(tail),exit})

def checked(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.yield_sign()),J.emit(J.prefix(T.yield_jump()),failure(tail,exit)))

def body(tail: W.Code,exit: W.Code,other: W.Code) -> W.Code:
  J.emit(J.prefix(T.yield_load()),W.Block{checked(tail,exit),other})

def code(tail: W.Code,exit: W.Code,other: W.Code,close: W.Code) -> W.Code:
  inner = J.emit(J.prefix(T.yield_node()),body(tail,exit,other))
  J.emit(J.prefix(T.yield_frame()),W.Block{inner,close})

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

# Preserve the second diagnostic and the entire indexed path.
def other() -> W.Code:
  Cut.after(43n,Cut.block(62n,T.yield_code()))

def split() ->
  {code(invoke(),T.yield_exit(),other(),T.yield_close()) == T.yield_code() : W.Code}:
  {==}

# The handoff ends immediately before the call. Nothing after the
# call, including the final frame restoration, is assumed to run.
def prefix() -> W.Code:
  code(W.End{},W.End{},W.End{},W.End{})

def text(q: Nat) -> W.Slot:
  W.Packed{q,45n,T.yield_text()}

type Body is Data:
  At{ptr: Nat,instance: Nat,fields: W.Slot}

def instance(b: Body) -> Nat:
  match b:
    case At{_,j,_}: j

def record(b: Body) -> W.Slot:
  match b:
    case At{ptr,j,rest}:
      W.Record{ptr,0n,W.Cell{65n,W.Long{j},W.Cell{97n,W.Flag{False{}},rest}}}

def inputs(p: W.Slot,u: W.Slot,b: Body,i: Nat,q: Nat) -> W.Locals:
  base : W.Locals = W.ImageAt{19n,34n,5n,q,T.yield_text(),W.BaseLocals{}}
  W.SetAt{3n,W.Long{i},W.SetAt{2n,record(b),W.SetAt{1n,u,W.SetAt{0n,p,base}}}}

def state() -> W.State:
  W.Copying{W.Saved{},96n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Frame{77n},W.SetAt{13n,W.Frame{72n},W.SetAt{12n,W.Frame{67n},W.SetAt{11n,W.Frame{65n},
    W.SetAt{10n,W.Frame{63n},W.SetAt{9n,W.Frame{61n},W.SetAt{8n,W.Frame{49n},W.SetAt{7n,W.Frame{37n},
    W.SetAt{6n,W.Frame{0n},W.SetAt{6n,W.Frame{96n},W.SetAt{5n,W.Frame{0n},ls}}}}}}}}}}}

def frame(+ls: W.Locals,+m: Nat) ->
  {run(T.yield_frame(),A.begin(ls),m) == live(framed(ls)) : W.Flow}:
  {==}

def loaded(+ns: H.Nodes,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,K.node(ns,i),W.SetAt{26n,H.data(ns),W.SetAt{15n,H.table(ns),framed(ls)}}}

def fetched(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.yield_node(),live(framed(inputs(A.program(c,ns),u,b,i,q))),m) ==
   K.bounded(H.rows(ns),i,live(loaded(ns,i,inputs(A.program(c,ns),u,b,i,q)))) : W.Flow}:
  match ns:
    case H.Table{h,d,xs}: {==}

def read(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat,ok: K.valid(ns,i)) ->
  {run(T.yield_node(),live(framed(inputs(A.program(c,ns),u,b,i,q))),m) ==
   live(loaded(ns,i,inputs(A.program(c,ns),u,b,i,q))) : W.Flow}:
  (no,yes) = ok
  +ls = inputs(A.program(c,ns),u,b,i,q)
  +out = live(loaded(ns,i,ls))
  +start = live(framed(ls))
  %yes : {run(T.yield_node(),start,m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
  %no : {run(T.yield_node(),start,m) ==
         Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,S.rows(H.rows(ns))),out,W.Trap{})) : W.Flow}
  fetched(c,ns,u,b,i,q,m)

# Failure to form the node address traps in the uncut function,
# even if the body contains an invalid coroutine instance.
def trapped(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat,
            bad: {Nat.is_ge(i,S.rows(H.rows(ns))) == True{} : Bool}) ->
  {F.path(W.limited_in(T.yield_code(),A.begin(inputs(A.program(c,ns),u,b,i,q)),m,10n,W.allowance(T.yield_code()))) == W.Trap{} : W.Flow}:
  +ls = inputs(A.program(c,ns),u,b,i,q)
  +start = live(framed(ls))
  +after = body(invoke(),T.yield_exit(),other())
  +inner = J.emit(J.prefix(T.yield_node()),after)
  %Equal.sym(Nat,W.allowance(T.yield_code()),96n,budget()) :
    {F.path(W.limited_in(T.yield_code(),A.begin(ls),m,10n,_)) == W.Trap{} : W.Flow}
  %split() : {run(_,A.begin(ls),m) == W.Trap{} : W.Flow}
  sequence(J.prefix(T.yield_frame()),W.Block{inner,T.yield_close()},A.begin(ls),start,W.Trap{},m,
    frame(ls,m),
    block(inner,T.yield_close(),framed(ls),state(),W.Trap{},W.Trap{},m,
      sequence(J.prefix(T.yield_node()),after,start,W.Trap{},W.Trap{},m,
        %bad : {run(T.yield_node(),start,m) == Bool.pick(W.Flow,_,W.Trap{},
          Bool.pick(W.Flow,Nat.is_lt(i,S.rows(H.rows(ns))),live(loaded(ns,i,ls)),W.Trap{})) : W.Flow}
        fetched(c,ns,u,b,i,q,m),{==}),{==},{==}))

def saved(b: Body,ls: W.Locals) -> W.Locals:
  W.SetAt{26n,W.Long{instance(b)},ls}

def prepared(+p: W.Slot,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.yield_load(),live(loaded(ns,i,inputs(p,u,b,i,q))),m) ==
   live(saved(b,loaded(ns,i,inputs(p,u,b,i,q)))) : W.Flow}:
  match b:
    case At{ptr,j,rest}: {==}

def negative(j: Nat) -> Bool:
  Cmp.is_lt(Z.compare(j,0n))

def sign(ls: W.Locals,j: Nat) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{negative(j)},W.EmptyStack{}},state()}

def tested(+ls: W.Locals,+b: Body,+m: Nat) ->
  {run(T.yield_sign(),live(saved(b,ls)),m) == sign(saved(b,ls),instance(b)) : W.Flow}:
  {==}

def missing(+ls: W.Locals,+j: Nat,+m: Nat,yes: {negative(j) == True{} : Bool}) ->
  {run(T.yield_jump(),sign(ls,j),m) == live(ls) : W.Flow}:
  %Equal.sym(Bool,negative(j),True{},yes) :
    {run(T.yield_jump(),W.Run{ls,W.Push{W.Flag{_},W.EmptyStack{}},state()},m) == live(ls) : W.Flow}
  {==}

def arguments(p: W.Slot,b: Body,i: Nat,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{18n,W.Flag{False{}},W.SetAt{28n,text(q),W.SetAt{27n,W.Long{i},W.SetAt{17n,record(b),W.SetAt{16n,p,ls}}}}}

def operands(p: W.Slot,i: Nat,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{i},W.Push{p,W.EmptyStack{}}}}

def ready(p: W.Slot,ns: H.Nodes,u: W.Slot,+b: Body,+i: Nat,q: Nat) -> W.Locals:
  saved(b,loaded(ns,i,inputs(p,u,b,i,q)))

def copied(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {run(T.yield_args(),live(ready(A.program(c,ns),ns,u,b,i,q)),m) ==
   live(arguments(A.program(c,ns),b,i,q,ready(A.program(c,ns),ns,u,b,i,q))) : W.Flow}:
  match b:
    case At{ptr,j,rest}: {==}

def serial(+p: W.Slot,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.yield_parallel(),live(arguments(p,b,i,q,ls)),m) ==
   W.Jump{0n,arguments(p,b,i,q,ls),state()} : W.Flow}:
  match b:
    case At{ptr,j,rest}: {==}

def sent(+c: N.Context,+ns: H.Nodes,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {run(T.yield_send(),live(arguments(A.program(c,ns),b,i,q,ls)),m) ==
   W.Run{arguments(A.program(c,ns),b,i,q,ls),operands(A.program(c,ns),i,q),state()} : W.Flow}:
  {==}

def out(+p: W.Slot,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat) -> W.Flow:
  W.Run{arguments(p,b,i,q,ready(p,ns,u,b,i,q)),operands(p,i,q),state()}

def forwarded(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {run(failure(W.End{},W.End{}),live(ready(A.program(c,ns),ns,u,b,i,q)),m) ==
   out(A.program(c,ns),ns,u,b,i,q) : W.Flow}:
  +p : W.Slot = A.program(c,ns)
  +ls = ready(p,ns,u,b,i,q)
  +next = arguments(p,b,i,q,ls)
  +end = out(p,ns,u,b,i,q)
  sequence(J.prefix(T.yield_args()),W.Block{report(W.End{}),W.End{}},live(ls),live(next),end,m,
    copied(c,ns,u,b,i,q,m),
    block(report(W.End{}),W.End{},next,state(),end,end,m,
      block(T.yield_parallel(),T.yield_send(),next,state(),W.Jump{0n,next,state()},end,m,
        serial(p,b,i,q,ls,m),{==},sent(c,ns,b,i,q,ls,m)),{==},{==}))

def reported(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat,
             yes: {negative(instance(b)) == True{} : Bool}) ->
  {run(checked(W.End{},W.End{}),live(ready(A.program(c,ns),ns,u,b,i,q)),m) ==
   out(A.program(c,ns),ns,u,b,i,q) : W.Flow}:
  +p = A.program(c,ns)
  +ls = loaded(ns,i,inputs(p,u,b,i,q))
  +next = saved(b,ls)
  +end = out(p,ns,u,b,i,q)
  +path = failure(W.End{},W.End{})
  sequence(J.prefix(T.yield_sign()),J.emit(J.prefix(T.yield_jump()),path),
    live(next),sign(next,instance(b)),end,m,tested(ls,b,m),
    sequence(J.prefix(T.yield_jump()),path,sign(next,instance(b)),live(next),end,m,
      missing(next,instance(b),m,yes),forwarded(c,ns,u,b,i,q,m)))

def miss(ns: H.Nodes,i: Nat,b: Body) -> Type:
  K.valid(ns,i) & {negative(instance(b)) == True{} : Bool}

def delivered(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat,
              ok: miss(ns,i,b)) ->
  {run(prefix(),A.begin(inputs(A.program(c,ns),u,b,i,q)),m) == out(A.program(c,ns),ns,u,b,i,q) : W.Flow}:
  (exists,yes) = ok
  +p = A.program(c,ns)
  +ls = inputs(p,u,b,i,q)
  +first = framed(ls)
  +second = loaded(ns,i,ls)
  +next = saved(b,second)
  +end = out(p,ns,u,b,i,q)
  +test = checked(W.End{},W.End{})
  +after = body(W.End{},W.End{},W.End{})
  +inner = J.emit(J.prefix(T.yield_node()),after)
  sequence(J.prefix(T.yield_frame()),W.Block{inner,W.End{}},A.begin(ls),live(first),end,m,
    frame(ls,m),
    block(inner,W.End{},first,state(),end,end,m,
      sequence(J.prefix(T.yield_node()),after,live(first),live(second),end,m,read(c,ns,u,b,i,q,m,exists),
        sequence(J.prefix(T.yield_load()),W.Block{test,W.End{}},live(second),live(next),end,m,
          prepared(p,ns,u,b,i,q,m),
          block(test,W.End{},next,state(),end,end,m,reported(c,ns,u,b,i,q,m,yes),{==},{==}))),{==},{==}))
