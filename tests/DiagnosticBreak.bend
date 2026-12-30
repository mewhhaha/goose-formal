import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./SelectedFlow.bend as F
import ./Target.bend as T

# The caller reserves more than the default 48-byte scratch area.
# Use the ordinary interpreter's allowance from the original body.
def budget() -> {W.allowance(T.break_code()) == 96n : Nat}:
  {==}

def exec(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,W.allowance(T.break_code()))

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(exec(code,f,m))

def sequence(+p: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {run(J.emit(p,W.End{}),f,m) == g : W.Flow},b: {run(t,g,m) == out : W.Flow}) ->
  {run(J.emit(p,t),f,m) == out : W.Flow}:
  +first = exec(J.emit(p,W.End{}),f,m)
  %Equal.sym(W.Flow,exec(J.emit(p,t),f,m),exec(t,first,m),J.compose_in(p,t,f,m,10n,W.allowance(T.break_code()))) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,run(t,first,m),run(t,g,m),out,F.exec_in(t,first,m,g,W.allowance(T.break_code()),a),b)

def block(+code: W.Code,+tail: W.Code,+ls: W.Locals,+s: W.State,+g: W.Flow,+out: W.Flow,+m: Nat,
          a: {run(code,W.Run{ls,W.EmptyStack{},s},m) == g : W.Flow},end: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {run(tail,W.leave(g),m) == out : W.Flow}) ->
  {run(W.Block{code,tail},W.Run{ls,W.EmptyStack{},s},m) == out : W.Flow}:
  +first = exec(code,W.Run{ls,W.EmptyStack{},s},m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),end)
  Equal.trans(W.Flow,run(tail,W.leave(first),m),run(tail,W.leave(g),m),out,
    F.exec_in(tail,W.leave(first),m,W.leave(g),W.allowance(T.break_code()),ok),b)

# cg_break has two distinct continue edges. Each copy of this loop
# body keeps its own label, including the last visit at cursor zero.
def failure(tail: W.Code) -> W.Code:
  +send : W.Code = W.Block{T.break_parallel(),J.emit(J.prefix(T.break_send()),tail)}
  J.emit(J.prefix(T.break_failure()),W.Block{send,W.End{}})

def rest(loop: W.Code,tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.break_init()),W.Block{loop,failure(tail)})

def code(loop: W.Code,tail: W.Code,close: W.Code) -> W.Code:
  body = J.emit(J.prefix(T.break_node()),rest(loop,tail))
  J.emit(J.prefix(T.break_frame()),W.Block{body,close})

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

def turns(n: Nat) -> W.Code:
  W.restarts(1n+n,T.break_turn())

def split() ->
  {code(W.Loop{T.break_turn(),W.End{}},invoke(),T.break_close()) == T.break_code() : W.Code}:
  {==}

def quoted(+n: Nat) ->
  {code(turns(n),invoke(),T.break_close()) == W.budgeted(T.break_code(),1n+n,0n,[]) : W.Code}:
  {==}

type Body is Data:
  At{addr: Nat,header: Nat,data: Nat,rows: List<&2,List<&2,Nat>>,failed: Bool,other: W.Slot}

def columns() -> W.Slot:
  W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}}

def rows(b: Body) -> List<&2,List<&2,Nat>>:
  match b:
    case At{_,_,_,xs,_,_}: xs

def table(d: Nat,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{d,80n,columns(),xs}

def exits(b: Body) -> W.Slot:
  match b:
    case At{_,h,d,xs,_,_}: W.Header{h,table(d,xs)}

def record(b: Body) -> W.Slot:
  match b:
    case At{a,h,d,xs,f,r}:
      W.Record{a,0n,W.Cell{25n,W.Header{h,table(d,xs)},W.Cell{97n,W.Flag{False{}},W.Cell{98n,W.Flag{f},r}}}}

def text(q: Nat) -> W.Slot:
  W.Packed{q,45n,T.break_text()}

def state(data: W.Slot) -> W.State:
  W.Copying{W.Saved{},96n,data}

def live(ls: W.Locals,data: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(data)}

def inputs(p: W.Slot,u: W.Slot,b: Body,i: Nat,test: Bool,q: Nat) -> W.Locals:
  ls : W.Locals = W.ImageAt{70n,16n,5n,q,T.break_text(),W.BaseLocals{}}
  W.SetAt{4n,W.Flag{test},W.SetAt{3n,W.Long{i},W.SetAt{2n,record(b),W.SetAt{1n,u,W.SetAt{0n,p,ls}}}}}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Frame{85n},W.SetAt{7n,W.Frame{80n},W.SetAt{6n,W.Frame{0n},W.SetAt{6n,W.Frame{96n},W.SetAt{5n,W.Frame{0n},ls}}}}}

def frame(+ls: W.Locals,+m: Nat) ->
  {run(T.break_frame(),A.begin(ls),m) == live(framed(ls),W.Unknown{}) : W.Flow}:
  {==}

def node(ns: H.Nodes,i: Nat) -> W.Slot:
  match ns:
    case H.Table{_,d,xs}:
      W.row_pointer(d,64n,W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}},xs,i)

def loaded(+ns: H.Nodes,i: Nat,test: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,node(ns,i),W.SetAt{19n,H.data(ns),W.SetAt{10n,H.table(ns),W.SetAt{9n,W.Flag{test},framed(ls)}}}}

def bounded(+xs: List<&2,List<&2,Nat>>,+i: Nat,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(i,S.rows(xs)),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),f,W.Trap{}))

def fetched(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat) ->
  {run(T.break_node(),live(framed(inputs(A.program(c,ns),u,b,i,test,q)),W.Unknown{}),m) ==
   bounded(H.rows(ns),i,live(loaded(ns,i,test,inputs(A.program(c,ns),u,b,i,test,q)),W.Unknown{})) : W.Flow}:
  match ns:
    case H.Table{h,d,xs}: {==}

def valid(+ns: H.Nodes,+i: Nat) -> Type:
  {Nat.is_ge(i,S.rows(H.rows(ns))) == False{} : Bool} & {Nat.is_lt(i,S.rows(H.rows(ns))) == True{} : Bool}

def read(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,ok: valid(ns,i)) ->
  {run(T.break_node(),live(framed(inputs(A.program(c,ns),u,b,i,test,q)),W.Unknown{}),m) ==
   live(loaded(ns,i,test,inputs(A.program(c,ns),u,b,i,test,q)),W.Unknown{}) : W.Flow}:
  (no,yes) = ok
  +ls = inputs(A.program(c,ns),u,b,i,test,q)
  +out = live(loaded(ns,i,test,ls),W.Unknown{})
  +start = live(framed(ls),W.Unknown{})
  %yes : {run(T.break_node(),start,m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
  %no : {run(T.break_node(),start,m) ==
         Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,S.rows(H.rows(ns))),out,W.Trap{})) : W.Flow}
  fetched(c,ns,u,b,i,test,q,m)

# No exit lookup can be performed if even taking the Node reference
# would fail. This claim uses the original body, not the loop copies.
def trapped(+c: N.Context,+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,
            bad: {Nat.is_ge(i,S.rows(H.rows(ns))) == True{} : Bool}) ->
  {run(T.break_code(),A.begin(inputs(A.program(c,ns),u,b,i,test,q)),m) == W.Trap{} : W.Flow}:
  +ls = inputs(A.program(c,ns),u,b,i,test,q)
  +start = live(framed(ls),W.Unknown{})
  +after = rest(W.Loop{T.break_turn(),W.End{}},invoke())
  +body = J.emit(J.prefix(T.break_node()),after)
  %split() : {run(_,A.begin(ls),m) == W.Trap{} : W.Flow}
  sequence(J.prefix(T.break_frame()),W.Block{body,T.break_close()},A.begin(ls),start,W.Trap{},m,
    frame(ls,m),
    block(body,T.break_close(),framed(ls),state(W.Unknown{}),W.Trap{},W.Trap{},m,
      sequence(J.prefix(T.break_node()),after,start,W.Trap{},W.Trap{},m,
        %bad : {run(T.break_node(),start,m) == Bool.pick(W.Flow,_,W.Trap{},
          Bool.pick(W.Flow,Nat.is_lt(i,S.rows(H.rows(ns))),live(loaded(ns,i,test,ls),W.Unknown{}),W.Trap{})) : W.Flow}
        fetched(c,ns,u,b,i,test,q,m),{==}),{==},{==}))

def ready(+b: Body,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Flag{False{}},W.SetAt{19n,W.Long{S.rows(rows(b))},W.SetAt{11n,exits(b),ls}}}

def prepared(+ns: H.Nodes,+u: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+p: W.Slot,+m: Nat) ->
  {run(T.break_init(),live(loaded(ns,i,test,inputs(p,u,b,i,test,q)),W.Unknown{}),m) ==
   live(ready(b,loaded(ns,i,test,inputs(p,u,b,i,test,q))),W.Unknown{}) : W.Flow}:
  match b:
    case At{a,h,d,xs,f,r}: {==}

def arguments(p: W.Slot,b: Body,i: Nat,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{20n,text(q),W.SetAt{19n,W.Long{i},W.SetAt{7n,record(b),W.SetAt{6n,p,ls}}}}}

def operands(p: W.Slot,i: Nat,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{i},W.Push{p,W.EmptyStack{}}}}

def serial(+p: W.Slot,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat) ->
  {run(T.break_parallel(),live(arguments(p,b,i,q,ls),data),m) ==
   W.Jump{0n,arguments(p,b,i,q,ls),state(data)} : W.Flow}:
  match b:
    case At{a,h,d,xs,f,r}: {==}

def sent(+c: N.Context,+ns: H.Nodes,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat) ->
  {run(T.break_send(),live(arguments(A.program(c,ns),b,i,q,ls),data),m) ==
   W.Run{arguments(A.program(c,ns),b,i,q,ls),operands(A.program(c,ns),i,q),state(data)} : W.Flow}:
  {==}
