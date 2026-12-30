import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticAccept.bend as E
import ./Target.bend as T

# The caller saves 24 bytes for opcode emission. A lookup miss
# bypasses that code but still reaches cg_fail with this frame live.
def report(tail: W.Code) -> W.Code:
  W.Block{T.branch_parallel(),J.emit(J.prefix(T.branch_send()),tail)}

def failure(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.branch_failure()),W.Block{report(tail),W.End{}})

def walk(turn: W.Code,tail: W.Code) -> W.Code:
  W.Block{turn,failure(tail)}

def code(turn: W.Code,tail: W.Code,close: W.Code) -> W.Code:
  J.emit(J.prefix(T.branch_frame()),W.Block{J.emit(J.prefix(T.branch_init()),walk(turn,tail)),close})

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

def split() ->
  {code(W.Loop{T.branch_turn(),W.End{}},invoke(),T.branch_close()) == T.branch_code() : W.Code}:
  {==}

def visit(next: W.Code) -> W.Code:
  J.emit(J.prefix(T.branch_test()),W.rewind(T.branch_tail(),next))

def turns(k: Nat) -> W.Code:
  W.Block{visit(W.unroll(k,T.branch_turn())),W.End{}}

def quoted(+k: Nat) ->
  {code(turns(k),invoke(),T.branch_close()) == W.budgeted(T.branch_code(),1n+k,0n,[]) : W.Code}:
  {==}

type Body is Data:
  At{addr: Nat,header: Nat,data: Nat,rows: List<&2,List<&2,Nat>>,failed: Bool,node: Nat,other: W.Slot}

def labels(b: Body) -> W.Slot:
  match b:
    case At{_,h,p,xs,_,_,_}: W.Header{h,W.Rows{p,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}}

def rows(b: Body) -> List<&2,List<&2,Nat>>:
  match b:
    case At{_,_,_,xs,_,_,_}: xs

def node(b: Body) -> Nat:
  match b:
    case At{_,_,_,_,_,i,_}: i

# On the serial miss path no instruction modifies f. The branch
# writing failed is still present in the quotation, after the test.
def record(+b: Body) -> W.Slot:
  match b:
    case At{a,h,p,xs,failed,i,other}:
      view : W.Slot = W.Header{h,W.Rows{p,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}}
      W.Record{a,0n,W.Cell{21n,view,W.Cell{97n,W.Flag{False{}},W.Cell{98n,W.Flag{failed},W.Cell{99n,W.Long{i},other}}}}}

def text(q: Nat) -> W.Slot:
  W.Packed{q,44n,T.branch_text()}

def inputs(p: W.Slot,b: Body,i: Nat,test: Bool,q: Nat) -> W.Locals:
  +base : W.Locals = W.ImageAt{82n,1n,5n,q,T.branch_text(),W.BaseLocals{}}
  W.SetAt{3n,W.Flag{test},W.SetAt{2n,W.Long{i},W.SetAt{1n,record(b),W.SetAt{0n,p,base}}}}

def state() -> W.State:
  W.Copying{W.Saved{},24n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Frame{2n},W.SetAt{5n,W.Frame{0n},W.SetAt{5n,W.Frame{24n},W.SetAt{4n,W.Frame{0n},ls}}}}

def ready(+b: Body,test: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{18n,W.Long{S.rows(rows(b))},W.SetAt{8n,labels(b),W.SetAt{7n,W.Flag{test},framed(ls)}}}

def arguments(p: W.Slot,+b: Body,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Flag{False{}},W.SetAt{19n,text(q),W.SetAt{18n,W.Long{node(b)},W.SetAt{6n,record(b),W.SetAt{5n,p,ls}}}}}

def operands(p: W.Slot,b: Body,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{node(b)},W.Push{p,W.EmptyStack{}}}}

def frame(+ls: W.Locals,+m: Nat) ->
  {A.run(T.branch_frame(),A.begin(ls),m) == live(framed(ls)) : W.Flow}:
  {==}

def initialized(+p: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat) ->
  {A.run(T.branch_init(),live(framed(inputs(p,b,i,test,q))),m) ==
   live(ready(b,test,inputs(p,b,i,test,q))) : W.Flow}:
  match b:
    case At{a,h,d,xs,f,n,r}: {==}

def empty(+p: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,none: {rows(b) == [] : List<&2,List<&2,Nat>>}) ->
  {A.run(T.branch_test(),live(ready(b,test,inputs(p,b,i,test,q))),m) ==
   W.Jump{1n,ready(b,test,inputs(p,b,i,test,q)),state()} : W.Flow}:
  +ls = ready(b,test,inputs(p,b,i,test,q))
  %Equal.sym(List<&2,List<&2,Nat>>,rows(b),[],none) :
    {Bool.pick(W.Flow,Cmp.is_le(Z.compare(S.rows(_),0n)),W.Jump{1n,ls,state()},live(ls)) ==
      W.Jump{1n,ls,state()} : W.Flow}
  {==}

def outside(+p: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,none: {rows(b) == [] : List<&2,List<&2,Nat>>}) ->
  {A.run(turns(0n),live(ready(b,test,inputs(p,b,i,test,q))),m) ==
   W.Jump{0n,ready(b,test,inputs(p,b,i,test,q)),state()} : W.Flow}:
  +ls = ready(b,test,inputs(p,b,i,test,q))
  +jump : W.Flow = W.Jump{1n,ls,state()}
  E.block(visit(W.exhausted()),W.End{},ls,state(),jump,W.leave(jump),m,
    E.sequence(J.prefix(T.branch_test()),W.rewind(T.branch_tail(),W.exhausted()),live(ls),jump,jump,m,
      empty(p,b,i,test,q,m,none),{==}),{==},{==})

def copied(+ptr: Nat,+fields: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat) ->
  {A.run(T.branch_failure(),live(ready(b,test,inputs(W.Record{ptr,0n,fields},b,i,test,q))),m) ==
   live(arguments(W.Record{ptr,0n,fields},b,q,ready(b,test,inputs(W.Record{ptr,0n,fields},b,i,test,q)))) : W.Flow}:
  match b:
    case At{a,h,d,xs,f,n,r}: {==}

def serial(+p: W.Slot,+b: Body,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.branch_parallel(),live(arguments(p,b,q,ls)),m) ==
   W.Jump{0n,arguments(p,b,q,ls),state()} : W.Flow}:
  match b:
    case At{a,h,d,xs,f,n,r}: {==}

def sent(+addr: Nat,+fields: W.Slot,+b: Body,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.branch_send(),live(arguments(W.Record{addr,0n,fields},b,q,ls)),m) ==
   W.Run{arguments(W.Record{addr,0n,fields},b,q,ls),operands(W.Record{addr,0n,fields},b,q),state()} : W.Flow}:
  {==}

def out(+p: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat) -> W.Flow:
  W.Run{arguments(p,b,q,ready(b,test,inputs(p,b,i,test,q))),operands(p,b,q),state()}

def forwarded(+addr: Nat,+fields: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat) ->
  {A.run(failure(W.End{}),live(ready(b,test,inputs(W.Record{addr,0n,fields},b,i,test,q))),m) ==
   out(W.Record{addr,0n,fields},b,i,test,q) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +ls = ready(b,test,inputs(p,b,i,test,q))
  +next = arguments(p,b,q,ls)
  +end = out(p,b,i,test,q)
  E.sequence(J.prefix(T.branch_failure()),W.Block{report(W.End{}),W.End{}},live(ls),live(next),end,m,
    copied(addr,fields,b,i,test,q,m),
    E.block(report(W.End{}),W.End{},next,state(),end,end,m,
      E.block(T.branch_parallel(),T.branch_send(),next,state(),W.Jump{0n,next,state()},end,m,
        serial(p,b,q,ls,m),{==},sent(addr,fields,b,q,ls,m)),{==},{==}))

# Run through the call operands. No result or frame restoration is
# assumed for the linked reporter in this theorem.
def delivered(+addr: Nat,+fields: W.Slot,+b: Body,+i: Nat,+test: Bool,+q: Nat,+m: Nat,
              none: {rows(b) == [] : List<&2,List<&2,Nat>>}) ->
  {A.run(code(turns(0n),W.End{},W.End{}),A.begin(inputs(W.Record{addr,0n,fields},b,i,test,q)),m) ==
   out(W.Record{addr,0n,fields},b,i,test,q) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +ls = inputs(p,b,i,test,q)
  +start = ready(b,test,ls)
  +end = out(p,b,i,test,q)
  +scan = walk(turns(0n),W.End{})
  +body = J.emit(J.prefix(T.branch_init()),scan)
  E.sequence(J.prefix(T.branch_frame()),W.Block{body,W.End{}},A.begin(ls),live(framed(ls)),end,m,
    frame(ls,m),
    E.block(body,W.End{},framed(ls),state(),end,end,m,
      E.sequence(J.prefix(T.branch_init()),scan,live(framed(ls)),live(start),end,m,
        initialized(p,b,i,test,q,m),
        E.block(turns(0n),failure(W.End{}),start,state(),W.Jump{0n,start,state()},end,m,
          outside(p,b,i,test,q,m,none),{==},forwarded(addr,fields,b,i,test,q,m))),{==},{==}))
