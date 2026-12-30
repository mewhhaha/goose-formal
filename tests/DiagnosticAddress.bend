import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./DiagnosticFailure.bend as A
import ./DiagnosticAccept.bend as E
import ./Target.bend as T

# cg_address first checks for a missing node. The negative path
# enters the inlined cg_body_fail before dereferencing any row.
def report(tail: W.Code) -> W.Code:
  W.Block{T.address_parallel(),J.emit(J.prefix(T.address_send()),tail)}

def failure(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.address_args()),W.Block{report(tail),exit})

def checked(tail: W.Code,exit: W.Code) -> W.Code:
  J.emit(J.prefix(T.address_sign()),J.emit(J.prefix(T.address_jump()),failure(tail,exit)))

def code(tail: W.Code,exit: W.Code,other: W.Code,close: W.Code) -> W.Code:
  J.emit(J.prefix(T.address_frame()),W.Block{W.Block{checked(tail,exit),other},close})

def invoke() -> W.Code:
  W.Call{T.cg(),3n,T.failure(False{}),W.End{}}

# Preserve the entire nonnegative suffix after this nested block.
def other() -> W.Code:
  Cut.after(1n,Cut.block(38n,T.address_code()))

def split() ->
  {code(invoke(),T.address_exit(),other(),T.address_close()) == T.address_code() : W.Code}:
  {==}

# The handoff ends immediately before the call. Nothing after the
# call, including the final frame restoration, is assumed to run.
def prefix() -> W.Code:
  code(W.End{},W.End{},W.End{},W.End{})

def text(q: Nat) -> W.Slot:
  W.Packed{q,33n,T.address_text()}

type Body is Data:
  At{ptr: Nat, fields: W.Slot}

def record(b: Body) -> W.Slot:
  match b:
    case At{ptr,rest}: W.Record{ptr,0n,W.Cell{97n,W.Flag{False{}},rest}}

def inputs(p: W.Slot,u: W.Slot,b: Body,i: Nat,q: Nat) -> W.Locals:
  base : W.Locals = W.ImageAt{11n,6n,5n,q,T.address_text(),W.BaseLocals{}}
  W.SetAt{3n,W.Long{i},W.SetAt{2n,record(b),W.SetAt{1n,u,W.SetAt{0n,p,base}}}}

def state() -> W.State:
  W.Copying{W.Saved{},48n,W.Unknown{}}

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{35n,W.Frame{34n},W.SetAt{34n,W.Frame{32n},W.SetAt{33n,W.Frame{30n},W.SetAt{32n,W.Frame{28n},
    W.SetAt{31n,W.Frame{0n},W.SetAt{31n,W.Frame{48n},W.SetAt{30n,W.Frame{0n},ls}}}}}}}

def arguments(p: W.Slot,b: Body,i: Nat,q: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{38n,W.Flag{False{}},W.SetAt{20n,text(q),W.SetAt{19n,W.Long{i},W.SetAt{37n,record(b),W.SetAt{36n,p,ls}}}}}

def operands(p: W.Slot,i: Nat,q: Nat) -> W.Stack:
  W.Push{text(q),W.Push{W.Long{i},W.Push{p,W.EmptyStack{}}}}

def high(i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(i,0n))

def sign(ls: W.Locals,i: Nat) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{high(i)},W.EmptyStack{}},state()}

def frame(+ls: W.Locals,+m: Nat) ->
  {A.run(T.address_frame(),A.begin(ls),m) == live(framed(ls)) : W.Flow}:
  {==}

def tested(+p: W.Slot,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.address_sign(),live(framed(inputs(p,u,b,i,q))),m) ==
   sign(framed(inputs(p,u,b,i,q)),i) : W.Flow}:
  {==}

def missing(+ls: W.Locals,+i: Nat,+m: Nat,no: {high(i) == False{} : Bool}) ->
  {A.run(T.address_jump(),sign(ls,i),m) == live(ls) : W.Flow}:
  %Equal.sym(Bool,high(i),False{},no) :
    {A.run(T.address_jump(),W.Run{ls,W.Push{W.Flag{_},W.EmptyStack{}},state()},m) == live(ls) : W.Flow}
  {==}

def copied(+addr: Nat,+fields: W.Slot,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.address_args(),live(framed(inputs(W.Record{addr,0n,fields},u,b,i,q))),m) ==
   live(arguments(W.Record{addr,0n,fields},b,i,q,framed(inputs(W.Record{addr,0n,fields},u,b,i,q)))) : W.Flow}:
  match b:
    case At{ptr,rest}: {==}

def serial(+p: W.Slot,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.address_parallel(),live(arguments(p,b,i,q,ls)),m) ==
   W.Jump{0n,arguments(p,b,i,q,ls),state()} : W.Flow}:
  match b:
    case At{ptr,rest}: {==}

def sent(+addr: Nat,+fields: W.Slot,+b: Body,+i: Nat,+q: Nat,+ls: W.Locals,+m: Nat) ->
  {A.run(T.address_send(),live(arguments(W.Record{addr,0n,fields},b,i,q,ls)),m) ==
   W.Run{arguments(W.Record{addr,0n,fields},b,i,q,ls),operands(W.Record{addr,0n,fields},i,q),state()} : W.Flow}:
  {==}

def out(+p: W.Slot,+u: W.Slot,+b: Body,+i: Nat,+q: Nat) -> W.Flow:
  W.Run{arguments(p,b,i,q,framed(inputs(p,u,b,i,q))),operands(p,i,q),state()}

def forwarded(+addr: Nat,+fields: W.Slot,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat) ->
  {A.run(failure(W.End{},W.End{}),live(framed(inputs(W.Record{addr,0n,fields},u,b,i,q))),m) ==
   out(W.Record{addr,0n,fields},u,b,i,q) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +ls = framed(inputs(p,u,b,i,q))
  +next = arguments(p,b,i,q,ls)
  +end = out(p,u,b,i,q)
  E.sequence(J.prefix(T.address_args()),W.Block{report(W.End{}),W.End{}},live(ls),live(next),end,m,
    copied(addr,fields,u,b,i,q,m),
    E.block(report(W.End{}),W.End{},next,state(),end,end,m,
      E.block(T.address_parallel(),T.address_send(),next,state(),W.Jump{0n,next,state()},end,m,
        serial(p,b,i,q,ls,m),{==},sent(addr,fields,b,i,q,ls,m)),{==},{==}))

def delivered(+addr: Nat,+fields: W.Slot,+u: W.Slot,+b: Body,+i: Nat,+q: Nat,+m: Nat,
              no: {high(i) == False{} : Bool}) ->
  {A.run(prefix(),A.begin(inputs(W.Record{addr,0n,fields},u,b,i,q)),m) ==
   out(W.Record{addr,0n,fields},u,b,i,q) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +ls = inputs(p,u,b,i,q)
  +next = framed(ls)
  +end = out(p,u,b,i,q)
  +inner = checked(W.End{},W.End{})
  +body : W.Code = W.Block{inner,W.End{}}
  +failure_path = failure(W.End{},W.End{})
  E.sequence(J.prefix(T.address_frame()),W.Block{body,W.End{}},A.begin(ls),live(next),end,m,
    frame(ls,m),
    E.block(body,W.End{},next,state(),end,end,m,
      E.block(inner,W.End{},next,state(),end,end,m,
        E.sequence(J.prefix(T.address_sign()),J.emit(J.prefix(T.address_jump()),failure_path),
          live(next),sign(next,i),end,m,tested(p,u,b,i,q,m),
          E.sequence(J.prefix(T.address_jump()),failure_path,sign(next,i),live(next),end,m,
            missing(next,i,m,no),forwarded(addr,fields,u,b,i,q,m))),{==},{==}),{==},{==}))
