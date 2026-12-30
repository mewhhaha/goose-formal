import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticAvailable.bend as H
import ./DiagnosticRetry.bend as R
import ./DiagnosticBreak.bend as X
import ./DiagnosticBreakStep.bend as Y
import ./Target.bend as T

# An exit can be skipped for either reason. For a continue on an
# inactive row, distinguish the anonymous and named paths to that row.
type Skip is Data:
  Different{}
  Anonymous{}
  Matching{}

def reason(h: Skip,+ns: H.Nodes,+i: Nat,+b: X.Body,+j: Nat,test: Bool) -> Type:
  match h:
    case Different{}:
      {Y.anonymous(ns,i) == False{} : Bool} & {Y.same(ns,i,b,j) == False{} : Bool}
    case Anonymous{}:
      {Y.anonymous(ns,i) == True{} : Bool} & {test == True{} : Bool} & {Y.active(b,j) == False{} : Bool}
    case Matching{}:
      {Y.anonymous(ns,i) == False{} : Bool} & {Y.same(ns,i,b,j) == True{} : Bool} &
      {test == True{} : Bool} & {Y.active(b,j) == False{} : Bool}

def fields(ns: H.Nodes,i: Nat,test: Bool,+ls: W.Locals) -> Data:
  +Sigma<R.value(ls,6n,W.Frame{0n}), _ =>
    +Sigma<R.value(ls,9n,W.Flag{test}), _ =>
      +Sigma<R.value(ls,10n,X.node(ns,i)), _ =>
        R.value(ls,11n,W.Flag{False{}})>>>

def named() -> W.Code:
  J.emit(J.prefix(T.break_negative()),J.emit(J.prefix(T.break_equal()),T.break_next()))

def check() -> W.Code:
  J.emit(J.prefix(T.break_continuing()),W.Block{J.emit(J.prefix(T.break_again()),T.break_skip()),T.break_resume()})

def choose() -> W.Code:
  W.Block{named(),W.Block{check(),T.break_leave()}}

def diff(+ns: H.Nodes,+i: Nat,+b: X.Body,+j: Nat,+test: Bool,+ls: W.Locals,+m: Nat,
         stable: fields(ns,i,test,ls),ok: reason(Different{},ns,i,b,j,test)) ->
  {X.run(named(),X.live(ls,Y.snapshot(b,j)),m) == W.Jump{1n,ls,X.state(Y.snapshot(b,j))} : W.Flow}:
  (ptr,_,+node,alias) = stable
  (no,differ) = ok
  +data = Y.snapshot(b,j)
  +s = X.state(data)
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{1n,ls,s}
  X.sequence(J.prefix(T.break_negative()),J.emit(J.prefix(T.break_equal()),T.break_next()),start,start,out,m,
    %no : {X.run(T.break_negative(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},start) : W.Flow}
    Y.signed(ns,i,ls,data,m,node),
    X.sequence(J.prefix(T.break_equal()),T.break_next(),start,start,out,m,
      %differ : {X.run(T.break_equal(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},start) : W.Flow}
      Y.compared(ns,i,b,j,ls,m,ptr,node),Y.next(ls,data,m,alias)))

def unnamed(+ns: H.Nodes,+i: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,
            node: R.value(ls,10n,X.node(ns,i)),ok: {Y.anonymous(ns,i) == True{} : Bool}) ->
  {X.run(named(),X.live(ls,data),m) == W.Jump{0n,ls,X.state(data)} : W.Flow}:
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{0n,ls,X.state(data)}
  X.sequence(J.prefix(T.break_negative()),J.emit(J.prefix(T.break_equal()),T.break_next()),start,out,out,m,
    %ok : {X.run(T.break_negative(),start,m) == Bool.pick(W.Flow,_,out,start) : W.Flow}
    Y.signed(ns,i,ls,data,m,node),{==})

def equal(+ns: H.Nodes,+i: Nat,+b: X.Body,+j: Nat,+ls: W.Locals,+m: Nat,
          ptr: R.value(ls,6n,W.Frame{0n}),+node: R.value(ls,10n,X.node(ns,i)),
          no: {Y.anonymous(ns,i) == False{} : Bool},yes: {Y.same(ns,i,b,j) == True{} : Bool}) ->
  {X.run(named(),X.live(ls,Y.snapshot(b,j)),m) == W.Jump{0n,ls,X.state(Y.snapshot(b,j))} : W.Flow}:
  +data = Y.snapshot(b,j)
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{0n,ls,X.state(data)}
  X.sequence(J.prefix(T.break_negative()),J.emit(J.prefix(T.break_equal()),T.break_next()),start,start,out,m,
    %no : {X.run(T.break_negative(),start,m) == Bool.pick(W.Flow,_,out,start) : W.Flow}
    Y.signed(ns,i,ls,data,m,node),
    X.sequence(J.prefix(T.break_equal()),T.break_next(),start,out,out,m,
      %yes : {X.run(T.break_equal(),start,m) == Bool.pick(W.Flow,_,out,start) : W.Flow}
      Y.compared(ns,i,b,j,ls,m,ptr,node),{==}))

def inactive(+b: X.Body,+j: Nat,+test: Bool,+ls: W.Locals,+m: Nat,
             ptr: R.value(ls,6n,W.Frame{0n}),mode: R.value(ls,9n,W.Flag{test}),alias: R.value(ls,11n,W.Flag{False{}}),
             yes: {test == True{} : Bool},no: {Y.active(b,j) == False{} : Bool}) ->
  {X.run(check(),X.live(ls,Y.snapshot(b,j)),m) == W.Jump{1n,ls,X.state(Y.snapshot(b,j))} : W.Flow}:
  +data = Y.snapshot(b,j)
  +s = X.state(data)
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{1n,ls,s}
  +back : W.Flow = W.Jump{2n,ls,s}
  +again = J.emit(J.prefix(T.break_again()),T.break_skip())
  X.sequence(J.prefix(T.break_continuing()),W.Block{again,T.break_resume()},start,start,out,m,
    Y.continuing(ls,data,m,%yes : R.value(ls,9n,W.Flag{_}) mode),
    X.block(again,T.break_resume(),ls,s,back,out,m,
      X.sequence(J.prefix(T.break_again()),T.break_skip(),start,start,back,m,
        %no : {X.run(T.break_again(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},start) : W.Flow}
        Y.again(b,j,ls,m,ptr),Y.skip(ls,data,m,alias)),{==},{==}))

def skipped(+h: Skip,+ns: H.Nodes,+i: Nat,+b: X.Body,+j: Nat,+test: Bool,+ls: W.Locals,+m: Nat,
            stable: fields(ns,i,test,ls),ok: reason(h,ns,i,b,j,test)) ->
  {X.run(choose(),X.live(ls,Y.snapshot(b,j)),m) == W.Jump{0n,ls,X.state(Y.snapshot(b,j))} : W.Flow}:
  match h:
    case Different{}:
      +s = X.state(Y.snapshot(b,j))
      X.block(named(),W.Block{check(),T.break_leave()},ls,s,W.Jump{1n,ls,s},W.Jump{0n,ls,s},m,
        diff(ns,i,b,j,test,ls,m,stable,ok),{==},{==})
    case Anonymous{}:
      (ptr,mode,node,alias) = stable
      (anon,yes,no) = ok
      +data = Y.snapshot(b,j)
      +s = X.state(data)
      +out : W.Flow = W.Jump{0n,ls,s}
      X.block(named(),W.Block{check(),T.break_leave()},ls,s,out,out,m,
        unnamed(ns,i,ls,data,m,node,anon),{==},
        X.block(check(),T.break_leave(),ls,s,W.Jump{1n,ls,s},out,m,
          inactive(b,j,test,ls,m,ptr,mode,alias,yes,no),{==},{==}))
    case Matching{}:
      (+ptr,mode,node,alias) = stable
      (named_test,eq,yes,no) = ok
      +s = X.state(Y.snapshot(b,j))
      +out : W.Flow = W.Jump{0n,ls,s}
      X.block(named(),W.Block{check(),T.break_leave()},ls,s,out,out,m,
        equal(ns,i,b,j,ls,m,ptr,node,named_test,eq),{==},
        X.block(check(),T.break_leave(),ls,s,W.Jump{1n,ls,s},out,m,
          inactive(b,j,test,ls,m,ptr,mode,alias,yes,no),{==},{==}))
