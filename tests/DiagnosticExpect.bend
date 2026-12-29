import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./KindSource.bend as K
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as X
import ./DiagnosticAccept.bend as E
import ./DiagnosticAngleLink.bend as H

# The parse_next arm is present even though a mismatch skips it.
def choice() -> W.Code:
  W.Block{T.expect_compare(),T.expect_accept()}

def before() -> W.Code:
  J.emit(J.prefix(T.expect_bind()),W.Block{choice(),T.expect_arguments()})

def report() -> W.Code:
  W.Call{T.expect_target(),3n,T.parser(),W.End{}}

def check() -> W.Code:
  J.emit(J.prefix(before()),report())

def body() -> W.Code:
  J.emit(J.prefix(T.expect_save()),W.Block{check(),T.expect_return()})

def split() ->
  {W.Block{body(),T.expect_result()} == T.expect_code() : W.Code}:
  {==}

# parse_kind uses T_GT for the pending half of >>. The kind requested
# by this caller is an arbitrary i64, not a byte from the token array.
type Test is Data:
  Want{cache: Nat,half: Bool,request: Nat}

def expected(t: Test) -> Nat:
  match t:
    case Want{_,_,k}: k

def cursor(c: P.Cursor,t: Test) -> P.Cursor:
  match t:
    case Want{k,b,_}: X.cursor(c,k,b)

def read(t: Test) -> S.Value:
  match t:
    case Want{k,b,_}: G.eval(K.tree(),K.inputs(k,b),S.Exact{})

def value(t: Test) -> Nat:
  match t:
    case Want{k,b,_}: Bool.pick(Nat,b,40n,k)

def same(+t: Test) -> Bool:
  X.bit(S.binary(S.Eq{},S.Exact{},read(t),S.word(expected(t))))

def mismatch(+t: Test) -> S.Value:
  S.binary(S.Ne{},S.Exact{},read(t),S.word(expected(t)))

def differs(t: Test) -> Data:
  {mismatch(t) == S.bit(True{}) : S.Value}

def source(+t: Test) ->
  {mismatch(t) == S.bit(Bool.not(same(t))) : S.Value}:
  match t:
    case Want{k,False{},want}: {==}
    case Want{k,True{},want}: {==}

def twice(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def different(+t: Test,no: differs(t)) -> {same(t) == False{} : Bool}:
  %twice(same(t)) : {_ == False{} : Bool}
  %source(t) : {Bool.not(X.bit(_)) == False{} : Bool}
  %Equal.sym(S.Value,mismatch(t),S.bit(True{}),no) : {Bool.not(X.bit(_)) == False{} : Bool}
  {==}

def inputs(+c: P.Cursor,+t: Test,+d: P.Call) -> W.Locals:
  W.SetAt{3n,P.message(d),W.SetAt{2n,W.Long{expected(t)},
    W.SetAt{1n,P.pointer(cursor(c,t),0n),W.SetAt{0n,P.program(d),W.BaseLocals{}}}}}

def snapshot(+c: P.Cursor,+t: Test,d: P.Call) -> W.Locals:
  W.SetAt{7n,W.Long{P.position(c)},inputs(c,t,d)}

def bound(+c: P.Cursor,+t: Test,d: P.Call) -> W.Locals:
  W.SetAt{8n,W.Long{expected(t)},W.SetAt{12n,P.pointer(cursor(c,t),0n),snapshot(c,t,d)}}

def tested(+c: P.Cursor,+t: Test,d: P.Call) -> W.Locals:
  W.SetAt{5n,W.Long{value(t)},W.SetAt{13n,P.pointer(cursor(c,t),0n),bound(c,t,d)}}

def locals(c: P.Cursor,t: Test,d: P.Call) -> W.Locals:
  W.SetAt{11n,W.Flag{False{}},tested(c,t,d)}

def begun(+c: P.Cursor,+t: Test,+d: P.Call) ->
  {P.begin(inputs(c,t,d)) == E.run(inputs(c,t,d),X.state(cursor(c,t))) : W.Flow}:
  match d:
    case P.Report{p,x,q,text}: {==}

def saved(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_save(),E.run(inputs(c,t,d),X.state(cursor(c,t))),m) ==
   E.run(snapshot(c,t,d),X.state(cursor(c,t))) : W.Flow}:
  match t:
    case Want{k,b,w}: {==}

def bound_args(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_bind(),E.run(snapshot(c,t,d),X.state(cursor(c,t))),m) ==
   E.run(bound(c,t,d),X.state(cursor(c,t))) : W.Flow}:
  {==}

def compared(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_compare(),E.run(bound(c,t,d),X.state(cursor(c,t))),m) ==
   Bool.pick(W.Flow,same(t),W.Jump{0n,tested(c,t,d),X.state(cursor(c,t))},
     W.Jump{1n,locals(c,t,d),X.state(cursor(c,t))}) : W.Flow}:
  match t:
    case Want{k,False{},want}: {==}
    case Want{k,True{},want}: {==}

def missed(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {P.run(T.expect_compare(),E.run(bound(c,t,d),X.state(cursor(c,t))),m) ==
   W.Jump{1n,locals(c,t,d),X.state(cursor(c,t))} : W.Flow}:
  +s = X.state(cursor(c,t))
  %different(t,no) : {P.run(T.expect_compare(),E.run(bound(c,t,d),s),m) ==
         Bool.pick(W.Flow,_,W.Jump{0n,tested(c,t,d),s},W.Jump{1n,locals(c,t,d),s}) : W.Flow}
  compared(c,t,d,m)

def stack(c: P.Cursor,+d: P.Call) -> W.Stack:
  W.Push{P.message(d),W.Push{P.pointer(c,0n),W.Push{P.program(d),W.EmptyStack{}}}}

def handoff(+c: P.Cursor,+t: Test,+d: P.Call) -> W.Flow:
  W.Run{locals(c,t,d),stack(cursor(c,t),d),X.state(cursor(c,t))}

def forwarded(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_arguments(),E.run(locals(c,t,d),X.state(cursor(c,t))),m) ==
   handoff(c,t,d) : W.Flow}:
  match d:
    case P.Report{p,x,q,text}: {==}

def prefix(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) -> W.Flow:
  P.run(before(),P.run(T.expect_save(),P.begin(inputs(c,t,d)),m),m)

def ready(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {P.run(before(),E.run(snapshot(c,t,d),X.state(cursor(c,t))),m) == handoff(c,t,d) : W.Flow}:
  +s = X.state(cursor(c,t))
  +ls = locals(c,t,d)
  +out = handoff(c,t,d)
  +jump : W.Flow = W.Jump{0n,ls,s}
  E.sequence(J.prefix(T.expect_bind()),W.Block{choice(),T.expect_arguments()},E.run(snapshot(c,t,d),s),
    E.run(bound(c,t,d),s),out,m,bound_args(c,t,d,m),
    E.block(choice(),T.expect_arguments(),bound(c,t,d),s,jump,out,m,
      E.block(T.expect_compare(),T.expect_accept(),bound(c,t,d),s,W.Jump{1n,ls,s},jump,m,
        missed(c,t,d,m,no),{==},{==}),{==},forwarded(c,t,d,m)))

def passed(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {prefix(c,t,d,m) == handoff(c,t,d) : W.Flow}:
  +s = X.state(cursor(c,t))
  +ls = inputs(c,t,d)
  +out = handoff(c,t,d)
  %Equal.sym(W.Flow,P.begin(ls),E.run(ls,s),begun(c,t,d)) :
    {P.run(before(),P.run(T.expect_save(),_,m),m) == out : W.Flow}
  %Equal.sym(W.Flow,P.run(T.expect_save(),E.run(ls,s),m),E.run(snapshot(c,t,d),s),saved(c,t,d,m)) :
    {P.run(before(),_,m) == out : W.Flow}
  ready(c,t,d,m,no)

def outcome(c: P.Cursor,t: Test,d: P.Call,+m: Nat) -> P.Outcome:
  P.parse(H.handoff(prefix(c,t,d,m)),m)

def supplied(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {outcome(c,t,d,m) == P.called(cursor(c,t),d,m) : P.Outcome}:
  %Equal.sym(W.Flow,prefix(c,t,d,m),handoff(c,t,d),passed(c,t,d,m,no)) :
    {P.parse(H.handoff(_),m) == P.called(cursor(c,t),d,m) : P.Outcome}
  {==}

def reported(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t),ok: P.permitted(cursor(c,t))) ->
  {outcome(c,t,d,m) == P.branch(cursor(c,t),d,P.report(cursor(c,t))) : P.Outcome}:
  +x = cursor(c,t)
  %Equal.sym(P.Outcome,outcome(c,t,d,m),P.called(x,d,m),supplied(c,t,d,m,no)) :
    {_ == P.branch(x,d,P.report(x)) : P.Outcome}
  P.agreed(x,d,m,ok)

def trapped(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t),
            required: {P.tentative(cursor(c,t)) == False{} : Bool},
            prior: {P.numbered(cursor(c,t)) == True{} : Bool},bad: {P.inside(cursor(c,t)) == False{} : Bool}) ->
  {outcome(c,t,d,m) == P.Invalid{} : P.Outcome}:
  +x = cursor(c,t)
  %Equal.sym(P.Outcome,outcome(c,t,d,m),P.called(x,d,m),supplied(c,t,d,m,no)) :
    {_ == P.Invalid{} : P.Outcome}
  P.denied(x,d,m,required,prior,bad)

# parse_error is void. Only a normal return supplies the empty result
# stack and current fields. A report in progress cannot resume here.
def resume(f: W.Flow,o: P.Outcome,+m: Nat) -> W.Flow:
  match f o:
    case W.Run{ls,_,_} P.Returned{s}:
      back = W.resume(W.Run{W.BaseLocals{},W.EmptyStack{},s},ls)
      P.run(T.expect_result(),W.leave(P.run(T.expect_return(),W.leave(back),m)),m)
    case _ _: W.Trap{}

def result(+c: P.Cursor,t: Test,d: P.Call,s: W.State) -> W.Flow:
  +old : W.Slot = W.Long{P.position(c)}
  W.Run{W.SetAt{4n,old,locals(c,t,d)},W.Push{old,W.EmptyStack{}},s}

def returned(+c: P.Cursor,+t: Test,+d: P.Call,+s: W.State,+m: Nat) ->
  {resume(handoff(c,t,d),P.Returned{s},m) == result(c,t,d,s) : W.Flow}:
  {==}

def suppressed(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,+no: differs(t),ok: P.permitted(cursor(c,t)),
               quiet: {P.report(cursor(c,t)) == S.bit(False{}) : S.Value}) ->
  {resume(prefix(c,t,d,m),outcome(c,t,d,m),m) == result(c,t,d,P.written(cursor(c,t))) : W.Flow}:
  +x = cursor(c,t)
  +s = P.written(x)
  +out = result(c,t,d,s)
  %Equal.sym(W.Flow,prefix(c,t,d,m),handoff(c,t,d),passed(c,t,d,m,no)) :
    {resume(_,outcome(c,t,d,m),m) == out : W.Flow}
  %Equal.sym(P.Outcome,outcome(c,t,d,m),P.branch(x,d,P.report(x)),reported(c,t,d,m,no,ok)) :
    {resume(handoff(c,t,d),_,m) == out : W.Flow}
  %Equal.sym(S.Value,P.report(x),S.bit(False{}),quiet) :
    {resume(handoff(c,t,d),P.branch(x,d,_),m) == out : W.Flow}
  returned(c,t,d,s,m)

# In a tentative parse the real void call returns without reaching
# the token read. This case also runs the entire unsplit quotation.
def tentative(+c: P.Cursor) -> P.Cursor:
  P.At{P.address(c),X.base(c),P.position(c),P.limit(c),P.rows(c),True{},P.failed(c),P.retained(c)}

def silent(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat) ->
  {P.run(report(),handoff(tentative(c),t,d),m) ==
   E.run(locals(tentative(c),t,d),P.written(cursor(tentative(c),t))) : W.Flow}:
  match t d:
    case Want{k,b,w} P.Report{p,x,q,text}: {==}

def checked(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {P.run(check(),E.run(snapshot(tentative(c),t,d),X.state(cursor(tentative(c),t))),m) ==
   E.run(locals(tentative(c),t,d),P.written(cursor(tentative(c),t))) : W.Flow}:
  +r = tentative(c)
  +x = cursor(r,t)
  E.sequence(J.prefix(before()),report(),E.run(snapshot(r,t,d),X.state(x)),handoff(r,t,d),
    E.run(locals(r,t,d),P.written(x)),m,ready(r,t,d,m,no),silent(c,t,d,m))

def early(+c: P.Cursor,+t: Test,+d: P.Call,+m: Nat,no: differs(t)) ->
  {P.run(T.expect_code(),P.begin(inputs(tentative(c),t,d)),m) ==
   result(tentative(c),t,d,P.written(cursor(tentative(c),t))) : W.Flow}:
  +r = tentative(c)
  +x = cursor(r,t)
  +ls = inputs(r,t,d)
  +s = X.state(x)
  +after = P.written(x)
  +old = locals(r,t,d)
  +out = result(r,t,d,after)
  +jump : W.Flow = W.Jump{0n,W.SetAt{4n,W.Long{P.position(r)},old},after}
  %split() : {P.run(_,P.begin(ls),m) == out : W.Flow}
  %Equal.sym(W.Flow,P.begin(ls),E.run(ls,s),begun(r,t,d)) :
    {P.run(W.Block{body(),T.expect_result()},_,m) == out : W.Flow}
  E.block(body(),T.expect_result(),ls,s,jump,out,m,
    E.sequence(J.prefix(T.expect_save()),W.Block{check(),T.expect_return()},E.run(ls,s),
      E.run(snapshot(r,t,d),s),jump,m,saved(r,t,d,m),
      E.block(check(),T.expect_return(),snapshot(r,t,d),s,E.run(old,after),jump,m,
        checked(c,t,d,m,no),{==},{==})),{==},{==})
