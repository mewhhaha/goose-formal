import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticExpect.bend as X

# parse_accept returns true after parse_next. The comparison uses the
# same checked parse_kind as the reporting path, including a pending >.
def matches(t: X.Test) -> Data:
  {X.mismatch(t) == S.bit(False{}) : S.Value}

def equal(+t: X.Test,yes: matches(t)) -> {X.same(t) == True{} : Bool}:
  %X.twice(X.same(t)) : {_ == True{} : Bool}
  %X.source(t) : {Bool.not(A.bit(_)) == True{} : Bool}
  %Equal.sym(S.Value,X.mismatch(t),S.bit(False{}),yes) : {Bool.not(A.bit(_)) == True{} : Bool}
  {==}

def compared(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: matches(t)) ->
  {P.run(T.expect_compare(),E.run(X.bound(c,t,d),A.state(X.cursor(c,t))),m) ==
   W.Jump{0n,X.tested(c,t,d),A.state(X.cursor(c,t))} : W.Flow}:
  +s = A.state(X.cursor(c,t))
  %equal(t,yes) : {P.run(T.expect_compare(),E.run(X.bound(c,t,d),s),m) ==
     Bool.pick(W.Flow,_,W.Jump{0n,X.tested(c,t,d),s},W.Jump{1n,X.locals(c,t,d),s}) : W.Flow}
  X.compared(c,t,d,m)

# Keep the entire refresh alternative. These pieces use the registers
# allocated for parse_expect, including its extra snapshot in local 7.
def load() -> W.Code:
  J.emit(J.prefix(T.expect_move()),T.expect_load())

def invalid() -> W.Code:
  J.emit(J.prefix(T.expect_invalid()),T.expect_retry())

def update() -> W.Code:
  J.emit(J.prefix(T.expect_limit()),J.emit(J.prefix(load()),W.Block{invalid(),T.expect_hit()}))

def next() -> W.Code:
  J.emit(J.prefix(T.expect_next()),W.Block{W.Block{update(),T.expect_refresh()},T.expect_old()})

def split() ->
  {W.Block{next(),T.expect_yes()} == T.expect_accept() : W.Code}:
  {==}

def cleared(c: P.Cursor,t: X.Test) -> W.State:
  match t:
    case X.Want{k,_,_}: A.state(A.current(c,k))

def locals(+c: P.Cursor,+t: X.Test,d: P.Call) -> W.Locals:
  W.SetAt{8n,W.Long{E.index(c)},W.SetAt{14n,W.Flag{False{}},
    W.SetAt{13n,P.pointer(X.cursor(c,t),37n),W.SetAt{5n,W.Long{P.position(c)},X.tested(c,t,d)}}}}

def result(+c: P.Cursor,+t: X.Test,d: P.Call) -> W.Locals:
  +r = X.cursor(c,t)
  W.SetAt{14n,W.Small{E.token(c)},W.SetAt{9n,P.table(E.at(c)),W.SetAt{13n,P.pointer(r,32n),
    W.SetAt{9n,W.Long{E.index(c)},W.SetAt{13n,P.pointer(r,8n),locals(c,t,d)}}}}}

def success(+c: P.Cursor,t: X.Test,d: P.Call) -> W.Locals:
  W.SetAt{11n,W.Flag{True{}},W.SetAt{6n,W.Long{P.position(c)},result(c,t,d)}}

def advanced(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_next(),E.run(X.tested(c,t,d),A.state(X.cursor(c,t))),m) ==
   E.run(locals(c,t,d),cleared(c,t)) : W.Flow}:
  match t d:
    case X.Want{k,b,w} P.Report{p,x,q,text}: {==}

def bounded(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_limit(),E.run(locals(c,t,d),cleared(c,t)),m) ==
   Bool.pick(W.Flow,E.past(c),W.Jump{0n,locals(c,t,d),cleared(c,t)},E.run(locals(c,t,d),cleared(c,t))) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def loaded(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(load(),E.run(locals(c,t,d),cleared(c,t)),m) ==
   P.bounded(E.at(c),E.run(result(c,t,d),E.updated(c))) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def tested(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_invalid(),E.run(result(c,t,d),E.updated(c)),m) ==
   Bool.pick(W.Flow,E.valid(c),W.Jump{0n,result(c,t,d),E.updated(c)},E.run(result(c,t,d),E.updated(c))) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def within(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,before: {E.past(c) == False{} : Bool}) ->
  {P.run(T.expect_limit(),E.run(locals(c,t,d),cleared(c,t)),m) == E.run(locals(c,t,d),cleared(c,t)) : W.Flow}:
  +ls = locals(c,t,d)
  +s = cleared(c,t)
  %before : {P.run(T.expect_limit(),E.run(ls,s),m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},E.run(ls,s)) : W.Flow}
  bounded(c,t,d,m)

def stored(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,
           no: {P.outside(E.at(c)) == False{} : Bool},yes: {P.inside(E.at(c)) == True{} : Bool}) ->
  {P.run(load(),E.run(locals(c,t,d),cleared(c,t)),m) == E.run(result(c,t,d),E.updated(c)) : W.Flow}:
  +start = E.run(locals(c,t,d),cleared(c,t))
  +seen = E.run(result(c,t,d),E.updated(c))
  %yes : {P.run(load(),start,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
  %no : {P.run(load(),start,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
  loaded(c,t,d,m)

def fresh(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,good: {E.valid(c) == True{} : Bool}) ->
  {P.run(T.expect_invalid(),E.run(result(c,t,d),E.updated(c)),m) == W.Jump{0n,result(c,t,d),E.updated(c)} : W.Flow}:
  +seen = E.run(result(c,t,d),E.updated(c))
  %good : {P.run(T.expect_invalid(),seen,m) == Bool.pick(W.Flow,_,W.Jump{0n,result(c,t,d),E.updated(c)},seen) : W.Flow}
  tested(c,t,d,m)

def checked(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,ok: E.fast(c)) ->
  {P.run(update(),E.run(locals(c,t,d),cleared(c,t)),m) == W.Jump{1n,result(c,t,d),E.updated(c)} : W.Flow}:
  (before,no,yes,good) = ok
  +start = E.run(locals(c,t,d),cleared(c,t))
  +ls = result(c,t,d)
  +s = E.updated(c)
  +seen = E.run(ls,s)
  +hit : W.Flow = W.Jump{0n,ls,s}
  +end : W.Flow = W.Jump{1n,ls,s}
  +tail : W.Code = W.Block{invalid(),T.expect_hit()}
  E.sequence(J.prefix(T.expect_limit()),J.emit(J.prefix(load()),tail),start,start,end,m,within(c,t,d,m,before),
    E.sequence(J.prefix(load()),tail,start,seen,end,m,stored(c,t,d,m,no,yes),
      E.block(invalid(),T.expect_hit(),ls,s,hit,end,m,
        E.sequence(J.prefix(T.expect_invalid()),T.expect_retry(),seen,hit,hit,m,fresh(c,t,d,m,good),{==}),{==},{==})))

def returned(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,ok: E.fast(c)) ->
  {P.run(next(),E.run(X.tested(c,t,d),A.state(X.cursor(c,t))),m) ==
   W.Jump{0n,W.SetAt{6n,W.Long{P.position(c)},result(c,t,d)},E.updated(c)} : W.Flow}:
  +start = E.run(X.tested(c,t,d),A.state(X.cursor(c,t)))
  +ls = locals(c,t,d)
  +s = cleared(c,t)
  +out = result(c,t,d)
  +st = E.updated(c)
  +end : W.Flow = W.Jump{0n,W.SetAt{6n,W.Long{P.position(c)},out},st}
  +hit : W.Flow = W.Jump{0n,out,st}
  +choice : W.Code = W.Block{update(),T.expect_refresh()}
  E.sequence(J.prefix(T.expect_next()),W.Block{choice,T.expect_old()},start,E.run(ls,s),end,m,advanced(c,t,d,m),
    E.block(choice,T.expect_old(),ls,s,hit,end,m,
      E.block(update(),T.expect_refresh(),ls,s,W.Jump{1n,out,st},hit,m,checked(c,t,d,m,ok),{==},{==}),{==},{==}))

def taken(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,ok: E.fast(c)) ->
  {P.run(T.expect_accept(),E.run(X.tested(c,t,d),A.state(X.cursor(c,t))),m) ==
   W.Jump{0n,success(c,t,d),E.updated(c)} : W.Flow}:
  +ls = X.tested(c,t,d)
  +s = A.state(X.cursor(c,t))
  +hit : W.Flow = W.Jump{0n,W.SetAt{6n,W.Long{P.position(c)},result(c,t,d)},E.updated(c)}
  +out : W.Flow = W.Jump{0n,success(c,t,d),E.updated(c)}
  %split() : {P.run(_,E.run(ls,s),m) == out : W.Flow}
  E.block(next(),T.expect_yes(),ls,s,hit,out,m,returned(c,t,d,m,ok),{==},{==})

# The true flag exits the guard before the diagnostic call.
def guard(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: matches(t),ok: E.fast(c)) ->
  {P.run(X.check(),E.run(X.snapshot(c,t,d),A.state(X.cursor(c,t))),m) ==
   W.Jump{0n,success(c,t,d),E.updated(c)} : W.Flow}:
  +s = A.state(X.cursor(c,t))
  +ls = X.bound(c,t,d)
  +start = E.run(X.snapshot(c,t,d),s)
  +hit : W.Flow = W.Jump{0n,success(c,t,d),E.updated(c)}
  +enter : W.Flow = W.Jump{0n,X.tested(c,t,d),s}
  E.sequence(J.prefix(X.before()),X.report(),start,hit,hit,m,
    E.sequence(J.prefix(T.expect_bind()),W.Block{X.choice(),T.expect_arguments()},start,E.run(ls,s),hit,m,
      X.bound_args(c,t,d,m),
      E.block(X.choice(),T.expect_arguments(),ls,s,hit,hit,m,
        E.block(T.expect_compare(),T.expect_accept(),ls,s,enter,hit,m,
          compared(c,t,d,m,yes),{==},taken(c,t,d,m,ok)),{==},{==})),{==})

# parse_expect uses its own snapshot even though parse_accept dropped
# the identical return value from parse_next.
def finish(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_return(),E.run(success(c,t,d),E.updated(c)),m) ==
   W.Jump{0n,W.SetAt{4n,W.Long{P.position(c)},success(c,t,d)},E.updated(c)} : W.Flow}:
  {==}

def accepted(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: matches(t),ok: E.fast(c)) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) ==
   W.Run{W.SetAt{4n,W.Long{P.position(c)},success(c,t,d)},W.Push{W.Long{P.position(c)},W.EmptyStack{}},E.updated(c)} : W.Flow}:
  +s = A.state(X.cursor(c,t))
  +ls = X.inputs(c,t,d)
  +out : W.Locals = W.SetAt{4n,W.Long{P.position(c)},success(c,t,d)}
  +st = E.updated(c)
  +jump : W.Flow = W.Jump{0n,out,st}
  +end : W.Flow = W.Run{out,W.Push{W.Long{P.position(c)},W.EmptyStack{}},st}
  %X.split() : {P.run(_,P.begin(ls),m) == end : W.Flow}
  %Equal.sym(W.Flow,P.begin(ls),E.run(ls,s),X.begun(c,t,d)) :
    {P.run(W.Block{X.body(),T.expect_result()},_,m) == end : W.Flow}
  E.block(X.body(),T.expect_result(),ls,s,jump,end,m,
    E.sequence(J.prefix(T.expect_save()),W.Block{X.check(),T.expect_return()},E.run(ls,s),
      E.run(X.snapshot(c,t,d),s),jump,m,X.saved(c,t,d,m),
      E.block(X.check(),T.expect_return(),X.snapshot(c,t,d),s,
        W.Jump{0n,success(c,t,d),st},jump,m,guard(c,t,d,m,yes,ok),{==},finish(c,t,d,m))),{==},{==})
