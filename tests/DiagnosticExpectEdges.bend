import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticAdvanceTrap.bend as F
import ./DiagnosticRetry.bend as R
import ./DiagnosticExpect.bend as X
import ./DiagnosticMatch.bend as M

# The block k contains both refresh alternatives. Give the same caller
# to every case, with a split theorem for each choice of loop budget.
def update(k: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_limit()),J.emit(J.prefix(M.load()),W.Block{k,T.expect_hit()}))

def plain() -> W.Code:
  W.Block{update(M.invalid()),T.expect_refresh()}

def advance(k: W.Code) -> W.Code:
  W.Block{k,W.End{}}

def next(k: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_next()),W.Block{k,T.expect_old()})

def choice(k: W.Code) -> W.Code:
  W.Block{T.expect_compare(),W.Block{next(k),T.expect_yes()}}

def before(k: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_bind()),W.Block{choice(k),T.expect_arguments()})

def check(k: W.Code) -> W.Code:
  J.emit(J.prefix(before(k)),X.report())

def body(k: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_save()),W.Block{check(k),T.expect_return()})

def code(k: W.Code) -> W.Code:
  W.Block{body(k),T.expect_result()}

def split() -> {code(plain()) == T.expect_code() : W.Code}:
  {==}

def start(+c: P.Cursor,+t: X.Test,d: P.Call) -> W.Flow:
  E.run(M.locals(c,t,d),M.cleared(c,t))

# Before entering k, the caller saved c.at in 7 and parse_next saved
# it again in 5. The first return reads 5, the final return reads 7.
def retained(+c: P.Cursor,+ls: W.Locals) -> Type:
  R.value(ls,5n,W.Long{P.position(c)}) & R.value(ls,7n,W.Long{P.position(c)})

def old(c: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{P.position(c)},ls}

def yes(c: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{11n,W.Flag{True{}},old(c,ls)}

def final(+c: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{P.position(c)},yes(c,ls)}

def result(+c: P.Cursor,ls: W.Locals,s: W.State) -> W.Flow:
  W.Run{final(c,ls),W.Push{W.Long{P.position(c)},W.EmptyStack{}},s}

def first(+c: P.Cursor,+ls: W.Locals,+s: W.State,+m: Nat,v: R.value(ls,5n,W.Long{P.position(c)})) ->
  {P.run(T.expect_old(),E.run(ls,s),m) == W.Jump{0n,old(c,ls),s} : W.Flow}:
  %R.back(ls,5n,W.Long{P.position(c)},v) :
    {P.run(C.after(1n,T.expect_old()),W.push(_,ls,W.EmptyStack{},s),m) == W.Jump{0n,old(c,ls),s} : W.Flow}
  {==}

def second(+c: P.Cursor,+ls: W.Locals,+s: W.State,+m: Nat,v: R.value(ls,7n,W.Long{P.position(c)})) ->
  {P.run(T.expect_return(),E.run(yes(c,ls),s),m) == W.Jump{0n,final(c,ls),s} : W.Flow}:
  %R.back(ls,7n,W.Long{P.position(c)},v) :
    {P.run(C.after(1n,T.expect_return()),W.push(_,yes(c,ls),W.EmptyStack{},s),m) ==
     W.Jump{0n,final(c,ls),s} : W.Flow}
  {==}

def returned(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+k: W.Code,+ls: W.Locals,+s: W.State,
             step: {P.run(advance(k),start(c,t,d),m) == E.run(ls,s) : W.Flow},
             v: R.value(ls,5n,W.Long{P.position(c)})) ->
  {P.run(next(k),E.run(X.tested(c,t,d),A.state(X.cursor(c,t))),m) ==
   W.Jump{0n,old(c,ls),s} : W.Flow}:
  +inflow = E.run(X.tested(c,t,d),A.state(X.cursor(c,t)))
  +out : W.Flow = W.Jump{0n,old(c,ls),s}
  E.sequence(J.prefix(T.expect_next()),W.Block{k,T.expect_old()},inflow,start(c,t,d),out,m,M.advanced(c,t,d,m),
    E.sequence(J.prefix(advance(k)),T.expect_old(),start(c,t,d),E.run(ls,s),out,m,step,first(c,ls,s,m,v)))

def skipped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+k: W.Code,+ls: W.Locals,+s: W.State,
            match_kind: M.matches(t),
            step: {P.run(advance(k),start(c,t,d),m) == E.run(ls,s) : W.Flow},
            v: R.value(ls,5n,W.Long{P.position(c)})) ->
  {P.run(check(k),E.run(X.snapshot(c,t,d),A.state(X.cursor(c,t))),m) == W.Jump{0n,yes(c,ls),s} : W.Flow}:
  +initial = A.state(X.cursor(c,t))
  +inputs = E.run(X.snapshot(c,t,d),initial)
  +bound = X.bound(c,t,d)
  +tested = X.tested(c,t,d)
  +hit : W.Flow = W.Jump{0n,yes(c,ls),s}
  E.sequence(J.prefix(before(k)),X.report(),inputs,hit,hit,m,
    E.sequence(J.prefix(T.expect_bind()),W.Block{choice(k),T.expect_arguments()},inputs,E.run(bound,initial),hit,m,
      X.bound_args(c,t,d,m),
      E.block(choice(k),T.expect_arguments(),bound,initial,hit,hit,m,
        E.block(T.expect_compare(),W.Block{next(k),T.expect_yes()},bound,initial,W.Jump{0n,tested,initial},hit,m,
          M.compared(c,t,d,m,match_kind),{==},
          E.block(next(k),T.expect_yes(),tested,initial,W.Jump{0n,old(c,ls),s},hit,m,
            returned(c,t,d,m,k,ls,s,step,v),{==},{==})),{==},{==})),{==})

def completed(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+k: W.Code,+ls: W.Locals,+s: W.State,
              match_kind: M.matches(t),
              step: {P.run(advance(k),start(c,t,d),m) == E.run(ls,s) : W.Flow},kept: retained(c,ls)) ->
  {P.run(code(k),P.begin(X.inputs(c,t,d)),m) == result(c,ls,s) : W.Flow}:
  (v,w) = kept
  +initial = A.state(X.cursor(c,t))
  +inputs = X.inputs(c,t,d)
  +end : W.Flow = W.Jump{0n,final(c,ls),s}
  %Equal.sym(W.Flow,P.begin(inputs),E.run(inputs,initial),X.begun(c,t,d)) :
    {P.run(code(k),_,m) == result(c,ls,s) : W.Flow}
  E.block(body(k),T.expect_result(),inputs,initial,end,result(c,ls,s),m,
    E.sequence(J.prefix(T.expect_save()),W.Block{check(k),T.expect_return()},E.run(inputs,initial),
      E.run(X.snapshot(c,t,d),initial),end,m,X.saved(c,t,d,m),
      E.block(check(k),T.expect_return(),X.snapshot(c,t,d),initial,W.Jump{0n,yes(c,ls),s},end,m,
        skipped(c,t,d,m,k,ls,s,match_kind,step,v),{==},second(c,ls,s,m,w))),{==},{==})

# A failed read cannot reach either return or the diagnostic call.
def stopped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+k: W.Code,match_kind: M.matches(t),
            step: {P.run(advance(k),start(c,t,d),m) == W.Trap{} : W.Flow}) ->
  {P.run(check(k),E.run(X.snapshot(c,t,d),A.state(X.cursor(c,t))),m) == W.Trap{} : W.Flow}:
  +s = A.state(X.cursor(c,t))
  +inputs = E.run(X.snapshot(c,t,d),s)
  +bound = X.bound(c,t,d)
  +tested = X.tested(c,t,d)
  E.sequence(J.prefix(before(k)),X.report(),inputs,W.Trap{},W.Trap{},m,
    E.sequence(J.prefix(T.expect_bind()),W.Block{choice(k),T.expect_arguments()},inputs,E.run(bound,s),W.Trap{},m,
      X.bound_args(c,t,d,m),
      E.block(choice(k),T.expect_arguments(),bound,s,W.Trap{},W.Trap{},m,
        E.block(T.expect_compare(),W.Block{next(k),T.expect_yes()},bound,s,W.Jump{0n,tested,s},W.Trap{},m,
          M.compared(c,t,d,m,match_kind),{==},
          E.block(next(k),T.expect_yes(),tested,s,W.Trap{},W.Trap{},m,
            E.sequence(J.prefix(T.expect_next()),W.Block{k,T.expect_old()},E.run(tested,s),start(c,t,d),W.Trap{},m,
              M.advanced(c,t,d,m),E.sequence(J.prefix(advance(k)),T.expect_old(),start(c,t,d),W.Trap{},W.Trap{},m,
                step,{==})),{==},{==})),{==},{==})),{==})

def trapped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+k: W.Code,match_kind: M.matches(t),
            step: {P.run(advance(k),start(c,t,d),m) == W.Trap{} : W.Flow}) ->
  {P.run(code(k),P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}:
  +s = A.state(X.cursor(c,t))
  +inputs = X.inputs(c,t,d)
  %Equal.sym(W.Flow,P.begin(inputs),E.run(inputs,s),X.begun(c,t,d)) :
    {P.run(code(k),_,m) == W.Trap{} : W.Flow}
  E.block(body(k),T.expect_result(),inputs,s,W.Trap{},W.Trap{},m,
    E.sequence(J.prefix(T.expect_save()),W.Block{check(k),T.expect_return()},E.run(inputs,s),
      E.run(X.snapshot(c,t,d),s),W.Trap{},m,X.saved(c,t,d,m),
      E.block(check(k),T.expect_return(),X.snapshot(c,t,d),s,W.Trap{},W.Trap{},m,
        stopped(c,t,d,m,k,match_kind,step),{==},{==})),{==},{==})

# A bad successor is checked after the cursor update. The split before
# the load pins the two effective writes even though Trap has no state.
def moved(+c: P.Cursor,+t: X.Test,d: P.Call) -> W.Locals:
  W.SetAt{9n,W.Long{E.index(c)},W.SetAt{13n,P.pointer(X.cursor(c,t),8n),M.locals(c,t,d)}}

def state(c: P.Cursor,t: X.Test) -> W.State:
  match t:
    case X.Want{k,_,_}: A.state(A.current(E.at(c),k))

def written(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_move(),start(c,t,d),m) == E.run(moved(c,t,d),state(c,t)) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def tested(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_load(),E.run(moved(c,t,d),state(c,t)),m) ==
   P.bounded(E.at(c),E.run(M.result(c,t,d),E.updated(c))) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def failed(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,short: {P.outside(E.at(c)) == True{} : Bool}) ->
  {P.run(T.expect_load(),E.run(moved(c,t,d),state(c,t)),m) == W.Trap{} : W.Flow}:
  +before = E.run(moved(c,t,d),state(c,t))
  +seen = E.run(M.result(c,t,d),E.updated(c))
  %short : {P.run(T.expect_load(),before,m) ==
    Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
  tested(c,t,d,m)

def failed_update(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,ok: F.bad(c)) ->
  {P.run(update(M.invalid()),start(c,t,d),m) == W.Trap{} : W.Flow}:
  (before,short) = ok
  +inflow = start(c,t,d)
  +copy = E.run(moved(c,t,d),state(c,t))
  +tail : W.Code = W.Block{M.invalid(),T.expect_hit()}
  E.sequence(J.prefix(T.expect_limit()),J.emit(J.prefix(M.load()),tail),inflow,inflow,W.Trap{},m,
    M.within(c,t,d,m,before),
    E.sequence(J.prefix(M.load()),tail,inflow,W.Trap{},W.Trap{},m,
      E.sequence(J.prefix(T.expect_move()),T.expect_load(),inflow,copy,W.Trap{},m,
        written(c,t,d,m),failed(c,t,d,m,short)),{==}))

def denied(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,match_kind: M.matches(t),ok: F.bad(c)) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}:
  +ls = M.locals(c,t,d)
  +s = M.cleared(c,t)
  %split() : {P.run(_,P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}
  trapped(c,t,d,m,plain(),match_kind,
    E.block(plain(),W.End{},ls,s,W.Trap{},W.Trap{},m,
      E.block(update(M.invalid()),T.expect_refresh(),ls,s,W.Trap{},W.Trap{},m,
        failed_update(c,t,d,m,ok),{==},{==}),{==},{==}))
