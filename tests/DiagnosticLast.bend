import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticRefresh.bend as R

# The old token is readable but its successor would hit the signed
# limit. When the current byte is T_INVALID, the loop uses this
# same successor comparison and exits without loading another row.
def token(+c: P.Cursor) -> Nat:
  S.cell(S.row_at(P.rows(c),P.position(c)),7n)

def valid(c: P.Cursor) -> Bool:
  Nat.is_ne(token(c),255n)

def last(+c: P.Cursor) -> Type:
  {E.past(c) == True{} : Bool} &
  {R.expired(c) == False{} : Bool} &
  {P.outside(c) == False{} : Bool} &
  {P.inside(c) == True{} : Bool}

# A second complete quotation keeps the two loop exit tests and
# encodes the unexecuted tails verbatim. Reaching either tail traps.
def gate() -> W.Code:
  J.emit(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_current()),T.angle_loop()))

def body() -> W.Code:
  J.emit(J.prefix(T.angle_snap()),W.Block{gate(),T.angle_publish()})

def skip() -> W.Code:
  J.emit(J.prefix(T.angle_limit()),T.angle_unused())

def next() -> W.Code:
  J.emit(J.prefix(T.angle_next()),W.Block{W.Block{skip(),W.Block{body(),W.End{}}},T.angle_return()})

def choice() -> W.Code:
  W.Block{T.angle_compare(),W.Block{next(),T.angle_yes()}}

def prefix() -> W.Code:
  J.emit(J.prefix(T.angle_bind()),W.Block{choice(),T.angle_decision()})

def split() ->
  {W.Block{W.Block{prefix(),E.report()},W.End{}} == T.angle_idle() : W.Code}:
  {==}

def loaded(+c: P.Cursor,h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{11n,W.Long{S.rows(P.rows(c))},W.SetAt{5n,W.RowBase{A.base(c),32n,P.columns(),P.rows(c)},
    W.SetAt{4n,W.Small{token(c)},R.snapshot(c,h,a)}}}

def locals(+c: P.Cursor,+h: E.Match,a: E.Args) -> W.Locals:
  +t = E.original(c,h)
  W.SetAt{3n,P.pointer(t,32n),W.SetAt{10n,W.Long{P.position(c)},W.SetAt{5n,P.pointer(t,8n),loaded(c,h,a)}}}

def state(+c: P.Cursor) -> W.State:
  A.state(A.current(c,token(c)))

def current(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_current(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) ==
   P.bounded(c,E.run(loaded(c,h,a),E.cleared(c,h))) : W.Flow}:
  {==}

def tested(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_loop(),E.run(loaded(c,h,a),E.cleared(c,h)),m) ==
   Bool.pick(W.Flow,valid(c),E.run(loaded(c,h,a),E.cleared(c,h)),
     Bool.pick(W.Flow,E.past(c),E.run(loaded(c,h,a),E.cleared(c,h)),W.Trap{})) : W.Flow}:
  match a:
    case E.From{owner,p,q}: {==}

def same(+x: Bool,+f: W.Flow) ->
  {Bool.pick(W.Flow,x,f,f) == f : W.Flow}:
  match x:
    case True{}: {==}
    case False{}: {==}

def exited(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,past: {E.past(c) == True{} : Bool}) ->
  {P.run(T.angle_loop(),E.run(loaded(c,h,a),E.cleared(c,h)),m) ==
   E.run(loaded(c,h,a),E.cleared(c,h)) : W.Flow}:
  +out = E.run(loaded(c,h,a),E.cleared(c,h))
  Equal.trans(W.Flow,P.run(T.angle_loop(),out,m),Bool.pick(W.Flow,valid(c),out,out),out,
    %past : {P.run(T.angle_loop(),out,m) ==
             Bool.pick(W.Flow,valid(c),out,Bool.pick(W.Flow,_,out,W.Trap{})) : W.Flow}
    tested(c,h,a,m),same(valid(c),out))

def published(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_publish(),E.run(loaded(c,h,a),E.cleared(c,h)),m) ==
   E.run(locals(c,h,a),state(c)) : W.Flow}:
  {==}

def entered(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,before: {R.expired(c) == False{} : Bool}) ->
  {P.run(T.angle_eof(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) ==
   E.run(R.snapshot(c,h,a),E.cleared(c,h)) : W.Flow}:
  +ls = R.snapshot(c,h,a)
  +s = E.cleared(c,h)
  %before : {P.run(T.angle_eof(),E.run(ls,s),m) ==
             Bool.pick(W.Flow,_,W.Jump{0n,ls,s},E.run(ls,s)) : W.Flow}
  R.tested(c,h,a,m)

def read(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,no: {P.outside(c) == False{} : Bool},
         yes: {P.inside(c) == True{} : Bool}) ->
  {P.run(T.angle_current(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) ==
   E.run(loaded(c,h,a),E.cleared(c,h)) : W.Flow}:
  +before = E.run(R.snapshot(c,h,a),E.cleared(c,h))
  +seen = E.run(loaded(c,h,a),E.cleared(c,h))
  %yes : {P.run(T.angle_current(),before,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
  %no : {P.run(T.angle_current(),before,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(c),seen,W.Trap{})) : W.Flow}
  current(c,h,a,m)

def visited(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,
            before: {R.expired(c) == False{} : Bool},no: {P.outside(c) == False{} : Bool},
            yes: {P.inside(c) == True{} : Bool},past: {E.past(c) == True{} : Bool}) ->
  {P.run(gate(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) ==
   E.run(loaded(c,h,a),E.cleared(c,h)) : W.Flow}:
  +start = E.run(R.snapshot(c,h,a),E.cleared(c,h))
  +out = E.run(loaded(c,h,a),E.cleared(c,h))
  E.sequence(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_current()),T.angle_loop()),
    start,start,out,m,entered(c,h,a,m,before),
    E.sequence(J.prefix(T.angle_current()),T.angle_loop(),start,out,out,m,read(c,h,a,m,no,yes),
      exited(c,h,a,m,past)))

def refreshed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,
              before: {R.expired(c) == False{} : Bool},no: {P.outside(c) == False{} : Bool},
              yes: {P.inside(c) == True{} : Bool},past: {E.past(c) == True{} : Bool}) ->
  {P.run(W.Block{body(),W.End{}},E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   E.run(locals(c,h,a),state(c)) : W.Flow}:
  +start = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +ls = R.snapshot(c,h,a)
  +out = E.run(locals(c,h,a),state(c))
  E.block(body(),W.End{},start,s,out,out,m,
    E.sequence(J.prefix(T.angle_snap()),W.Block{gate(),T.angle_publish()},E.run(start,s),E.run(ls,s),out,m,
      R.saved(c,h,a,m),E.block(gate(),T.angle_publish(),ls,s,E.run(loaded(c,h,a),s),out,m,
        visited(c,h,a,m,before,no,yes,past),{==},published(c,h,a,m))),{==},{==})

def returned(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: last(c)) ->
  {P.run(next(),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) ==
   W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},locals(c,h,a)},state(c)} : W.Flow}:
  (+past,before,no,yes) = ok
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +out = locals(c,h,a)
  +st = state(c)
  +end : W.Flow = W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},out},st}
  +hit = E.run(out,st)
  +jump : W.Flow = W.Jump{0n,ls,s}
  +refresh : W.Code = W.Block{body(),W.End{}}
  +choice : W.Code = W.Block{skip(),refresh}
  E.sequence(J.prefix(T.angle_next()),W.Block{choice,T.angle_return()},start,E.run(ls,s),end,m,E.advanced(c,h,a,m),
    E.block(choice,T.angle_return(),ls,s,hit,end,m,
      E.block(skip(),refresh,ls,s,jump,hit,m,
        E.sequence(J.prefix(T.angle_limit()),T.angle_unused(),E.run(ls,s),jump,jump,m,R.limit(c,h,a,m,past),{==}),
        {==},refreshed(c,h,a,m,before,no,yes,past)),{==},{==}))

def taken(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: last(c)) ->
  {P.run(prefix(),E.begin(c,h,a),m) == W.Jump{1n,E.success(c,locals(c,h,a)),state(c)} : W.Flow}:
  +ls = E.bound(c,h,a)
  +s = A.state(E.original(c,h))
  +out = E.success(c,locals(c,h,a))
  +st = state(c)
  +end : W.Flow = W.Jump{1n,out,st}
  +hit : W.Flow = W.Jump{0n,out,st}
  +matched = E.tested(c,h,a)
  E.sequence(J.prefix(T.angle_bind()),W.Block{choice(),T.angle_decision()},E.begin(c,h,a),E.run(ls,s),end,m,
    E.opened(c,h,a,m),
    E.block(choice(),T.angle_decision(),ls,s,hit,end,m,
      E.block(T.angle_compare(),W.Block{next(),T.angle_yes()},ls,s,W.Jump{0n,matched,s},hit,m,
        E.compared(c,h,a,m),{==},
        E.block(next(),T.angle_yes(),matched,s,W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},locals(c,h,a)},st},
          hit,m,returned(c,h,a,m,ok),{==},{==})),{==},{==}))

def accepted(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: last(c)) ->
  E.matches(h) &
  {P.run(T.angle_idle(),E.begin(c,h,a),m) == E.run(E.success(c,locals(c,h,a)),state(c)) : W.Flow}:
  +ls = A.inputs(E.original(c,h),E.program(a),E.image(a))
  +s = A.state(E.original(c,h))
  +out = E.success(c,locals(c,h,a))
  +st = state(c)
  %split() : E.matches(h) & {P.run(_,E.begin(c,h,a),m) == E.run(out,st) : W.Flow}
  (E.source(h),
    E.block(W.Block{prefix(),E.report()},W.End{},ls,s,W.Jump{0n,out,st},E.run(out,st),m,
      E.block(prefix(),E.report(),ls,s,W.Jump{1n,out,st},W.Jump{0n,out,st},m,
        taken(c,h,a,m,ok),{==},{==}),{==},{==}))
