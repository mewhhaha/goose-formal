import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticRefresh.bend as R
import ./DiagnosticLast.bend as L

# parse_next skipped the successor write. The signed limit still
# admits the old token, but the unsigned row check rejects it.
def bad(+c: P.Cursor) -> Type:
  {E.past(c) == True{} : Bool} & {R.expired(c) == False{} : Bool} &
  {P.outside(c) == True{} : Bool}

def failed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,outside: {P.outside(c) == True{} : Bool}) ->
  {P.run(T.angle_current(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) == W.Trap{} : W.Flow}:
  +start = E.run(R.snapshot(c,h,a),E.cleared(c,h))
  +seen = E.run(L.loaded(c,h,a),E.cleared(c,h))
  %outside : {P.run(T.angle_current(),start,m) ==
              Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(c),seen,W.Trap{})) : W.Flow}
  L.current(c,h,a,m)

def stopped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,before: {R.expired(c) == False{} : Bool},
            outside: {P.outside(c) == True{} : Bool}) ->
  {P.run(L.gate(),E.run(R.snapshot(c,h,a),E.cleared(c,h)),m) == W.Trap{} : W.Flow}:
  +start = E.run(R.snapshot(c,h,a),E.cleared(c,h))
  E.sequence(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_current()),T.angle_loop()),
    start,start,W.Trap{},m,L.entered(c,h,a,m,before),
    E.sequence(J.prefix(T.angle_current()),T.angle_loop(),start,W.Trap{},W.Trap{},m,
      failed(c,h,a,m,outside),{==}))

def refreshed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,before: {R.expired(c) == False{} : Bool},
              outside: {P.outside(c) == True{} : Bool}) ->
  {P.run(W.Block{L.body(),W.End{}},E.run(E.locals(c,h,a),E.cleared(c,h)),m) == W.Trap{} : W.Flow}:
  +start = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +ls = R.snapshot(c,h,a)
  E.block(L.body(),W.End{},start,s,W.Trap{},W.Trap{},m,
    E.sequence(J.prefix(T.angle_snap()),W.Block{L.gate(),T.angle_publish()},E.run(start,s),E.run(ls,s),W.Trap{},m,
      R.saved(c,h,a,m),E.block(L.gate(),T.angle_publish(),ls,s,W.Trap{},W.Trap{},m,
        stopped(c,h,a,m,before,outside),{==},{==})),{==},{==})

def consumed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(L.next(),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) == W.Trap{} : W.Flow}:
  (past,before,outside) = ok
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +jump : W.Flow = W.Jump{0n,ls,s}
  +refresh : W.Code = W.Block{L.body(),W.End{}}
  +cases : W.Code = W.Block{L.skip(),refresh}
  E.sequence(J.prefix(T.angle_next()),W.Block{cases,T.angle_return()},start,E.run(ls,s),W.Trap{},m,
    E.advanced(c,h,a,m),
    E.block(cases,T.angle_return(),ls,s,W.Trap{},W.Trap{},m,
      E.block(L.skip(),refresh,ls,s,jump,W.Trap{},m,
        E.sequence(J.prefix(T.angle_limit()),T.angle_unused(),E.run(ls,s),jump,jump,m,R.limit(c,h,a,m,past),{==}),
        {==},refreshed(c,h,a,m,before,outside)),{==},{==}))

def reached(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(L.prefix(),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = E.bound(c,h,a)
  +s = A.state(E.original(c,h))
  +matched = E.tested(c,h,a)
  E.sequence(J.prefix(T.angle_bind()),W.Block{L.choice(),T.angle_decision()},E.begin(c,h,a),E.run(ls,s),W.Trap{},m,
    E.opened(c,h,a,m),
    E.block(L.choice(),T.angle_decision(),ls,s,W.Trap{},W.Trap{},m,
      E.block(T.angle_compare(),W.Block{L.next(),T.angle_yes()},ls,s,W.Jump{0n,matched,s},W.Trap{},m,
        E.compared(c,h,a,m),{==},
        E.block(L.next(),T.angle_yes(),matched,s,W.Trap{},W.Trap{},m,
          consumed(c,h,a,m,ok),{==},{==})),{==},{==}))

def trapped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  E.matches(h) & {P.run(T.angle_idle(),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = A.inputs(E.original(c,h),E.program(a),E.image(a))
  +s = A.state(E.original(c,h))
  %L.split() : E.matches(h) & {P.run(_,E.begin(c,h,a),m) == W.Trap{} : W.Flow}
  (E.source(h),
    E.block(W.Block{L.prefix(),E.report()},W.End{},ls,s,W.Trap{},W.Trap{},m,
      E.block(L.prefix(),E.report(),ls,s,W.Trap{},W.Trap{},m,
        reached(c,h,a,m,ok),{==},{==}),{==},{==}))
