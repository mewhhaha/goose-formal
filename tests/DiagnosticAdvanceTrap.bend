import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E

# The signed test permits advancing, but the resulting unsigned
# position is outside the physical cursor slice.
def bad(+c: P.Cursor) -> Type:
  {E.past(c) == False{} : Bool} & {P.outside(E.at(c)) == True{} : Bool}

def locals(+c: P.Cursor,+h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{11n,W.Long{E.index(c)},W.SetAt{4n,P.pointer(E.original(c,h),8n),E.locals(c,h,a)}}

def state(c: P.Cursor,h: E.Match) -> W.State:
  A.state(A.current(E.at(c),E.kind(h)))

# A trap itself carries no state. Check the two stores at the last
# successful instruction boundary, before the attempted cache update.
def moved(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_move(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   E.run(locals(c,h,a),state(c,h)) : W.Flow}:
  {==}

def tested(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_load(),E.run(locals(c,h,a),state(c,h)),m) ==
   P.bounded(E.at(c),E.run(E.result(c,h,a),E.updated(c))) : W.Flow}:
  {==}

def failed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,short: {P.outside(E.at(c)) == True{} : Bool}) ->
  {P.run(T.angle_load(),E.run(locals(c,h,a),state(c,h)),m) == W.Trap{} : W.Flow}:
  +seen = E.run(E.result(c,h,a),E.updated(c))
  %short : {P.run(T.angle_load(),E.run(locals(c,h,a),state(c,h)),m) ==
    Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
  tested(c,h,a,m)

def update(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(E.update(),E.run(E.locals(c,h,a),E.cleared(c,h)),m) == W.Trap{} : W.Flow}:
  (before,short) = ok
  +start = E.run(E.locals(c,h,a),E.cleared(c,h))
  +step = E.run(locals(c,h,a),state(c,h))
  +tail : W.Code = W.Block{E.invalid(),T.angle_hit()}
  E.sequence(J.prefix(T.angle_limit()),J.emit(J.prefix(E.load()),tail),start,start,W.Trap{},m,
    E.within(c,h,a,m,before),
    E.sequence(J.prefix(E.load()),tail,start,W.Trap{},W.Trap{},m,
      E.sequence(J.prefix(T.angle_move()),T.angle_load(),start,step,W.Trap{},m,
        moved(c,h,a,m),failed(c,h,a,m,short)),{==}))

def next(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(E.next(),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) == W.Trap{} : W.Flow}:
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +choice : W.Code = W.Block{E.update(),T.angle_refresh()}
  E.sequence(J.prefix(T.angle_next()),W.Block{choice,T.angle_return()},start,E.run(ls,s),W.Trap{},m,
    E.advanced(c,h,a,m),
    E.block(choice,T.angle_return(),ls,s,W.Trap{},W.Trap{},m,
      E.block(E.update(),T.angle_refresh(),ls,s,W.Trap{},W.Trap{},m,update(c,h,a,m,ok),{==},{==}),{==},{==}))

def taken(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(T.angle_accept(),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) == W.Trap{} : W.Flow}:
  %E.split() : {P.run(_,E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) == W.Trap{} : W.Flow}
  E.block(E.next(),T.angle_yes(),E.tested(c,h,a),A.state(E.original(c,h)),
    W.Trap{},W.Trap{},m,next(c,h,a,m,ok),{==},{==})

def prefix(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  {P.run(E.prefix(),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = E.bound(c,h,a)
  +s = A.state(E.original(c,h))
  E.sequence(J.prefix(T.angle_bind()),W.Block{E.choice(),T.angle_decision()},E.begin(c,h,a),E.run(ls,s),
    W.Trap{},m,E.opened(c,h,a,m),
    E.block(E.choice(),T.angle_decision(),ls,s,W.Trap{},W.Trap{},m,
      E.block(T.angle_compare(),T.angle_accept(),ls,s,W.Jump{0n,E.tested(c,h,a),s},W.Trap{},m,
        E.compared(c,h,a,m),{==},taken(c,h,a,m,ok)),{==},{==}))

def trapped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,ok: bad(c)) ->
  E.matches(h) & {P.run(T.angle_code(),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = A.inputs(E.original(c,h),E.program(a),E.image(a))
  +s = A.state(E.original(c,h))
  %A.split() : E.matches(h) & {P.run(_,E.begin(c,h,a),m) == W.Trap{} : W.Flow}
  (E.source(h),
    E.block(W.Block{E.prefix(),E.report()},W.End{},ls,s,W.Trap{},W.Trap{},m,
      E.block(E.prefix(),E.report(),ls,s,W.Trap{},W.Trap{},m,prefix(c,h,a,m,ok),{==},{==}),{==},{==}))
