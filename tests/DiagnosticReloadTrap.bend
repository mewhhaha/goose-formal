import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticRetry.bend as R

# The signed cursor end allows one more row than the slice provides.
# Count successful backedges before the failing iteration.
def short(n: Nat,+c: P.Cursor,+i: Nat) -> Type:
  match n:
    case 0n:
      {R.valid(c,i) == False{} : Bool} & {R.past(c,i) == False{} : Bool} &
      {P.outside(R.at(c,R.next(i))) == True{} : Bool}
    case 1n+k:
      {R.valid(c,i) == False{} : Bool} & {R.past(c,i) == False{} : Bool} &
      {P.outside(R.at(c,R.next(i))) == False{} : Bool} & {P.inside(R.at(c,R.next(i))) == True{} : Bool} &
      short(k,c,R.next(i))

def bad(+c: P.Cursor,n: Nat) -> Type:
  {E.past(c) == False{} : Bool} & {P.outside(E.at(c)) == False{} : Bool} &
  {P.inside(E.at(c)) == True{} : Bool} & {E.valid(c) == False{} : Bool} &
  short(n,c,E.index(c))

def failed(+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,
           ready: R.live(c,h,a,i,ls),ok: short(0n,c,i)) ->
  {P.run(R.turn(0n),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  ((+p,_,_,_,limit,length),+pos,k) = ready
  (invalid,more,outside) = ok
  +s = E.updated(c)
  +start = E.run(ls,s)
  +hit : W.Flow = W.Jump{1n,ls,s}
  +advanced = E.run(W.SetAt{12n,W.Long{R.next(i)},ls},s)
  E.sequence(J.prefix(T.angle_valid()),R.bound(0n),start,start,W.Trap{},m,
    %invalid : {P.run(T.angle_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
    R.tested(c,i,ls,m,k),
    E.sequence(J.prefix(T.angle_bound()),R.take(0n),start,start,W.Trap{},m,
      %more : {P.run(T.angle_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
      R.compared(c,a,i,ls,m,pos,p,limit),
      E.sequence(J.prefix(T.angle_step()),J.emit(J.prefix(T.angle_read()),R.resume(0n)),start,W.Trap{},W.Trap{},m,
        %outside : {P.run(T.angle_step(),start,m) == Bool.pick(W.Flow,_,W.Trap{},advanced) : W.Flow}
        R.checked(c,a,i,ls,m,pos,p,length),{==})))

def running(+c: P.Cursor,+ls: W.Locals,+m: Nat,+n: Nat,
            step: {P.run(R.turn(n),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}) ->
  {P.run(W.unroll(1n+n,T.angle_turn()),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  %R.edge(n) : {P.run(_,E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}
  step

def walk(+n: Nat,+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,
         +ready: R.live(c,h,a,i,ls),ok: short(n,c,i)) ->
  {P.run(W.unroll(1n+n,T.angle_turn()),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  match n:
    case 0n: running(c,ls,m,0n,failed(c,h,a,i,ls,m,ready,ok))
    case 1n+k:
      (invalid,more,no,yes,rest) = ok
      running(c,ls,m,1n+k,R.continued(c,h,a,i,ls,m,1n+k,W.Trap{},ready,
        invalid,more,no,yes,walk(k,c,h,a,R.next(i),R.move(c,R.next(i),ls),m,R.moved(c,h,a,i,ls,ready),rest)))

def visited(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,
            before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
            yes: {P.inside(E.at(c)) == True{} : Bool},ok: short(n,c,E.index(c))) ->
  {P.run(R.gate(n),E.run(R.snapshot(c,h,a),E.updated(c)),m) == W.Trap{} : W.Flow}:
  +s = E.updated(c)
  +start = E.run(R.snapshot(c,h,a),s)
  +ls = R.loaded(c,h,a)
  +seen = E.run(ls,s)
  +code = W.unroll(1n+n,T.angle_turn())
  E.sequence(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_reload()),R.loop(n)),start,start,W.Trap{},m,
    %before : {P.run(T.angle_eof(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,R.snapshot(c,h,a),s},start) : W.Flow}
    R.compared_index(c,h,a,m),
    E.sequence(J.prefix(T.angle_reload()),R.loop(n),start,seen,W.Trap{},m,
      %yes : {P.run(T.angle_reload(),start,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
      %no : {P.run(T.angle_reload(),start,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
      R.reloaded(c,h,a,m),
      E.block(W.Block{code,W.End{}},W.End{},ls,s,W.Trap{},W.Trap{},m,
        E.block(code,W.End{},ls,s,W.Trap{},W.Trap{},m,
          walk(n,c,h,a,E.index(c),ls,m,R.ready(c,h,a),ok),{==},{==}),{==},{==})))

def stopped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,
            before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
            yes: {P.inside(E.at(c)) == True{} : Bool},ok: short(n,c,E.index(c))) ->
  {P.run(R.refresh(n),E.run(E.result(c,h,a),E.updated(c)),m) == W.Trap{} : W.Flow}:
  +s = E.updated(c)
  +start = R.alias(c,h,a)
  +ls = R.snapshot(c,h,a)
  E.sequence(J.prefix(T.angle_alias()),W.Block{R.body(n),W.End{}},E.run(E.result(c,h,a),s),E.run(start,s),W.Trap{},m,{==},
    E.block(R.body(n),W.End{},start,s,W.Trap{},W.Trap{},m,
      E.sequence(J.prefix(T.angle_resnap()),W.Block{R.gate(n),T.angle_save()},E.run(start,s),E.run(ls,s),W.Trap{},m,
        R.started(c,h,a,m),
        E.block(R.gate(n),T.angle_save(),ls,s,W.Trap{},W.Trap{},m,
          visited(c,h,a,m,n,before,no,yes,ok),{==},{==})),{==},{==}))

def advanced(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: bad(c,n)) ->
  {P.run(R.update(n),E.run(E.locals(c,h,a),E.cleared(c,h)),m) == W.Trap{} : W.Flow}:
  (+before,+no,+yes,invalid,more) = ok
  +start = E.run(E.locals(c,h,a),E.cleared(c,h))
  +ls = E.result(c,h,a)
  +s = E.updated(c)
  +seen = E.run(ls,s)
  +tail : W.Code = W.Block{R.invalid(n),T.angle_hit()}
  E.sequence(J.prefix(T.angle_limit()),J.emit(J.prefix(E.load()),tail),start,start,W.Trap{},m,
    E.within(c,h,a,m,before),
    E.sequence(J.prefix(E.load()),tail,start,seen,W.Trap{},m,E.stored(c,h,a,m,no,yes),
      E.block(R.invalid(n),T.angle_hit(),ls,s,W.Trap{},W.Trap{},m,
        E.sequence(J.prefix(T.angle_invalid()),R.refresh(n),seen,seen,W.Trap{},m,
          %invalid : {P.run(T.angle_invalid(),seen,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},seen) : W.Flow}
          E.tested_byte(c,h,a,m),stopped(c,h,a,m,n,before,no,yes,more)),{==},{==})))

def consumed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: bad(c,n)) ->
  {P.run(R.consume(n),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) == W.Trap{} : W.Flow}:
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +cases : W.Code = W.Block{R.update(n),R.fallback(n)}
  E.sequence(J.prefix(T.angle_next()),W.Block{cases,T.angle_return()},start,E.run(ls,s),W.Trap{},m,E.advanced(c,h,a,m),
    E.block(cases,T.angle_return(),ls,s,W.Trap{},W.Trap{},m,
      E.block(R.update(n),R.fallback(n),ls,s,W.Trap{},W.Trap{},m,
        advanced(c,h,a,m,n,ok),{==},{==}),{==},{==}))

def reached(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: bad(c,n)) ->
  {P.run(R.prefix(n),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = E.bound(c,h,a)
  +s = A.state(E.original(c,h))
  +matched = E.tested(c,h,a)
  E.sequence(J.prefix(T.angle_bind()),W.Block{R.choice(n),T.angle_decision()},E.begin(c,h,a),E.run(ls,s),W.Trap{},m,
    E.opened(c,h,a,m),
    E.block(R.choice(n),T.angle_decision(),ls,s,W.Trap{},W.Trap{},m,
      E.block(T.angle_compare(),W.Block{R.consume(n),T.angle_yes()},ls,s,W.Jump{0n,matched,s},W.Trap{},m,
        E.compared(c,h,a,m),{==},
        E.block(R.consume(n),T.angle_yes(),matched,s,W.Trap{},W.Trap{},m,
          consumed(c,h,a,m,n,ok),{==},{==})),{==},{==}))

def trapped(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: bad(c,n)) ->
  E.matches(h) & {P.run(W.budgeted(T.angle_code(),1n+n,0n,[]),E.begin(c,h,a),m) == W.Trap{} : W.Flow}:
  +ls = A.inputs(E.original(c,h),E.program(a),E.image(a))
  +s = A.state(E.original(c,h))
  %R.split(n) : E.matches(h) & {P.run(_,E.begin(c,h,a),m) == W.Trap{} : W.Flow}
  (E.source(h),
    E.block(W.Block{R.prefix(n),E.report()},W.End{},ls,s,W.Trap{},W.Trap{},m,
      E.block(R.prefix(n),E.report(),ls,s,W.Trap{},W.Trap{},m,
        reached(c,h,a,m,n,ok),{==},{==}),{==},{==}))
