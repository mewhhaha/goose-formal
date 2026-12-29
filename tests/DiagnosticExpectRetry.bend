import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./SelectedFlow.bend as F
import ./DiagnosticRetry.bend as R
import ./DiagnosticExpect.bend as X
import ./DiagnosticMatch.bend as M
import ./DiagnosticExpectEdges.bend as B

# Reuse the same row conditions and logical scan as parse_angle_end.
# This copy of parse_refresh uses different local numbers. Both old
# indices (parse_next in 5, parse_expect in 7) must survive every step.
def fixed(+c: P.Cursor,h: X.Test,a: P.Call,+ls: W.Locals) -> Data:
  +Sigma<R.value(ls,0n,P.program(a)), _ =>
    +Sigma<R.value(ls,13n,P.pointer(X.cursor(c,h),0n)), _ =>
      +Sigma<R.value(ls,15n,R.base(c)), _ =>
        +Sigma<R.value(ls,5n,W.Long{P.position(c)}), _ =>
          +Sigma<R.value(ls,7n,W.Long{P.position(c)}), _ =>
            +Sigma<R.value(ls,8n,W.Long{P.limit(c)}), _ =>
              R.value(ls,9n,W.Long{S.rows(P.rows(c))})>>>>>>

def live(+c: P.Cursor,h: X.Test,a: P.Call,+i: Nat,+ls: W.Locals) -> Data:
  +Sigma<fixed(c,h,a,ls), _ =>
    +Sigma<R.value(ls,10n,W.Long{i}), _ => R.value(ls,14n,W.Small{R.byte(c,i)})>>

def move(c: P.Cursor,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Small{R.byte(c,i)},W.SetAt{10n,W.Long{i},ls}}

def trail(n: Nat,+c: P.Cursor,+i: Nat,ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+k: trail(k,c,R.next(i),move(c,R.next(i),ls))

def moved(+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,ok: live(c,h,a,i,ls)) ->
  live(c,h,a,R.next(i),move(c,R.next(i),ls)):
  (stable,_,_) = ok
  (stable,{==},{==})

def kept(+n: Nat,+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,ok: live(c,h,a,i,ls)) ->
  live(c,h,a,R.last(n,i),trail(n,c,i,ls)):
  match n:
    case 0n: ok
    case 1n+k:
      kept(k,c,h,a,R.next(i),move(c,R.next(i),ls),moved(c,h,a,i,ls,ok))

def tested(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,14n,W.Small{R.byte(c,i)})) ->
  {P.run(T.expect_valid(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,R.valid(c,i),W.Jump{1n,ls,E.updated(c)},E.run(ls,E.updated(c))) : W.Flow}:
  +s = E.updated(c)
  %R.back(ls,14n,W.Small{R.byte(c,i)},v) :
    {P.run(C.after(1n,T.expect_valid()),W.push(_,ls,W.EmptyStack{},s),m) ==
     Bool.pick(W.Flow,R.valid(c,i),W.Jump{1n,ls,s},E.run(ls,s)) : W.Flow}
  {==}

def compared(+c: P.Cursor,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,
             pos: R.value(ls,10n,W.Long{i}),p: R.value(ls,0n,P.program(a)),limit: R.value(ls,8n,W.Long{P.limit(c)})) ->
  {P.run(T.expect_bound(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,R.past(c,i),W.Jump{1n,ls,E.updated(c)},E.run(ls,E.updated(c))) : W.Flow}:
  match a:
    case P.Report{owner,r,q,text}:
      +s = E.updated(c)
      +out = Bool.pick(W.Flow,R.past(c,i),W.Jump{1n,ls,s},E.run(ls,s))
      %R.back(ls,10n,W.Long{i},pos) :
        {P.run(C.after(1n,T.expect_bound()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,0n,W.Record{owner,0n,r},p) :
        {P.run(C.after(3n,T.expect_bound()),W.add64(i,1n,_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,8n,W.Long{P.limit(c)},limit) :
        {P.run(C.after(4n,T.expect_bound()),W.push(_,ls,W.Push{W.Long{R.next(i)},W.EmptyStack{}},s),m) == out : W.Flow}
      {==}

def checked(+c: P.Cursor,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,
            pos: R.value(ls,10n,W.Long{i}),p: R.value(ls,0n,P.program(a)),length: R.value(ls,9n,W.Long{S.rows(P.rows(c))})) ->
  {P.run(T.expect_step(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,P.outside(R.at(c,R.next(i))),W.Trap{},E.run(W.SetAt{10n,W.Long{R.next(i)},ls},E.updated(c))) : W.Flow}:
  match a:
    case P.Report{owner,r,q,text}:
      +s = E.updated(c)
      +advanced : W.Locals = W.SetAt{10n,W.Long{R.next(i)},ls}
      +out = Bool.pick(W.Flow,P.outside(R.at(c,R.next(i))),W.Trap{},E.run(advanced,s))
      %R.back(ls,10n,W.Long{i},pos) :
        {P.run(C.after(1n,T.expect_step()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,0n,W.Record{owner,0n,r},p) :
        {P.run(C.after(3n,T.expect_step()),W.add64(i,1n,_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,9n,W.Long{S.rows(P.rows(c))},length) :
        {P.run(C.after(5n,T.expect_step()),W.push(_,advanced,W.Push{W.Long{R.next(i)},W.EmptyStack{}},s),m) == out : W.Flow}
      {==}

def read(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,b: R.value(ls,15n,R.base(c))) ->
  {P.run(T.expect_read(),E.run(W.SetAt{10n,W.Long{i},ls},E.updated(c)),m) ==
   Bool.pick(W.Flow,P.inside(R.at(c,i)),E.run(move(c,i,ls),E.updated(c)),W.Trap{}) : W.Flow}:
  +s = E.updated(c)
  %R.back(ls,15n,R.base(c),b) :
    {P.run(C.after(1n,T.expect_read()),W.push(_,W.SetAt{10n,W.Long{i},ls},W.EmptyStack{},s),m) ==
     Bool.pick(W.Flow,P.inside(R.at(c,i)),E.run(move(c,i,ls),s),W.Trap{}) : W.Flow}
  {==}

# Keep the optimized loop label around the whole walk. The built-in
# budgeter replaces only the terminal br 0 with a checked fall-through
# to the next copy. A further step without a copy would trap.
def resume(n: Nat) -> W.Code:
  W.Loop{W.End{},W.unroll(n,T.expect_turn())}

def take(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_step()),J.emit(J.prefix(T.expect_read()),resume(n)))

def bound(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_bound()),take(n))

def turn(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_valid()),bound(n))

def edge(+n: Nat) -> {turn(n) == W.unroll(1n+n,T.expect_turn()) : W.Code}:
  {==}

def stop(+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,+v: Bool,
         ready: live(c,h,a,i,ls),same: {R.valid(c,i) == v : Bool},
         done: {Bool.pick(Bool,v,True{},R.past(c,i)) == True{} : Bool}) ->
  {P.run(turn(0n),E.run(ls,E.updated(c)),m) == W.Jump{1n,ls,E.updated(c)} : W.Flow}:
  match v:
    case True{}:
      (_,_,k) = ready
      +start = E.run(ls,E.updated(c))
      +hit : W.Flow = W.Jump{1n,ls,E.updated(c)}
      E.sequence(J.prefix(T.expect_valid()),bound(0n),start,hit,hit,m,
        %same : {P.run(T.expect_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
        tested(c,i,ls,m,k),{==})
    case False{}:
      ((p,_,_,_,_,limit,_),pos,k) = ready
      +start = E.run(ls,E.updated(c))
      +hit : W.Flow = W.Jump{1n,ls,E.updated(c)}
      E.sequence(J.prefix(T.expect_valid()),bound(0n),start,start,hit,m,
        %same : {P.run(T.expect_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
        tested(c,i,ls,m,k),
        E.sequence(J.prefix(T.expect_bound()),take(0n),start,hit,hit,m,
          %done : {P.run(T.expect_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
          compared(c,a,i,ls,m,pos,p,limit),{==}))

def continued(+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+out: W.Flow,
              ready: live(c,h,a,i,ls),bad: {R.valid(c,i) == False{} : Bool},more: {R.past(c,i) == False{} : Bool},
              no: {P.outside(R.at(c,R.next(i))) == False{} : Bool},yes: {P.inside(R.at(c,R.next(i))) == True{} : Bool},
              later: {P.run(W.unroll(n,T.expect_turn()),E.run(move(c,R.next(i),ls),E.updated(c)),m) == out : W.Flow}) ->
  {P.run(turn(n),E.run(ls,E.updated(c)),m) == out : W.Flow}:
  ((+p,_,b,_,_,limit,length),+pos,k) = ready
  +s = E.updated(c)
  +start = E.run(ls,s)
  +hit : W.Flow = W.Jump{1n,ls,s}
  +advanced = E.run(W.SetAt{10n,W.Long{R.next(i)},ls},s)
  +seen = E.run(move(c,R.next(i),ls),s)
  E.sequence(J.prefix(T.expect_valid()),bound(n),start,start,out,m,
    %bad : {P.run(T.expect_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
    tested(c,i,ls,m,k),
    E.sequence(J.prefix(T.expect_bound()),take(n),start,start,out,m,
      %more : {P.run(T.expect_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
      compared(c,a,i,ls,m,pos,p,limit),
      E.sequence(J.prefix(T.expect_step()),J.emit(J.prefix(T.expect_read()),resume(n)),start,advanced,out,m,
        %no : {P.run(T.expect_step(),start,m) == Bool.pick(W.Flow,_,W.Trap{},advanced) : W.Flow}
        checked(c,a,i,ls,m,pos,p,length),
        E.sequence(J.prefix(T.expect_read()),resume(n),advanced,seen,out,m,
          %yes : {P.run(T.expect_read(),advanced,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
          read(c,R.next(i),ls,m,b),later))))

def running(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
            step: {P.run(turn(n),E.run(ls,E.updated(c)),m) == W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}) ->
  {P.run(W.unroll(1n+n,T.expect_turn()),E.run(ls,E.updated(c)),m) ==
   W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}:
  %edge(n) : {P.run(_,E.run(ls,E.updated(c)),m) == W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}
  step

def walk(+n: Nat,+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,
         +ready: live(c,h,a,i,ls),ok: R.scan(n,c,i)) ->
  {P.run(W.unroll(1n+n,T.expect_turn()),E.run(ls,E.updated(c)),m) ==
   W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}:
  match n:
    case 0n: running(c,i,ls,m,0n,stop(c,h,a,i,ls,m,R.valid(c,i),ready,{==},ok))
    case 1n+k:
      (bad,more,no,yes,rest) = ok
      running(c,i,ls,m,1n+k,continued(c,h,a,i,ls,m,1n+k,W.Jump{1n,trail(k,c,R.next(i),move(c,R.next(i),ls)),E.updated(c)},ready,
        bad,more,no,yes,walk(k,c,h,a,R.next(i),move(c,R.next(i),ls),m,moved(c,h,a,i,ls,ready),rest)))

# Publish just once after either exit, retaining the old position
# in locals 5 and 7 for the two returns.
def published(+c: P.Cursor,+h: X.Test,i: Nat,ls: W.Locals) -> W.Locals:
  +t = X.cursor(c,h)
  W.SetAt{13n,P.pointer(t,32n),W.SetAt{8n,W.Long{i},W.SetAt{15n,P.pointer(t,8n),ls}}}

def saved(+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,ready: live(c,h,a,i,ls)) ->
  {P.run(T.expect_store(),E.run(ls,E.updated(c)),m) == E.run(published(c,h,i,ls),R.state(c,i)) : W.Flow}:
  ((_,+ptr,_,_,_,_,_),pos,k) = ready
  +t = X.cursor(c,h)
  +s = E.updated(c)
  +x : W.Locals = W.SetAt{15n,P.pointer(t,8n),ls}
  +y : W.Locals = W.SetAt{8n,W.Long{i},x}
  +intermediate = A.state(A.current(R.at(c,i),E.token(c)))
  +out = E.run(published(c,h,i,ls),R.state(c,i))
  %R.back(ls,13n,P.pointer(t,0n),ptr) :
    {P.run(C.after(1n,T.expect_store()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
  %R.back(ls,10n,W.Long{i},pos) :
    {P.run(C.after(9n,T.expect_store()),W.push(_,x,W.EmptyStack{},s),m) == out : W.Flow}
  %R.back(ls,13n,P.pointer(t,0n),ptr) :
    {P.run(C.after(16n,T.expect_store()),W.push(_,y,W.EmptyStack{},intermediate),m) == out : W.Flow}
  %R.back(ls,14n,W.Small{R.byte(c,i)},k) :
    {P.run(C.after(27n,T.expect_store()),W.push(_,published(c,h,i,ls),W.Push{P.pointer(t,32n),W.EmptyStack{}},intermediate),m) == out : W.Flow}
  {==}

def alias(+c: P.Cursor,+h: X.Test,a: P.Call) -> W.Locals:
  W.SetAt{13n,P.pointer(X.cursor(c,h),0n),M.result(c,h,a)}

def snapshot(+c: P.Cursor,h: X.Test,a: P.Call) -> W.Locals:
  W.SetAt{14n,W.Flag{False{}},W.SetAt{10n,W.Long{E.index(c)},
    W.SetAt{9n,P.table(E.at(c)),W.SetAt{8n,W.Long{P.limit(c)},alias(c,h,a)}}}}

def loaded(+c: P.Cursor,h: X.Test,a: P.Call) -> W.Locals:
  W.SetAt{9n,W.Long{S.rows(P.rows(c))},W.SetAt{15n,R.base(c),W.SetAt{14n,W.Small{E.token(c)},snapshot(c,h,a)}}}

def ready(+c: P.Cursor,+h: X.Test,+a: P.Call) -> live(c,h,a,E.index(c),loaded(c,h,a)):
  (({==},{==},{==},{==},{==},{==},{==}),{==},{==})

def final(+c: P.Cursor,h: X.Test,a: P.Call,n: Nat) -> W.Locals:
  trail(n,c,E.index(c),loaded(c,h,a))

def result(+c: P.Cursor,+h: X.Test,a: P.Call,+n: Nat) -> W.Locals:
  published(c,h,R.end(c,n),final(c,h,a,n))

def started(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat) ->
  {P.run(T.expect_resnap(),E.run(alias(c,h,a),E.updated(c)),m) ==
   E.run(snapshot(c,h,a),E.updated(c)) : W.Flow}:
  match h:
    case X.Want{k,b,w}: {==}

def compared_index(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat) ->
  {P.run(T.expect_eof(),E.run(snapshot(c,h,a),E.updated(c)),m) ==
   Bool.pick(W.Flow,E.past(c),W.Jump{0n,snapshot(c,h,a),E.updated(c)},E.run(snapshot(c,h,a),E.updated(c))) : W.Flow}:
  {==}

def reloaded(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat) ->
  {P.run(T.expect_reload(),E.run(snapshot(c,h,a),E.updated(c)),m) ==
   P.bounded(E.at(c),E.run(loaded(c,h,a),E.updated(c))) : W.Flow}:
  {==}

def loop(n: Nat) -> W.Code:
  W.Block{W.Block{W.unroll(1n+n,T.expect_turn()),W.End{}},W.End{}}

def gate(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_reload()),loop(n)))

def body(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_resnap()),W.Block{gate(n),T.expect_store()})

def refresh(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_alias()),W.Block{body(n),W.End{}})

# Apply the budget to both loops, including the branch that would
# refresh the old position. The parse_error call stays in the body.
def invalid(n: Nat) -> W.Code:
  J.emit(J.prefix(T.expect_invalid()),refresh(n))

def fallback(n: Nat) -> W.Code:
  W.budgeted(T.expect_refresh(),1n+n,0n,[])

def branch(+n: Nat) -> W.Code:
  W.Block{B.update(invalid(n)),fallback(n)}

def split(+n: Nat) ->
  {B.code(branch(n)) == W.budgeted(T.expect_code(),1n+n,0n,[]) : W.Code}:
  {==}

# The walk can leave both loop labels or trap. Check the same entry
# guards, initial load and surrounding blocks in either case.
def visited(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,+out: W.Flow,
            before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
            yes: {P.inside(E.at(c)) == True{} : Bool},
            visit: {P.run(loop(n),E.run(loaded(c,h,a),E.updated(c)),m) == out : W.Flow}) ->
  {P.run(gate(n),E.run(snapshot(c,h,a),E.updated(c)),m) == out : W.Flow}:
  +s = E.updated(c)
  +start = E.run(snapshot(c,h,a),s)
  +seen = E.run(loaded(c,h,a),s)
  E.sequence(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_reload()),loop(n)),start,start,out,m,
    %before : {P.run(T.expect_eof(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,snapshot(c,h,a),s},start) : W.Flow}
    compared_index(c,h,a,m),
    E.sequence(J.prefix(T.expect_reload()),loop(n),start,seen,out,m,
      %yes : {P.run(T.expect_reload(),start,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
      %no : {P.run(T.expect_reload(),start,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
      reloaded(c,h,a,m),visit))

def refreshed(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,+g: W.Flow,+out: W.Flow,
              gate_ok: {P.run(gate(n),E.run(snapshot(c,h,a),E.updated(c)),m) == g : W.Flow},
              left: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
              store: {P.run(T.expect_store(),W.leave(g),m) == out : W.Flow},
              clean: {F.path(W.leave(out)) == W.leave(out) : W.Flow},
              done: {P.run(W.End{},W.leave(out),m) == out : W.Flow}) ->
  {P.run(refresh(n),E.run(M.result(c,h,a),E.updated(c)),m) == out : W.Flow}:
  +s = E.updated(c)
  +start = alias(c,h,a)
  +ls = snapshot(c,h,a)
  E.sequence(J.prefix(T.expect_alias()),W.Block{body(n),W.End{}},E.run(M.result(c,h,a),s),E.run(start,s),out,m,{==},
    E.block(body(n),W.End{},start,s,out,out,m,
      E.sequence(J.prefix(T.expect_resnap()),W.Block{gate(n),T.expect_store()},E.run(start,s),E.run(ls,s),out,m,
        started(c,h,a,m),
        E.block(gate(n),T.expect_store(),ls,s,g,out,m,gate_ok,left,store)),clean,done))

def advanced(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,+g: W.Flow,+out: W.Flow,
             before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
             yes: {P.inside(E.at(c)) == True{} : Bool},bad: {E.valid(c) == False{} : Bool},
             retry: {P.run(refresh(n),E.run(M.result(c,h,a),E.updated(c)),m) == g : W.Flow},
             clean: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
             after: {P.run(T.expect_hit(),W.leave(g),m) == out : W.Flow}) ->
  {P.run(B.update(invalid(n)),B.start(c,h,a),m) == out : W.Flow}:
  +start = B.start(c,h,a)
  +ls = M.result(c,h,a)
  +s = E.updated(c)
  +seen = E.run(ls,s)
  +tail : W.Code = W.Block{invalid(n),T.expect_hit()}
  E.sequence(J.prefix(T.expect_limit()),J.emit(J.prefix(M.load()),tail),start,start,out,m,
    M.within(c,h,a,m,before),
    E.sequence(J.prefix(M.load()),tail,start,seen,out,m,M.stored(c,h,a,m,no,yes),
      E.block(invalid(n),T.expect_hit(),ls,s,g,out,m,
        E.sequence(J.prefix(T.expect_invalid()),refresh(n),seen,seen,g,m,
          %bad : {P.run(T.expect_invalid(),seen,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},seen) : W.Flow}
          M.tested(c,h,a,m),retry),clean,after)))

def normal(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,ok: R.retry(c,n)) ->
  {P.run(B.advance(branch(n)),B.start(c,h,a),m) == E.run(result(c,h,a,n),R.state(c,R.end(c,n))) : W.Flow}:
  (+before,+no,+yes,bad,more) = ok
  +ls = loaded(c,h,a)
  +s = E.updated(c)
  +code = W.unroll(1n+n,T.expect_turn())
  +done = final(c,h,a,n)
  +out = result(c,h,a,n)
  +st = R.state(c,R.end(c,n))
  +hit = E.run(out,st)
  +start = M.locals(c,h,a)
  +initial = M.cleared(c,h)
  E.block(branch(n),W.End{},start,initial,W.Jump{0n,out,st},hit,m,
    E.block(B.update(invalid(n)),fallback(n),start,initial,W.Jump{1n,out,st},W.Jump{0n,out,st},m,
      advanced(c,h,a,m,n,hit,W.Jump{1n,out,st},before,no,yes,bad,
        refreshed(c,h,a,m,n,E.run(done,s),hit,
          visited(c,h,a,m,n,E.run(done,s),before,no,yes,
            E.block(W.Block{code,W.End{}},W.End{},ls,s,W.Jump{0n,done,s},E.run(done,s),m,
              E.block(code,W.End{},ls,s,W.Jump{1n,done,s},W.Jump{0n,done,s},m,
                walk(n,c,h,a,E.index(c),ls,m,ready(c,h,a),more),{==},{==}),{==},{==})),{==},
          saved(c,h,a,R.end(c,n),done,m,kept(n,c,h,a,E.index(c),ls,ready(c,h,a))),{==},{==}),
        {==},{==}),{==},{==}),{==},{==})

def retained(+c: P.Cursor,+h: X.Test,+a: P.Call,+n: Nat,
             fin: live(c,h,a,R.end(c,n),final(c,h,a,n))) -> B.retained(c,result(c,h,a,n)):
  ((_,_,_,v,w,_,_),_,_) = fin
  (v,w)

def accepted(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,yes: M.matches(h),ok: R.retry(c,n)) ->
  {P.run(W.budgeted(T.expect_code(),1n+n,0n,[]),P.begin(X.inputs(c,h,a)),m) ==
   B.result(c,result(c,h,a,n),R.state(c,R.end(c,n))) : W.Flow}:
  +out = result(c,h,a,n)
  +s = R.state(c,R.end(c,n))
  %split(n) : {P.run(_,P.begin(X.inputs(c,h,a)),m) == B.result(c,out,s) : W.Flow}
  B.completed(c,h,a,m,branch(n),out,s,yes,normal(c,h,a,m,n,ok),
    retained(c,h,a,n,kept(n,c,h,a,E.index(c),loaded(c,h,a),ready(c,h,a))))
