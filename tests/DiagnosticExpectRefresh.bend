import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticRefresh.bend as R
import ./DiagnosticLast.bend as L
import ./DiagnosticLastTrap.bend as D
import ./DiagnosticExpect.bend as X
import ./DiagnosticMatch.bend as M
import ./DiagnosticExpectEdges.bend as B

# The signed successor test missed. parse_refresh reads the original
# position. It either publishes EOF, traps on an inaccessible current
# row, or reads that row and leaves the loop through one of two tests.
def gate(loop: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_current()),loop))

def body(loop: W.Code) -> W.Code:
  J.emit(J.prefix(T.expect_snap()),W.Block{gate(loop),T.expect_publish()})

def branch(arm: W.Code,loop: W.Code) -> W.Code:
  W.Block{B.update(arm),W.Block{body(loop),W.End{}}}

def plain() -> W.Code:
  branch(M.invalid(),T.expect_loop())

def split() ->
  {B.code(plain()) == T.expect_code() : W.Code}:
  {==}

# When the current row exists the loop is entered. Budget one visit,
# keeping both original exit tests and the whole remaining body.
def turn() -> W.Code:
  J.emit(J.prefix(T.expect_exit()),W.rewind(T.expect_tail(),W.exhausted()))

def once() -> W.Code:
  W.Block{W.Block{turn(),W.End{}},W.End{}}

def other() -> W.Code:
  W.budgeted(M.invalid(),1n,0n,[])

def limited() -> W.Code:
  branch(other(),once())

def quoted() ->
  {B.code(limited()) == W.budgeted(T.expect_code(),1n,0n,[]) : W.Code}:
  {==}

def snapshot(+c: P.Cursor,t: X.Test,d: P.Call) -> W.Locals:
  W.SetAt{13n,W.Flag{False{}},W.SetAt{10n,W.Long{P.position(c)},
    W.SetAt{9n,P.table(A.current(c,0n)),W.SetAt{8n,W.Long{P.limit(c)},M.locals(c,t,d)}}}}

def loaded(+c: P.Cursor,t: X.Test,d: P.Call) -> W.Locals:
  W.SetAt{9n,W.Long{S.rows(P.rows(c))},W.SetAt{14n,W.RowBase{A.base(c),32n,P.columns(),P.rows(c)},
    W.SetAt{13n,W.Small{L.token(c)},snapshot(c,t,d)}}}

def published(+c: P.Cursor,t: X.Test,ls: W.Locals) -> W.Locals:
  +p = X.cursor(c,t)
  W.SetAt{12n,P.pointer(p,32n),W.SetAt{8n,W.Long{P.position(c)},W.SetAt{14n,P.pointer(p,8n),ls}}}

def limit(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,past: {E.past(c) == True{} : Bool}) ->
  {P.run(T.expect_limit(),B.start(c,t,d),m) == W.Jump{0n,M.locals(c,t,d),M.cleared(c,t)} : W.Flow}:
  +ls = M.locals(c,t,d)
  +s = M.cleared(c,t)
  %past : {P.run(T.expect_limit(),E.run(ls,s),m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},E.run(ls,s)) : W.Flow}
  M.bounded(c,t,d,m)

def saved(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_snap(),B.start(c,t,d),m) == E.run(snapshot(c,t,d),M.cleared(c,t)) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def tested(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_eof(),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   Bool.pick(W.Flow,R.expired(c),W.Jump{0n,snapshot(c,t,d),M.cleared(c,t)},
     E.run(snapshot(c,t,d),M.cleared(c,t))) : W.Flow}:
  {==}

def current(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_current(),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   P.bounded(c,E.run(loaded(c,t,d),M.cleared(c,t))) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def entered(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,before: {R.expired(c) == False{} : Bool}) ->
  {P.run(T.expect_eof(),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   E.run(snapshot(c,t,d),M.cleared(c,t)) : W.Flow}:
  +ls = snapshot(c,t,d)
  +s = M.cleared(c,t)
  %before : {P.run(T.expect_eof(),E.run(ls,s),m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},E.run(ls,s)) : W.Flow}
  tested(c,t,d,m)

# Compose the two signed guards and the common refresh prefix around
# a proof for the row and a proof for the publication or trap.
def refreshed(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+arm: W.Code,+loop: W.Code,+g: W.Flow,+out: W.Flow,
              past: {E.past(c) == True{} : Bool},
              visit: {P.run(gate(loop),E.run(snapshot(c,t,d),M.cleared(c,t)),m) == g : W.Flow},
              left: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
              save: {P.run(T.expect_publish(),W.leave(g),m) == out : W.Flow},
              +clean: {F.path(W.leave(out)) == W.leave(out) : W.Flow},
              +done: {P.run(W.End{},W.leave(out),m) == out : W.Flow}) ->
  {P.run(B.advance(branch(arm,loop)),B.start(c,t,d),m) == out : W.Flow}:
  +ls = M.locals(c,t,d)
  +s = M.cleared(c,t)
  +jump : W.Flow = W.Jump{0n,ls,s}
  +copy = snapshot(c,t,d)
  +tail = J.emit(J.prefix(M.load()),W.Block{arm,T.expect_hit()})
  E.block(branch(arm,loop),W.End{},ls,s,out,out,m,
    E.block(B.update(arm),W.Block{body(loop),W.End{}},ls,s,jump,out,m,
      E.sequence(J.prefix(T.expect_limit()),tail,B.start(c,t,d),jump,jump,m,limit(c,t,d,m,past),{==}),{==},
      E.block(body(loop),W.End{},ls,s,out,out,m,
        E.sequence(J.prefix(T.expect_snap()),W.Block{gate(loop),T.expect_publish()},B.start(c,t,d),
          E.run(copy,s),out,m,saved(c,t,d,m),
          E.block(gate(loop),T.expect_publish(),copy,s,g,out,m,visit,left,save)),clean,done)),clean,done)

# Expired cursor. Store zero without examining any row.
def skipped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,end: {R.expired(c) == True{} : Bool}) ->
  {P.run(gate(T.expect_loop()),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   W.Jump{0n,snapshot(c,t,d),M.cleared(c,t)} : W.Flow}:
  +ls = snapshot(c,t,d)
  +s = M.cleared(c,t)
  +jump : W.Flow = W.Jump{0n,ls,s}
  E.sequence(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_current()),T.expect_loop()),E.run(ls,s),jump,jump,m,
    %end : {P.run(T.expect_eof(),E.run(ls,s),m) == Bool.pick(W.Flow,_,jump,E.run(ls,s)) : W.Flow}
    tested(c,t,d,m),{==})

def zero(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_publish(),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   E.run(published(c,t,snapshot(c,t,d)),R.state(c)) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def eof(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: M.matches(t),ok: R.terminal(c)) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) ==
   B.result(c,published(c,t,snapshot(c,t,d)),R.state(c)) : W.Flow}:
  (past,end) = ok
  +ls = published(c,t,snapshot(c,t,d))
  +hit : W.Flow = W.Jump{0n,snapshot(c,t,d),M.cleared(c,t)}
  %split() : {P.run(_,P.begin(X.inputs(c,t,d)),m) == B.result(c,ls,R.state(c)) : W.Flow}
  B.completed(c,t,d,m,plain(),ls,R.state(c),yes,
    refreshed(c,t,d,m,M.invalid(),T.expect_loop(),hit,E.run(ls,R.state(c)),past,
      skipped(c,t,d,m,end),{==},zero(c,t,d,m),{==},{==}),({==},{==}))

# The old index is below the logical end but absent from the slice.
def absent(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,before: {R.expired(c) == False{} : Bool},
           outside: {P.outside(c) == True{} : Bool}) ->
  {P.run(gate(T.expect_loop()),E.run(snapshot(c,t,d),M.cleared(c,t)),m) == W.Trap{} : W.Flow}:
  +s = M.cleared(c,t)
  +ls = E.run(snapshot(c,t,d),s)
  +seen = E.run(loaded(c,t,d),s)
  E.sequence(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_current()),T.expect_loop()),ls,ls,W.Trap{},m,
    entered(c,t,d,m,before),
    E.sequence(J.prefix(T.expect_current()),T.expect_loop(),ls,W.Trap{},W.Trap{},m,
      %outside : {P.run(T.expect_current(),ls,m) ==
                  Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(c),seen,W.Trap{})) : W.Flow}
      current(c,t,d,m),{==}))

def missing(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: M.matches(t),ok: D.bad(c)) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}:
  (past,before,outside) = ok
  %split() : {P.run(_,P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}
  B.trapped(c,t,d,m,plain(),yes,
    refreshed(c,t,d,m,M.invalid(),T.expect_loop(),W.Trap{},W.Trap{},past,
      absent(c,t,d,m,before,outside),{==},{==},{==},{==}))

# A readable last token. The exit tests must skip the backedge even
# for a final T_INVALID. That case stores 255.
def exits(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_exit(),E.run(loaded(c,t,d),M.cleared(c,t)),m) ==
   Bool.pick(W.Flow,L.valid(c),W.Jump{1n,loaded(c,t,d),M.cleared(c,t)},
     Bool.pick(W.Flow,E.past(c),W.Jump{1n,loaded(c,t,d),M.cleared(c,t)},
       E.run(loaded(c,t,d),M.cleared(c,t)))) : W.Flow}:
  match t d:
    case X.Want{k,b,w} P.Report{p,x,q,text}: {==}

def stopped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,past: {E.past(c) == True{} : Bool}) ->
  {P.run(T.expect_exit(),E.run(loaded(c,t,d),M.cleared(c,t)),m) ==
   W.Jump{1n,loaded(c,t,d),M.cleared(c,t)} : W.Flow}:
  +ls = loaded(c,t,d)
  +s = M.cleared(c,t)
  +end : W.Flow = W.Jump{1n,ls,s}
  Equal.trans(W.Flow,P.run(T.expect_exit(),E.run(ls,s),m),Bool.pick(W.Flow,L.valid(c),end,end),end,
    %past : {P.run(T.expect_exit(),E.run(ls,s),m) ==
      Bool.pick(W.Flow,L.valid(c),end,Bool.pick(W.Flow,_,end,E.run(ls,s))) : W.Flow}
    exits(c,t,d,m),L.same(L.valid(c),end))

def visited(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,ok: L.last(c)) ->
  {P.run(gate(once()),E.run(snapshot(c,t,d),M.cleared(c,t)),m) ==
   E.run(loaded(c,t,d),M.cleared(c,t)) : W.Flow}:
  (past,before,no,yes) = ok
  +s = M.cleared(c,t)
  +start = E.run(snapshot(c,t,d),s)
  +ls = loaded(c,t,d)
  +out = E.run(ls,s)
  +jump : W.Flow = W.Jump{1n,ls,s}
  E.sequence(J.prefix(T.expect_eof()),J.emit(J.prefix(T.expect_current()),once()),start,start,out,m,
    entered(c,t,d,m,before),
    E.sequence(J.prefix(T.expect_current()),once(),start,out,out,m,
      %yes : {P.run(T.expect_current(),start,m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
      %no : {P.run(T.expect_current(),start,m) ==
             Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(c),out,W.Trap{})) : W.Flow}
      current(c,t,d,m),
      E.block(W.Block{turn(),W.End{}},W.End{},ls,s,W.Jump{0n,ls,s},out,m,
        E.block(turn(),W.End{},ls,s,jump,W.Jump{0n,ls,s},m,
          E.sequence(J.prefix(T.expect_exit()),W.rewind(T.expect_tail(),W.exhausted()),out,jump,jump,m,
            stopped(c,t,d,m,past),{==}),{==},{==}),{==},{==})))

def stored(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat) ->
  {P.run(T.expect_publish(),E.run(loaded(c,t,d),M.cleared(c,t)),m) ==
   E.run(published(c,t,loaded(c,t,d)),L.state(c)) : W.Flow}:
  match t:
    case X.Want{k,b,w}: {==}

def last(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,yes: M.matches(t),ok: L.last(c)) ->
  {P.run(W.budgeted(T.expect_code(),1n,0n,[]),P.begin(X.inputs(c,t,d)),m) ==
   B.result(c,published(c,t,loaded(c,t,d)),L.state(c)) : W.Flow}:
  (+past,before,inbounds,present) = ok
  +ls = published(c,t,loaded(c,t,d))
  +out = E.run(ls,L.state(c))
  %quoted() : {P.run(_,P.begin(X.inputs(c,t,d)),m) == B.result(c,ls,L.state(c)) : W.Flow}
  B.completed(c,t,d,m,limited(),ls,L.state(c),yes,
    refreshed(c,t,d,m,other(),once(),E.run(loaded(c,t,d),M.cleared(c,t)),out,past,
      visited(c,t,d,m,(past,before,inbounds,present)),{==},stored(c,t,d,m),{==},{==}),({==},{==}))
