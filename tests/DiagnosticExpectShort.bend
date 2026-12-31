import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAccept.bend as E
import ./DiagnosticRetry.bend as R
import ./DiagnosticReloadTrap.bend as Q
import ./DiagnosticExpect.bend as X
import ./DiagnosticMatch.bend as M
import ./DiagnosticExpectEdges.bend as B
import ./DiagnosticExpectRetry.bend as U

# After n successful backedges the logical end permits another load,
# but the physical slice does not. This checks the failing iteration,
# rather than trapping because the budget ran out.
def failed(+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,
           ready: U.live(c,h,a,i,ls),ok: Q.short(0n,c,i)) ->
  {P.run(U.turn(0n),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  ((+p,_,_,_,_,limit,length),+pos,k) = ready
  (invalid,more,outside) = ok
  +s = E.updated(c)
  +start = E.run(ls,s)
  +hit : W.Flow = W.Jump{1n,ls,s}
  +advanced = E.run(W.SetAt{10n,W.Long{R.next(i)},ls},s)
  E.sequence(J.prefix(T.expect_valid()),U.bound(0n),start,start,W.Trap{},m,
    %invalid : {P.run(T.expect_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
    U.tested(c,i,ls,m,k),
    E.sequence(J.prefix(T.expect_bound()),U.take(0n),start,start,W.Trap{},m,
      %more : {P.run(T.expect_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
      U.compared(c,a,i,ls,m,pos,p,limit),
      E.sequence(J.prefix(T.expect_step()),J.emit(J.prefix(T.expect_read()),U.resume(0n)),start,W.Trap{},W.Trap{},m,
        %outside : {P.run(T.expect_step(),start,m) == Bool.pick(W.Flow,_,W.Trap{},advanced) : W.Flow}
        U.checked(c,a,i,ls,m,pos,p,length),{==})))

def running(+c: P.Cursor,+ls: W.Locals,+m: Nat,+n: Nat,
            step: {P.run(U.turn(n),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}) ->
  {P.run(W.unroll(1n+n,T.expect_turn()),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  %U.edge(n) : {P.run(_,E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}
  step

def walk(+n: Nat,+c: P.Cursor,+h: X.Test,+a: P.Call,+i: Nat,+ls: W.Locals,+m: Nat,
         +ready: U.live(c,h,a,i,ls),ok: Q.short(n,c,i)) ->
  {P.run(W.unroll(1n+n,T.expect_turn()),E.run(ls,E.updated(c)),m) == W.Trap{} : W.Flow}:
  match n:
    case 0n: running(c,ls,m,0n,failed(c,h,a,i,ls,m,ready,ok))
    case 1n+k:
      (invalid,more,no,yes,rest) = ok
      running(c,ls,m,1n+k,U.continued(c,h,a,i,ls,m,1n+k,W.Trap{},ready,
        invalid,more,no,yes,walk(k,c,h,a,R.next(i),U.move(c,R.next(i),ls),m,U.moved(c,h,a,i,ls,ready),rest)))

def trapped(+c: P.Cursor,+h: X.Test,+a: P.Call,+m: Nat,+n: Nat,match_kind: M.matches(h),ok: Q.bad(c,n)) ->
  {P.run(W.budgeted(T.expect_code(),1n+n,0n,[]),P.begin(X.inputs(c,h,a)),m) == W.Trap{} : W.Flow}:
  (+before,+no,+yes,bad,more) = ok
  +ls = U.loaded(c,h,a)
  +s = E.updated(c)
  +code = W.unroll(1n+n,T.expect_turn())
  +start = M.locals(c,h,a)
  +initial = M.cleared(c,h)
  %U.split(n) : {P.run(_,P.begin(X.inputs(c,h,a)),m) == W.Trap{} : W.Flow}
  B.trapped(c,h,a,m,U.branch(n),match_kind,
    E.block(U.branch(n),W.End{},start,initial,W.Trap{},W.Trap{},m,
      E.block(B.update(U.invalid(n)),U.fallback(n),start,initial,W.Trap{},W.Trap{},m,
        U.advanced(c,h,a,m,n,W.Trap{},W.Trap{},before,no,yes,bad,
          U.refreshed(c,h,a,m,n,W.Trap{},W.Trap{},
            U.visited(c,h,a,m,n,W.Trap{},before,no,yes,
              E.block(W.Block{code,W.End{}},W.End{},ls,s,W.Trap{},W.Trap{},m,
                E.block(code,W.End{},ls,s,W.Trap{},W.Trap{},m,
                  walk(n,c,h,a,E.index(c),ls,m,U.ready(c,h,a),more),{==},{==}),{==},{==})),
            {==},{==},{==},{==}),{==},{==}),{==},{==}),{==},{==}))
