import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as X
import ./DiagnosticWritable.bend as Q
import ./DiagnosticRely.bend as P
import ./Target.bend as T

# Every exit here occurs before the first backedge. Retain the
# suffix, including the stores and the second symbol load.
def tail() -> W.Code:
  W.rewind(Q.call(P.rest()),W.exhausted())

def body() -> W.Code:
  W.Block{P.turn(tail()),W.End{}}

def again() -> W.Code:
  W.Step{W.Br{0n},W.End{}}

def loop() -> W.Code:
  W.Block{body(),again()}

def complete(ls: W.Locals,m: Nat) -> W.Flow:
  P.run(W.budgeted(T.rely_code(),1n,0n,[]),A.begin(ls),m)

def run(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+out: W.Flow,+g: W.Flow,+m: Nat,
        visit: {P.run(loop(),P.empty(P.first(c,t,r,k,q)),m) == g : W.Flow},
        end: {P.run(T.rely_restore(),W.leave(g),m) == out : W.Flow},
        clean: {F.path(W.leave(g)) == W.leave(g) : W.Flow}) ->
  {complete(P.inputs(c,t,r,k,q),m) == out : W.Flow}:
  +ls = P.inputs(c,t,r,k,q)
  +live = P.empty(P.framed(ls))
  %P.unfolded() : {P.run(_,A.begin(ls),m) == out : W.Flow}
  P.sequence(J.prefix(T.rely_frame()),W.Block{P.before(body()),T.rely_restore()},A.begin(ls),live,out,m,P.frame(ls,m),
    P.block(P.before(body()),T.rely_restore(),P.framed(ls),P.state(W.Unknown{}),g,out,m,
      P.sequence(J.prefix(T.rely_seed()),loop(),live,P.empty(P.first(c,t,r,k,q)),g,m,P.seed(c,t,r,k,q,m),visit),
      clean,end))

def below(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,bad: {H.negative(r) == True{} : Bool}) ->
  {complete(P.inputs(c,t,r,k,q),m) == A.begin(P.first(c,t,r,k,q)) : W.Flow}:
  +ls = P.first(c,t,r,k,q)
  +s = P.state(W.Unknown{})
  +g = P.jump(ls,0n)
  +stop = P.jump(ls,1n)
  low : {P.run(T.rely_test(),P.empty(ls),m) == stop : W.Flow} =
    %bad : {P.run(T.rely_test(),P.empty(ls),m) == Bool.pick(W.Flow,_,stop,P.empty(ls)) : W.Flow}
    P.test_symbol(r,P.inputs(c,t,r,k,q),m)
  run(c,t,r,k,q,A.begin(ls),g,m,
    P.block(body(),again(),ls,s,g,g,m,
      P.block(P.turn(tail()),W.End{},ls,s,stop,g,m,
        P.sequence(J.prefix(T.rely_test()),P.start(tail()),P.empty(ls),stop,stop,m,low,{==}),
        {==},{==}),{==},{==}),{==},{==})

# A failed search can synthesize -1, or can read a negative variable
# index from the table. Both cases take br 3 inside the guard.
def stop(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,+out: W.Locals,+done: W.Locals,
         ok: {H.negative(r) == False{} : Bool},
         found: {P.run(P.lookup(),P.empty(P.started(t,r,P.first(c,t,r,k,q))),m) == P.jump(out,0n) : W.Flow},
         kept: {P.run(T.rely_keep(),P.empty(out),m) == P.empty(done) : W.Flow},
         no: {P.run(T.rely_guard(),P.empty(done),m) == P.jump(done,3n) : W.Flow},
         back: {P.run(T.rely_restore(),P.empty(done),m) == A.begin(done) : W.Flow}) ->
  {complete(P.inputs(c,t,r,k,q),m) == A.begin(done) : W.Flow}:
  +ls = P.first(c,t,r,k,q)
  +start = P.started(t,r,ls)
  +s = P.state(W.Unknown{})
  +g = P.jump(done,2n)
  low : {P.run(T.rely_test(),P.empty(ls),m) == P.empty(ls) : W.Flow} =
    %ok : {P.run(T.rely_test(),P.empty(ls),m) == Bool.pick(W.Flow,_,P.jump(ls,1n),P.empty(ls)) : W.Flow}
    P.test_symbol(r,P.inputs(c,t,r,k,q),m)
  exit : {P.run(P.after(tail()),P.empty(out),m) == g : W.Flow} =
    P.sequence(J.prefix(T.rely_keep()),P.proceed(tail()),P.empty(out),P.empty(done),g,m,kept,
      P.block(T.rely_guard(),J.emit(J.prefix(T.rely_take()),P.copy(tail())),done,s,P.jump(done,3n),g,m,
        no,{==},{==}))
  first : {P.run(P.turn(tail()),P.empty(ls),m) == g : W.Flow} =
    P.sequence(J.prefix(T.rely_test()),P.start(tail()),P.empty(ls),P.empty(ls),g,m,low,
      P.sequence(J.prefix(T.rely_start()),W.Block{P.lookup(),P.after(tail())},P.empty(ls),P.empty(start),g,m,
        P.initialized(c,t,r,k,q,m),P.block(P.lookup(),P.after(tail()),start,s,P.jump(out,0n),g,m,found,{==},exit)))
  run(c,t,r,k,q,A.begin(done),P.jump(done,0n),m,
    P.block(body(),again(),ls,s,P.jump(done,1n),P.jump(done,0n),m,
      P.block(P.turn(tail()),W.End{},ls,s,g,P.jump(done,1n),m,first,{==},{==}),{==},{==}),back,{==})

def negative(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
             ok: Q.matched(t,r),bad: {H.present(Q.index(t,r)) == False{} : Bool}) ->
  {complete(P.inputs(c,t,r,k,q),m) == A.begin(P.kept(t,r,P.first(c,t,r,k,q))) : W.Flow}:
  (+low,small,within) = ok
  +ls = P.first(c,t,r,k,q)
  +done = P.kept(t,r,ls)
  no : {P.run(T.rely_guard(),P.empty(done),m) == P.jump(done,3n) : W.Flow} =
    %bad : {P.run(T.rely_guard(),P.empty(done),m) ==
      Bool.pick(W.Flow,_,P.jump(done,0n),P.jump(done,3n)) : W.Flow}
    P.branch(t,r,ls,m)
  stop(c,t,r,k,q,m,P.selected(t,r,ls),done,low,P.found(t,r,ls,m,(low,small,within)),{==},no,{==})

def missed(ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Limit{True{},0n},Q.missing(ls)}

def beyond(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
           +ok: {H.negative(r) == False{} : Bool},bad: {Q.high(t,r) == True{} : Bool}) ->
  {complete(P.inputs(c,t,r,k,q),m) ==
   A.begin(missed(P.key(t,P.started(t,r,P.first(c,t,r,k,q))))) : W.Flow}:
  +ls = P.first(c,t,r,k,q)
  +first = P.started(t,r,ls)
  +next = P.key(t,first)
  +out = P.jump(Q.missing(next),1n)
  high : {P.run(P.limit(),P.push(first,W.Flag{False{}}),m) == out : W.Flow} =
    %bad : {P.run(P.limit(),P.push(first,W.Flag{False{}}),m) ==
      Bool.pick(W.Flow,Bool.not(_),P.jump(next,0n),out) : W.Flow}
    P.bound(t,r,ls,m)
  stop(c,t,r,k,q,m,Q.missing(next),missed(next),ok,
    P.block(P.test(),T.rely_found(),first,P.state(W.Unknown{}),out,P.jump(Q.missing(next),0n),m,
      P.sequence(J.prefix(T.rely_sign()),P.limit(),P.empty(first),P.push(first,W.Flag{False{}}),out,m,
        P.passed_sign(t,r,ls,m,ok),high),{==},{==}),{==},{==},{==})

# The signed lookup test does not ensure the unsigned bound on
# variables. An in-range symbol may still hold an invalid row index.
def trapped(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: Q.matched(t,r),positive: {H.present(Q.index(t,r)) == True{} : Bool},
            bad: {H.inside(Q.variables(t),Q.index(t,r)) == False{} : Bool}) ->
  {complete(P.inputs(c,t,r,k,q),m) == W.Trap{} : W.Flow}:
  (+low,small,within) = ok
  +ls = P.first(c,t,r,k,q)
  +start = P.started(t,r,ls)
  +next = P.selected(t,r,ls)
  +done = P.kept(t,r,ls)
  +value = P.empty(P.finish(c,t,r,k,q))
  +s = P.state(W.Unknown{})
  test : {P.run(T.rely_test(),P.empty(ls),m) == P.empty(ls) : W.Flow} =
    %low : {P.run(T.rely_test(),P.empty(ls),m) == Bool.pick(W.Flow,_,P.jump(ls,1n),P.empty(ls)) : W.Flow}
    P.test_symbol(r,P.inputs(c,t,r,k,q),m)
  yes : {P.run(T.rely_guard(),P.empty(done),m) == P.jump(done,0n) : W.Flow} =
    %positive : {P.run(T.rely_guard(),P.empty(done),m) ==
      Bool.pick(W.Flow,_,P.jump(done,0n),P.jump(done,3n)) : W.Flow}
    P.branch(t,r,ls,m)
  trap = Equal.trans(W.Flow,P.run(T.rely_take(),P.empty(done),m),H.bounded(Q.variables(t),Q.index(t,r),value),
    W.Trap{},P.take(c,t,r,k,q,m),X.short(Q.variables(t),Q.index(t,r),value,bad))
  exit : {P.run(P.after(tail()),P.empty(next),m) == W.Trap{} : W.Flow} =
    P.sequence(J.prefix(T.rely_keep()),P.proceed(tail()),P.empty(next),P.empty(done),W.Trap{},m,{==},
      P.block(T.rely_guard(),J.emit(J.prefix(T.rely_take()),P.copy(tail())),done,s,P.jump(done,0n),W.Trap{},m,
        yes,{==},P.sequence(J.prefix(T.rely_take()),P.copy(tail()),P.empty(done),W.Trap{},W.Trap{},m,trap,{==})))
  first : {P.run(P.turn(tail()),P.empty(ls),m) == W.Trap{} : W.Flow} =
    P.sequence(J.prefix(T.rely_test()),P.start(tail()),P.empty(ls),P.empty(ls),W.Trap{},m,test,
      P.sequence(J.prefix(T.rely_start()),W.Block{P.lookup(),P.after(tail())},P.empty(ls),P.empty(start),W.Trap{},m,
        P.initialized(c,t,r,k,q,m),P.block(P.lookup(),P.after(tail()),start,s,P.jump(next,0n),W.Trap{},m,
          P.found(t,r,ls,m,(low,small,within)),{==},exit)))
  run(c,t,r,k,q,W.Trap{},W.Trap{},m,
    P.block(body(),again(),ls,s,W.Trap{},W.Trap{},m,
      P.block(P.turn(tail()),W.End{},ls,s,W.Trap{},W.Trap{},m,first,{==},{==}),{==},{==}),{==},{==})
