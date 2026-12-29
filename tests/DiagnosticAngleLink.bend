import Base
import ./DiagnosticRun.bend as Run
import ./DiagnosticPositive.bend as Y
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as First
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O
import ./DiagnosticAngle.bend as X
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticBody.bend as H
import ./DiagnosticParser.bend as P
import ./DiagnosticParserLink.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticBridge.bend as B
import ./DiagnosticFailure.bend as F
import ./DiagnosticRevisit.bend as U

def context(n: N.Context) -> N.Context:
  M.message(n,T.angle_text())

# The static view precedes the call, with no trailing operations. The
# receiver is still the cursor from before the two delimiter tests.
def handoff(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{_,W.Push{view,W.Push{cursor,W.Push{p,W.EmptyStack{}}}},W.Editing{W.Saved{},_}}:
      W.SetAt{2n,view,W.SetAt{1n,cursor,W.SetAt{0n,p,W.BaseLocals{}}}}
    case _: W.BaseLocals{}

def outcome(k: Nat,n: N.Context,c: P.Cursor,+q: Nat,+m: Nat) -> P.Outcome:
  p = P.program(A.data(context(n),q))
  P.parse(handoff(X.branch(X.inputs(X.current(c,k),p,q),m)),m)

def supplied(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,send: X.reports(k)) ->
  {outcome(k,n,c,q,m) == P.called(X.current(c,k),A.data(context(n),q),m) : P.Outcome}:
  +entry = context(n)
  +d = A.data(entry,q)
  +t = X.current(c,k)
  +p = P.program(d)
  +sent : W.Flow = W.Run{X.again(t,k,p,q),X.stack(t,p,q),X.state(t)}
  %Equal.sym(W.Flow,X.branch(X.inputs(t,p,q),m),sent,
      X.passed(c,k,V.owner(N.site(entry)),H.owner(B.program(Y.caller(entry))),q,m,send)) :
    {P.parse(handoff(_),m) == P.called(t,d,m) : P.Outcome}
  {==}

def reported(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,
             send: X.reports(k),ok: P.permitted(X.current(c,k))) ->
  {outcome(k,n,c,q,m) == P.branch(X.current(c,k),A.data(context(n),q),P.report(X.current(c,k))) : P.Outcome}:
  +t = X.current(c,k)
  +d = A.data(context(n),q)
  %Equal.sym(P.Outcome,outcome(k,n,c,q,m),P.called(t,d,m),supplied(k,n,c,q,m,send)) :
    {_ == P.branch(t,d,P.report(t)) : P.Outcome}
  P.agreed(t,d,m,ok)

def call(k: Nat,n: N.Context,c: P.Cursor,q: Nat,+m: Nat) -> W.Locals:
  A.enter(outcome(k,n,c,q,m),m)

def connected(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,send: X.reports(k)) ->
  {call(k,n,c,q,m) == A.sent(X.current(c,k),context(n),q,m) : W.Locals}:
  +t = X.current(c,k)
  +d = A.data(context(n),q)
  %Equal.sym(P.Outcome,outcome(k,n,c,q,m),P.called(t,d,m),supplied(k,n,c,q,m,send)) :
    {A.enter(_,m) == A.sent(t,context(n),q,m) : W.Locals}
  {==}

def location(k: Nat,n: N.Context,c: P.Cursor) -> N.Context:
  A.location(X.current(c,k),context(n))

def recorded(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             send: X.reports(k),go: A.forwards(X.current(c,k)),
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: F.position(N.site(location(k,n,c))),
             +room: {Nat.is_le(S.count(T.angle_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(k,n,c,q,m),m,V.message_at(N.site(n))),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(k,n,c)),x),spare,m) == B.output(N.site(location(k,n,c))) : O.Left}:
  +s = N.site(location(k,n,c))
  +entry = context(n)
  %Equal.sym(W.Locals,call(k,n,c,q,m),A.sent(X.current(c,k),entry,q,m),connected(k,n,c,q,m,send)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(X.current(c,k),entry,q,x,y,spare,m,go,skip,small,ok,room)

def quiet(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          send: X.reports(k),go: A.forwards(X.current(c,k)),
          +positive: {Cmp.is_le(Z.compare(N.depth(n),0n)) == False{} : Bool},
          skipped: N.Quiet(location(k,n,c),N.depth(n)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
          +ok: F.position(N.site(location(k,n,c))),
          +room: {Nat.is_le(S.count(T.angle_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(k,n,c),call(k,n,c,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
   B.line(N.site(location(k,n,c)),x),spare,m) == B.output(N.site(location(k,n,c))) : O.Left}:
  +loc = location(k,n,c)
  +s = N.site(loc)
  +entry = context(n)
  %Equal.sym(W.Locals,call(k,n,c,q,m),A.sent(X.current(c,k),entry,q,m),connected(k,n,c,q,m,send)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(X.current(c,k),entry,q,x,y,spare,m,go,positive,skipped,small,ok,room)

def formatted(+k: Nat,+n: N.Context,+c: P.Cursor,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,send: X.reports(k),go: A.forwards(X.current(c,k)),
              candidate: First.Candidate(location(k,n,c)),
              allowed: Spelling.Allowed(L.holding(location(k,n,c)),N.id(n,0n),First.prefix(location(k,n,c))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
              +ok: F.position(N.site(location(k,n,c))),
              +room: {Nat.is_le(S.count(First.full(location(k,n,c),Y.suffix(location(k,n,c)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(k,n,c),call(k,n,c,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(k,n,c)),x),spare,m) == B.output(First.result(location(k,n,c),Y.suffix(location(k,n,c)))) : O.Left}:
  +loc = location(k,n,c)
  +s = N.site(loc)
  +entry = context(n)
  %Equal.sym(W.Locals,call(k,n,c,q,m),A.sent(X.current(c,k),entry,q,m),connected(k,n,c,q,m,send)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(First.result(loc,Y.suffix(loc))) : O.Left}
  A.formatted(X.current(c,k),entry,q,places,ptr,i0,i1,m,x,y,spare,go,candidate,allowed,small,ok,room)

def repeated(+k: Nat,+n: N.Context,+c: P.Cursor,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,send: X.reports(k),go: A.forwards(X.current(c,k)),
             ok: U.Entry(location(k,n,c),i,spare)) ->
  U.Goal(location(k,n,c),i,call(k,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  +entry = context(n)
  %Equal.sym(W.Locals,call(k,n,c,q,m),A.sent(X.current(c,k),entry,q,m),connected(k,n,c,q,m,send)) :
    U.Goal(location(k,n,c),i,_,places,ptr,i0,i1,m,x,y,spare)
  A.repeated(X.current(c,k),entry,i,q,places,ptr,i0,i1,m,x,y,spare,go,ok)

def interleaved(+mark: Run.Marks,+k: Nat,+n: N.Context,+c: P.Cursor,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
                +x: Nat,+y: Nat,+spare: Nat,send: X.reports(k),go: A.forwards(X.current(c,k)),
                ok: Run.Valid(mark,location(k,n,c),base,sites,spare)) ->
  Run.Recorded(mark,location(k,n,c),base,sites,call(k,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  +entry = context(n)
  %Equal.sym(W.Locals,call(k,n,c,q,m),A.sent(X.current(c,k),entry,q,m),connected(k,n,c,q,m,send)) :
    Run.Recorded(mark,location(k,n,c),base,sites,_,places,ptr,i0,i1,m,x,y,spare)
  A.interleaved(mark,X.current(c,k),entry,base,sites,q,places,ptr,i0,i1,m,x,y,spare,go,ok)
