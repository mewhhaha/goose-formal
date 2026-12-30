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
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O
import ./DiagnosticExpect.bend as X
import ./DiagnosticParser.bend as P
import ./DiagnosticParserLink.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticBridge.bend as B
import ./DiagnosticFailure.bend as F
import ./DiagnosticRevisit.bend as U

# Keep the dynamic text of the request, including embedded zeroes.
def call(t: X.Test,n: N.Context,c: P.Cursor,+q: Nat,+m: Nat) -> W.Locals:
  A.enter(X.outcome(c,t,A.data(n,q),m),m)

def connected(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,send: X.differs(t)) ->
  {call(t,n,c,q,m) == A.sent(X.cursor(c,t),n,q,m) : W.Locals}:
  +x = X.cursor(c,t)
  +d = A.data(n,q)
  %Equal.sym(P.Outcome,X.outcome(c,t,d,m),P.called(x,d,m),X.supplied(c,t,d,m,send)) :
    {A.enter(_,m) == A.sent(x,n,q,m) : W.Locals}
  {==}

def location(t: X.Test,n: N.Context,c: P.Cursor) -> N.Context:
  A.location(X.cursor(c,t),n)

def recorded(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             send: X.differs(t),go: A.forwards(X.cursor(c,t)),
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: F.position(N.site(location(t,n,c))),
             +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(t,n,c,q,m),m,V.message_at(N.site(n))),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(t,n,c)),x),spare,m) == B.output(N.site(location(t,n,c))) : O.Left}:
  +s = N.site(location(t,n,c))
  %Equal.sym(W.Locals,call(t,n,c,q,m),A.sent(X.cursor(c,t),n,q,m),connected(t,n,c,q,m,send)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(X.cursor(c,t),n,q,x,y,spare,m,go,skip,small,ok,room)

def quiet(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          send: X.differs(t),go: A.forwards(X.cursor(c,t)),
          +positive: {Cmp.is_le(Z.compare(N.depth(n),0n)) == False{} : Bool},
          skipped: N.Quiet(location(t,n,c),N.depth(n)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
          +ok: F.position(N.site(location(t,n,c))),
          +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(t,n,c),call(t,n,c,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
   B.line(N.site(location(t,n,c)),x),spare,m) == B.output(N.site(location(t,n,c))) : O.Left}:
  +loc = location(t,n,c)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(t,n,c,q,m),A.sent(X.cursor(c,t),n,q,m),connected(t,n,c,q,m,send)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(X.cursor(c,t),n,q,x,y,spare,m,go,positive,skipped,small,ok,room)

def formatted(+t: X.Test,+n: N.Context,+c: P.Cursor,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,send: X.differs(t),go: A.forwards(X.cursor(c,t)),
              candidate: First.Candidate(location(t,n,c)),
              allowed: Spelling.Allowed(L.holding(location(t,n,c)),N.id(n,0n),First.prefix(location(t,n,c))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
              +ok: F.position(N.site(location(t,n,c))),
              +room: {Nat.is_le(S.count(First.full(location(t,n,c),Y.suffix(location(t,n,c)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(t,n,c),call(t,n,c,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(t,n,c)),x),spare,m) == B.output(First.result(location(t,n,c),Y.suffix(location(t,n,c)))) : O.Left}:
  +loc = location(t,n,c)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(t,n,c,q,m),A.sent(X.cursor(c,t),n,q,m),connected(t,n,c,q,m,send)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(First.result(loc,Y.suffix(loc))) : O.Left}
  A.formatted(X.cursor(c,t),n,q,places,ptr,i0,i1,m,x,y,spare,go,candidate,allowed,small,ok,room)

def repeated(+t: X.Test,+n: N.Context,+c: P.Cursor,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,send: X.differs(t),go: A.forwards(X.cursor(c,t)),
             ok: U.Entry(location(t,n,c),i,spare)) ->
  U.Goal(location(t,n,c),i,call(t,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  %Equal.sym(W.Locals,call(t,n,c,q,m),A.sent(X.cursor(c,t),n,q,m),connected(t,n,c,q,m,send)) :
    U.Goal(location(t,n,c),i,_,places,ptr,i0,i1,m,x,y,spare)
  A.repeated(X.cursor(c,t),n,i,q,places,ptr,i0,i1,m,x,y,spare,go,ok)

def interleaved(+mark: Run.Marks,+t: X.Test,+n: N.Context,+c: P.Cursor,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
                +x: Nat,+y: Nat,+spare: Nat,send: X.differs(t),go: A.forwards(X.cursor(c,t)),
                ok: Run.Valid(mark,location(t,n,c),base,sites,spare)) ->
  Run.Recorded(mark,location(t,n,c),base,sites,call(t,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  %Equal.sym(W.Locals,call(t,n,c,q,m),A.sent(X.cursor(c,t),n,q,m),connected(t,n,c,q,m,send)) :
    Run.Recorded(mark,location(t,n,c),base,sites,_,places,ptr,i0,i1,m,x,y,spare)
  A.interleaved(mark,X.cursor(c,t),n,base,sites,q,places,ptr,i0,i1,m,x,y,spare,go,ok)
