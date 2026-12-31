import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticThread.bend as H
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./DiagnosticRevisit.bend as U
import ./DiagnosticRun.bend as Run
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O
import ./Target.bend as T
import ./DiagnosticPending.bend as P
import ./DiagnosticPendingPath.bend as YP

def site(c: N.Context,t: H.Table,k: Nat) -> N.Context:
  Y.chosen(P.context(c,t),k)

def call(c: N.Context,t: H.Table,a: P.Aux,i: Nat,k: Nat,q: Nat,+m: Nat) -> W.Locals:
  A.follow(A.sent(YP.passed(c,t,a,i,k,q,m)),m)

def connected(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,go: P.sends(t,i)) ->
  {call(c,t,a,i,k,q,m) == B.sent(Y.caller(P.context(c,t)),k,q,m) : W.Locals}:
  +ls = YP.position(t,i,P.inputs(c,t,a,i,k,q))
  +out : W.Flow = W.Run{ls,P.stack(c,t,k,q),W.Plain{W.Saved{}}}
  %Equal.sym(W.Flow,YP.passed(c,t,a,i,k,q,m),out,YP.chosen(c,t,a,i,k,q,m,go)) :
    {A.follow(A.sent(_),m) == B.sent(Y.caller(P.context(c,t)),k,q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+m: Nat,
            go: P.sends(t,i)) ->
  {call(c,t,a,i,k,q,m) == D.start(N.given(site(c,t,k)),N.depth(c),q) : W.Locals}:
  +n = P.context(c,t)
  %Equal.sym(W.Locals,call(c,t,a,i,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,a,i,k,q,m,go)) :
    {_ == D.start(N.given(site(c,t,k)),N.depth(c),q) : W.Locals}
  Y.entered(n,k,q,m)

def recorded(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: P.sends(t,i),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(site(c,t,k))),+room: {Nat.is_le(S.count(T.pending_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,t,a,i,k,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,k)),x),spare,m) == B.output(N.site(site(c,t,k))) : O.Left}:
  +s = N.site(site(c,t,k))
  +n = P.context(c,t)
  %Equal.sym(W.Locals,call(c,t,a,i,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,a,i,k,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),k,q,x,y,spare,m,skip,small,ok,room)

def repeated(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+visits: Nat,+q: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: P.sends(t,i),ok: U.Entry(site(c,t,k),visits,spare)) ->
  U.Goal(site(c,t,k),visits,call(c,t,a,i,k,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(c,t,k),visits,call(c,t,a,i,k,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,a,i,k,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: P.sends(t,i),ok: Run.Valid(mark,site(c,t,k),base,sites,spare)) ->
  Run.Recorded(mark,site(c,t,k),base,sites,call(c,t,a,i,k,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(c,t,k),base,sites,call(c,t,a,i,k,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,a,i,k,q,m,go),ok)

def quiet(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: P.sends(t,i),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(site(c,t,k),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(site(c,t,k))),+room: {Nat.is_le(S.count(T.pending_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(c,t,k),call(c,t,a,i,k,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,k)),x),spare,m) == B.output(N.site(site(c,t,k))) : O.Left}:
  +n = P.context(c,t)
  +s = N.site(site(c,t,k))
  %Equal.sym(W.Locals,call(c,t,a,i,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,a,i,k,q,m,go)) :
    {R.runs(Y.walk(site(c,t,k),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,k,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+t: H.Table,+a: P.Aux,+i: Nat,+k: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: P.sends(t,i),candidate: F.Candidate(site(c,t,k)),
              allowed: Spelling.Allowed(L.holding(site(c,t,k)),N.id(c,0n),F.prefix(site(c,t,k))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(site(c,t,k))),
              +room: {Nat.is_le(S.count(F.full(site(c,t,k),Y.suffix(site(c,t,k)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(c,t,k),call(c,t,a,i,k,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,k)),x),spare,m) == B.output(F.result(site(c,t,k),Y.suffix(site(c,t,k)))) : O.Left}:
  +n = P.context(c,t)
  +loc = site(c,t,k)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,t,a,i,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,a,i,k,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,k,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
