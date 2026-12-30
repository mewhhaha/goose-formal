import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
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
import ./DiagnosticReference.bend as P
import ./DiagnosticReferenceAddress.bend as H
import ./DiagnosticReferenceCache.bend as Q

def site(c: N.Context,+t: Q.Tables,i: Nat) -> N.Context:
  Y.chosen(Q.context(c,t),H.position(t,i))

def call(c: N.Context,t: Q.Tables,i: Nat,a: Nat,q: Nat,+m: Nat) -> W.Locals:
  A.follow(A.sent(P.passed(c,t,i,a,q,m)),m)

def connected(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,go: P.sends(t,i)) ->
  {call(c,t,i,a,q,m) == B.sent(Y.caller(Q.context(c,t)),H.position(t,i),q,m) : W.Locals}:
  +ls = P.finish(c,t,i,a,q)
  +out : W.Flow = W.Run{ls,P.stack(c,t,i,q),W.Plain{W.Saved{}}}
  %Equal.sym(W.Flow,P.passed(c,t,i,a,q,m),out,P.chosen(c,t,i,a,q,m,go)) :
    {A.follow(A.sent(_),m) == B.sent(Y.caller(Q.context(c,t)),H.position(t,i),q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+m: Nat,
            go: P.sends(t,i)) ->
  {call(c,t,i,a,q,m) == D.start(N.given(site(c,t,i)),N.depth(c),q) : W.Locals}:
  +n = Q.context(c,t)
  %Equal.sym(W.Locals,call(c,t,i,a,q,m),B.sent(Y.caller(n),H.position(t,i),q,m),connected(c,t,i,a,q,m,go)) :
    {_ == D.start(N.given(site(c,t,i)),N.depth(c),q) : W.Locals}
  Y.entered(n,H.position(t,i),q,m)

def recorded(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: P.sends(t,i),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(site(c,t,i))),+room: {Nat.is_le(S.count(T.reference_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,t,i,a,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,i)),x),spare,m) == B.output(N.site(site(c,t,i))) : O.Left}:
  +s = N.site(site(c,t,i))
  +n = Q.context(c,t)
  %Equal.sym(W.Locals,call(c,t,i,a,q,m),B.sent(Y.caller(n),H.position(t,i),q,m),connected(c,t,i,a,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),H.position(t,i),q,x,y,spare,m,skip,small,ok,room)

def repeated(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+visits: Nat,+q: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: P.sends(t,i),ok: U.Entry(site(c,t,i),visits,spare)) ->
  U.Goal(site(c,t,i),visits,call(c,t,i,a,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(c,t,i),visits,call(c,t,i,a,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,i,a,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: P.sends(t,i),ok: Run.Valid(mark,site(c,t,i),base,sites,spare)) ->
  Run.Recorded(mark,site(c,t,i),base,sites,call(c,t,i,a,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(c,t,i),base,sites,call(c,t,i,a,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,i,a,q,m,go),ok)

def quiet(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: P.sends(t,i),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(site(c,t,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(site(c,t,i))),+room: {Nat.is_le(S.count(T.reference_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(c,t,i),call(c,t,i,a,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,i)),x),spare,m) == B.output(N.site(site(c,t,i))) : O.Left}:
  +n = Q.context(c,t)
  +s = N.site(site(c,t,i))
  %Equal.sym(W.Locals,call(c,t,i,a,q,m),B.sent(Y.caller(n),H.position(t,i),q,m),connected(c,t,i,a,q,m,go)) :
    {R.runs(Y.walk(site(c,t,i),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,H.position(t,i),q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+t: Q.Tables,+i: Nat,+a: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: P.sends(t,i),candidate: F.Candidate(site(c,t,i)),
              allowed: Spelling.Allowed(L.holding(site(c,t,i)),N.id(c,0n),F.prefix(site(c,t,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(site(c,t,i))),
              +room: {Nat.is_le(S.count(F.full(site(c,t,i),Y.suffix(site(c,t,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(c,t,i),call(c,t,i,a,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,i)),x),spare,m) == B.output(F.result(site(c,t,i),Y.suffix(site(c,t,i)))) : O.Left}:
  +n = Q.context(c,t)
  +loc = site(c,t,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,t,i,a,q,m),B.sent(Y.caller(n),H.position(t,i),q,m),connected(c,t,i,a,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,H.position(t,i),q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
