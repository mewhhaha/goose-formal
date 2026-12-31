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
import ./DiagnosticWritable.bend as Q
import ./DiagnosticRely.bend as P

def receive(f: W.Flow,+m: Nat) -> W.Locals:
  match f:
    case W.Run{_,stack,W.Copying{W.Saved{},136n,_}}: A.follow(stack,m)
    case _: W.BaseLocals{}

def site(c: N.Context,k: Nat) -> N.Context:
  Y.chosen(P.context(c),k)

def call(c: N.Context,t: Q.Checker,r: Nat,k: Nat,q: Nat,+m: Nat) -> W.Locals:
  receive(P.passed(c,t,r,k,q,m),m)

def connected(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,go: P.sends(t,r)) ->
  {call(c,t,r,k,q,m) == B.sent(Y.caller(P.context(c)),k,q,m) : W.Locals}:
  +ls = P.finish(c,t,r,k,q)
  +out : W.Flow = W.Run{ls,P.stack(c,k,q),P.state(P.row(t,r))}
  %Equal.sym(W.Flow,P.passed(c,t,r,k,q,m),out,P.chosen(c,t,r,k,q,m,go)) :
    {receive(_,m) == B.sent(Y.caller(P.context(c)),k,q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            go: P.sends(t,r)) ->
  {call(c,t,r,k,q,m) == D.start(N.given(site(c,k)),N.depth(c),q) : W.Locals}:
  +n = P.context(c)
  %Equal.sym(W.Locals,call(c,t,r,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,r,k,q,m,go)) :
    {_ == D.start(N.given(site(c,k)),N.depth(c),q) : W.Locals}
  Y.entered(n,k,q,m)

def recorded(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: P.sends(t,r),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(site(c,k))),+room: {Nat.is_le(S.count(T.rely_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,t,r,k,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,k)),x),spare,m) == B.output(N.site(site(c,k))) : O.Left}:
  +s = N.site(site(c,k))
  +n = P.context(c)
  %Equal.sym(W.Locals,call(c,t,r,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,r,k,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),k,q,x,y,spare,m,skip,small,ok,room)

def repeated(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+visits: Nat,+q: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: P.sends(t,r),ok: U.Entry(site(c,k),visits,spare)) ->
  U.Goal(site(c,k),visits,call(c,t,r,k,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(c,k),visits,call(c,t,r,k,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,r,k,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: P.sends(t,r),ok: Run.Valid(mark,site(c,k),base,sites,spare)) ->
  Run.Recorded(mark,site(c,k),base,sites,call(c,t,r,k,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(c,k),base,sites,call(c,t,r,k,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,r,k,q,m,go),ok)

def quiet(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: P.sends(t,r),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(site(c,k),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(site(c,k))),+room: {Nat.is_le(S.count(T.rely_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(c,k),call(c,t,r,k,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,k)),x),spare,m) == B.output(N.site(site(c,k))) : O.Left}:
  +n = P.context(c)
  +s = N.site(site(c,k))
  %Equal.sym(W.Locals,call(c,t,r,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,r,k,q,m,go)) :
    {R.runs(Y.walk(site(c,k),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,k,q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+t: Q.Checker,+r: Nat,+k: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: P.sends(t,r),candidate: F.Candidate(site(c,k)),
              allowed: Spelling.Allowed(L.holding(site(c,k)),N.id(c,0n),F.prefix(site(c,k))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(site(c,k))),
              +room: {Nat.is_le(S.count(F.full(site(c,k),Y.suffix(site(c,k)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(c,k),call(c,t,r,k,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,k)),x),spare,m) == B.output(F.result(site(c,k),Y.suffix(site(c,k)))) : O.Left}:
  +n = P.context(c)
  +loc = site(c,k)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,t,r,k,q,m),B.sent(Y.caller(n),k,q,m),connected(c,t,r,k,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,k,q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
