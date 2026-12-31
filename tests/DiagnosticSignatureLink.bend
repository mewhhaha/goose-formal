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
import ./DiagnosticSignature.bend as P

def site(c: N.Context,t: H.Table,a: P.Tokens) -> N.Context:
  Y.chosen(P.context(c,t),P.token(a))

def receive(f: W.Flow) -> W.Stack:
  match f:
    case W.Run{_,stack,W.Stores{W.Revising{W.Listed{W.ListBefore{}},Nil{},0n,W.Unknown{}},
      W.Copying{W.Saved{},96n,W.Unknown{}}}}: stack
    case _: W.EmptyStack{}

def call(c: N.Context,t: H.Table,a: P.Tokens,i: Nat,q: Nat,+m: Nat) -> W.Locals:
  A.follow(receive(P.run(P.prefix(),P.start(P.inputs(c,t,a,i,q)),m)),m)

def connected(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+q: Nat,+m: Nat,go: P.sends(t,i)) ->
  {call(c,t,a,i,q,m) == B.sent(Y.caller(P.context(c,t)),P.token(a),q,m) : W.Locals}:
  +ls = P.inputs(c,t,a,i,q)
  %Equal.sym(W.Flow,P.run(P.prefix(),P.start(ls),m),P.out(c,t,a,i,q),P.chosen(c,t,a,i,q,m,go)) :
    {A.follow(receive(_),m) == B.sent(Y.caller(P.context(c,t)),P.token(a),q,m) : W.Locals}
  {==}

def entered(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+q: Nat,+m: Nat,
            go: P.sends(t,i)) ->
  {call(c,t,a,i,q,m) == D.start(N.given(site(c,t,a)),N.depth(c),q) : W.Locals}:
  +n = P.context(c,t)
  %Equal.sym(W.Locals,call(c,t,a,i,q,m),B.sent(Y.caller(n),P.token(a),q,m),connected(c,t,a,i,q,m,go)) :
    {_ == D.start(N.given(site(c,t,a)),N.depth(c),q) : W.Locals}
  Y.entered(n,P.token(a),q,m)

def recorded(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: P.sends(t,i),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(site(c,t,a))),+room: {Nat.is_le(S.count(T.signature_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,t,a,i,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,a)),x),spare,m) == B.output(N.site(site(c,t,a))) : O.Left}:
  +s = N.site(site(c,t,a))
  +n = P.context(c,t)
  %Equal.sym(W.Locals,call(c,t,a,i,q,m),B.sent(Y.caller(n),P.token(a),q,m),connected(c,t,a,i,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),P.token(a),q,x,y,spare,m,skip,small,ok,room)

def repeated(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+visits: Nat,+q: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: P.sends(t,i),ok: U.Entry(site(c,t,a),visits,spare)) ->
  U.Goal(site(c,t,a),visits,call(c,t,a,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(c,t,a),visits,call(c,t,a,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,a,i,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: P.sends(t,i),ok: Run.Valid(mark,site(c,t,a),base,sites,spare)) ->
  Run.Recorded(mark,site(c,t,a),base,sites,call(c,t,a,i,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(c,t,a),base,sites,call(c,t,a,i,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,t,a,i,q,m,go),ok)

def quiet(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: P.sends(t,i),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(site(c,t,a),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(site(c,t,a))),+room: {Nat.is_le(S.count(T.signature_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(c,t,a),call(c,t,a,i,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,a)),x),spare,m) == B.output(N.site(site(c,t,a))) : O.Left}:
  +n = P.context(c,t)
  +s = N.site(site(c,t,a))
  %Equal.sym(W.Locals,call(c,t,a,i,q,m),B.sent(Y.caller(n),P.token(a),q,m),connected(c,t,a,i,q,m,go)) :
    {R.runs(Y.walk(site(c,t,a),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,P.token(a),q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+t: H.Table,+a: P.Tokens,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: P.sends(t,i),candidate: F.Candidate(site(c,t,a)),
              allowed: Spelling.Allowed(L.holding(site(c,t,a)),N.id(c,0n),F.prefix(site(c,t,a))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(site(c,t,a))),
              +room: {Nat.is_le(S.count(F.full(site(c,t,a),Y.suffix(site(c,t,a)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(c,t,a),call(c,t,a,i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,t,a)),x),spare,m) == B.output(F.result(site(c,t,a),Y.suffix(site(c,t,a)))) : O.Left}:
  +n = P.context(c,t)
  +loc = site(c,t,a)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,t,a,i,q,m),B.sent(Y.caller(n),P.token(a),q,m),connected(c,t,a,i,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,P.token(a),q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
