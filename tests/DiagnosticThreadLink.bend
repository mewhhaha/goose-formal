import Base
import ./Bits.bend as Bits
import ./Goose.bend as G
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
import ./ThreadSource.bend as Q

def token(ns: H.Table,i: Nat) -> Nat:
  Bits.extend(31n,32n,H.field(H.rows(ns),i,3n))

def site(c: N.Context,+ns: H.Table,ss: H.Table,i: Nat) -> N.Context:
  Y.chosen(H.context(c,ns,ss),token(ns,i))

def call(c: N.Context,ns: H.Table,ss: H.Table,i: Nat,j: Nat,q: Nat,+m: Nat) -> W.Locals:
  A.follow(H.passed(H.inputs(c,ns,ss,i,j,q),m),m)

def connected(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
              +go: H.sends(H.rows(ns),H.rows(ss),i,j)) ->
  {call(c,ns,ss,i,j,q,m) == B.sent(Y.caller(H.context(c,ns,ss)),token(ns,i),q,m) : W.Locals}:
  +xs = H.rows(ns)
  +ys = H.rows(ss)
  +args = G.eval(Q.tree(),Q.inputs(xs,ys,i,j),S.Exact{})
  +p = H.program(c,ns,ss)
  +out = B.sent(Y.caller(H.context(c,ns,ss)),token(ns,i),q,m)
  %Equal.sym(W.Stack,H.passed(H.inputs(c,ns,ss,i,j,q),m),A.operands(args,p,q),H.delivered(c,ns,ss,i,j,q,m,go)) :
    {A.follow(_,m) == out : W.Locals}
  %Equal.sym(S.Value,args,A.report(A.selected(xs,i),T.thread_text()),H.source(xs,ys,i,j,go)) :
    {A.follow(A.operands(_,p,q),m) == out : W.Locals}
  {==}

def entered(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+m: Nat,
            go: H.sends(H.rows(ns),H.rows(ss),i,j)) ->
  {call(c,ns,ss,i,j,q,m) == D.start(N.given(site(c,ns,ss,i)),N.depth(c),q) : W.Locals}:
  +n = H.context(c,ns,ss)
  %Equal.sym(W.Locals,call(c,ns,ss,i,j,q,m),B.sent(Y.caller(n),token(ns,i),q,m),connected(c,ns,ss,i,j,q,m,go)) :
    {_ == D.start(N.given(site(c,ns,ss,i)),N.depth(c),q) : W.Locals}
  Y.entered(n,token(ns,i),q,m)

def recorded(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: H.sends(H.rows(ns),H.rows(ss),i,j),+skip: {Cmp.is_le(Z.compare(N.depth(c),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: A.position(N.site(site(c,ns,ss,i))),+room: {Nat.is_le(S.count(T.thread_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(c,ns,ss,i,j,q,m),m,V.message_at(N.site(c))),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,ns,ss,i)),x),spare,m) == B.output(N.site(site(c,ns,ss,i))) : O.Left}:
  +s = N.site(site(c,ns,ss,i))
  +n = H.context(c,ns,ss)
  %Equal.sym(W.Locals,call(c,ns,ss,i,j,q,m),B.sent(Y.caller(n),token(ns,i),q,m),connected(c,ns,ss,i,j,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),token(ns,i),q,x,y,spare,m,skip,small,ok,room)

def repeated(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+k: Nat,+q: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: H.sends(H.rows(ns),H.rows(ss),i,j),ok: U.Entry(site(c,ns,ss,i),k,spare)) ->
  U.Goal(site(c,ns,ss,i),k,call(c,ns,ss,i,j,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(c,ns,ss,i),k,call(c,ns,ss,i,j,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,ns,ss,i,j,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: H.sends(H.rows(ns),H.rows(ss),i,j),ok: Run.Valid(mark,site(c,ns,ss,i),base,sites,spare)) ->
  Run.Recorded(mark,site(c,ns,ss,i),base,sites,call(c,ns,ss,i,j,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(c,ns,ss,i),base,sites,call(c,ns,ss,i,j,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,ns,ss,i,j,q,m,go),ok)

def quiet(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: H.sends(H.rows(ns),H.rows(ss),i,j),+positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(site(c,ns,ss,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: A.position(N.site(site(c,ns,ss,i))),+room: {Nat.is_le(S.count(T.thread_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(c,ns,ss,i),call(c,ns,ss,i,j,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,ns,ss,i)),x),spare,m) == B.output(N.site(site(c,ns,ss,i))) : O.Left}:
  +n = H.context(c,ns,ss)
  +s = N.site(site(c,ns,ss,i))
  %Equal.sym(W.Locals,call(c,ns,ss,i,j,q,m),B.sent(Y.caller(n),token(ns,i),q,m),connected(c,ns,ss,i,j,q,m,go)) :
    {R.runs(Y.walk(site(c,ns,ss,i),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,token(ns,i),q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: N.Context,+ns: H.Table,+ss: H.Table,+i: Nat,+j: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: H.sends(H.rows(ns),H.rows(ss),i,j),candidate: F.Candidate(site(c,ns,ss,i)),
              allowed: Spelling.Allowed(L.holding(site(c,ns,ss,i)),N.id(c,0n),F.prefix(site(c,ns,ss,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: A.position(N.site(site(c,ns,ss,i))),
              +room: {Nat.is_le(S.count(F.full(site(c,ns,ss,i),Y.suffix(site(c,ns,ss,i)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(c,ns,ss,i),call(c,ns,ss,i,j,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),
    B.line(N.site(site(c,ns,ss,i)),x),spare,m) == B.output(F.result(site(c,ns,ss,i),Y.suffix(site(c,ns,ss,i)))) : O.Left}:
  +n = H.context(c,ns,ss)
  +loc = site(c,ns,ss,i)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(c,ns,ss,i,j,q,m),B.sent(Y.caller(n),token(ns,i),q,m),connected(c,ns,ss,i,j,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,token(ns,i),q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
