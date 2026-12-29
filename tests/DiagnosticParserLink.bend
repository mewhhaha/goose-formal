import Base
import ./DiagnosticRun.bend as Run
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Record.bend as R
import ./Visit.bend as V
import ./Write.bend as O
import ./Target.bend as T
import ./CallerTarget.bend as C
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticFailure.bend as A
import ./DiagnosticBody.bend as H
import ./DiagnosticParser.bend as P
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as Spelling
import ./DiagnosticRevisit.bend as U

# Only the fallthrough at the end of the inner block reaches diagnose.
# The two skips instead run the final branch and leave the outer block.
def split() ->
  {W.Block{J.emit(J.prefix(T.parser_mark()),
     W.Block{J.emit(J.prefix(T.parser_tentative()),
       J.emit(J.prefix(T.parser_fatal()),
         J.emit(J.prefix(T.parser_stop()),
           J.emit(J.prefix(T.parser_forward()),W.Call{T.diagnose(),3n,C.code(),W.End{}})))),T.parser_return()}),
     W.End{}} == T.parser() : W.Code}:
  {==}

# The cursor and its token view are separate from the program and its
# token table. A cursor position inside the first may fail either bound
# in the second. diagnose computes the position using the program alone.
def data(+n: N.Context,q: Nat) -> P.Call:
  P.Report{V.owner(N.site(n)),H.owner(B.program(Y.caller(n))),q,V.message(N.site(n))}

def enter(f: P.Outcome,m: Nat) -> W.Locals:
  match f:
    case P.Calling{args,W.Editing{W.Saved{},_}}: A.follow(args,m)
    case _: W.BaseLocals{}

def sent(c: P.Cursor,n: N.Context,q: Nat,+m: Nat) -> W.Locals:
  enter(P.called(c,data(n,q),m),m)

def forwards(+c: P.Cursor) -> Type:
  P.permitted(c) & {P.report(c) == S.bit(True{}) : S.Value}

def connected(+c: P.Cursor,+n: N.Context,+q: Nat,+m: Nat,go: forwards(c)) ->
  {sent(c,n,q,m) == B.sent(Y.caller(n),P.position(c),q,m) : W.Locals}:
  (ok,yes) = go
  +d = data(n,q)
  %Equal.sym(P.Outcome,P.called(c,d,m),P.Calling{P.stack(c,d),P.written(c)},P.passed(c,d,m,ok,yes)) :
    {enter(_,m) == B.sent(Y.caller(n),P.position(c),q,m) : W.Locals}
  {==}

def location(c: P.Cursor,n: N.Context) -> N.Context:
  Y.chosen(n,P.position(c))

def entered(+c: P.Cursor,+n: N.Context,+q: Nat,+m: Nat,go: forwards(c)) ->
  {sent(c,n,q,m) == D.start(N.given(location(c,n)),N.depth(location(c,n)),q) : W.Locals}:
  %Equal.sym(W.Locals,sent(c,n,q,m),B.sent(Y.caller(n),P.position(c),q,m),connected(c,n,q,m,go)) :
    {_ == D.start(N.given(location(c,n)),N.depth(location(c,n)),q) : W.Locals}
  Y.entered(n,P.position(c),q,m)

def recorded(+c: P.Cursor,+n: N.Context,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: forwards(c),+skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: A.position(N.site(location(c,n))),
             +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool}) ->
  {R.runs(B.run(sent(c,n,q,m),m,V.message_at(N.site(n))),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(c,n)),x),spare,m) == B.output(N.site(location(c,n))) : O.Left}:
  +s = N.site(location(c,n))
  %Equal.sym(W.Locals,sent(c,n,q,m),B.sent(Y.caller(n),P.position(c),q,m),connected(c,n,q,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),P.position(c),q,x,y,spare,m,skip,small,ok,room)

def quiet(+c: P.Cursor,+n: N.Context,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: forwards(c),+positive: {Cmp.is_le(Z.compare(N.depth(n),0n)) == False{} : Bool},
          skipped: N.Quiet(location(c,n),N.depth(n)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
          +ok: A.position(N.site(location(c,n))),
          +room: {Nat.is_le(S.count(V.message(N.site(n))),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(c,n),sent(c,n,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
   B.line(N.site(location(c,n)),x),spare,m) == B.output(N.site(location(c,n))) : O.Left}:
  +s = N.site(location(c,n))
  %Equal.sym(W.Locals,sent(c,n,q,m),B.sent(Y.caller(n),P.position(c),q,m),connected(c,n,q,m,go)) :
    {R.runs(Y.walk(location(c,n),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,P.position(c),q,x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+c: P.Cursor,+n: N.Context,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: forwards(c),candidate: F.Candidate(location(c,n)),
              allowed: Spelling.Allowed(L.holding(location(c,n)),N.id(n,0n),F.prefix(location(c,n))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
              +ok: A.position(N.site(location(c,n))),
              +room: {Nat.is_le(S.count(F.full(location(c,n),Y.suffix(location(c,n)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(c,n),sent(c,n,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(c,n)),x),spare,m) == B.output(F.result(location(c,n),Y.suffix(location(c,n)))) : O.Left}:
  +loc = location(c,n)
  +s = N.site(loc)
  %Equal.sym(W.Locals,sent(c,n,q,m),B.sent(Y.caller(n),P.position(c),q,m),connected(c,n,q,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,P.position(c),q,places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)

def repeated(+c: P.Cursor,+n: N.Context,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,go: forwards(c),ok: U.Entry(location(c,n),i,spare)) ->
  U.Goal(location(c,n),i,sent(c,n,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(location(c,n),i,sent(c,n,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,n,q,m,go),ok)

def interleaved(+mark: Run.Marks,+c: P.Cursor,+n: N.Context,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
                +x: Nat,+y: Nat,+spare: Nat,go: forwards(c),ok: Run.Valid(mark,location(c,n),base,sites,spare)) ->
  Run.Recorded(mark,location(c,n),base,sites,sent(c,n,q,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,location(c,n),base,sites,sent(c,n,q,m),q,places,ptr,i0,i1,m,x,y,spare,entered(c,n,q,m,go),ok)
