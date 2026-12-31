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
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O
import ./DiagnosticNamespace.bend as X
import ./DiagnosticMissing.bend as Missing
import ./DiagnosticParser.bend as P
import ./DiagnosticParserLink.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticFailure.bend as F
import ./DiagnosticRevisit.bend as U

def checked() -> W.Code:
  W.Block{J.emit(J.prefix(T.ns_sign()),J.emit(J.prefix(T.ns_past()),T.ns_empty())),
    J.emit(J.prefix(T.ns_row()),J.emit(J.prefix(T.ns_text()),J.emit(J.prefix(T.ns_span()),T.ns_pack())))}

def report() -> W.Code:
  J.emit(J.prefix(T.ns_add()),J.emit(J.prefix(T.ns_suffix()),
    J.emit(J.prefix(T.ns_args()),W.Call{T.ns_target(),3n,T.parser(),T.ns_leave()})))

def split() ->
  {J.emit(J.prefix(T.ns_alloc()),W.Block{J.emit(J.prefix(T.ns_init()),
   J.emit(J.prefix(T.ns_prepare()),W.Block{checked(),report()})),T.ns_restore()}) == T.ns_code() : W.Code} &
  {W.allowance(T.ns_code()) == W.scratch() : Nat}:
  ({==},{==})

# Both channel counts and the initial frame address are still live
# on the normal-return path. There is no other work after the call.
def exits(+a: X.Args,+n: N.Context,+c: P.Cursor) ->
  {T.ns_leave() == W.Step{W.Get{12n},W.Step{W.WriteChannels{},W.End{}}} : W.Code} &
  {T.ns_restore() == W.Step{W.Get{10n},W.Step{W.WriteChannels{},W.Step{W.Get{9n},W.Step{W.WriteFrame{},W.End{}}}}} : W.Code} &
  {W.get(Missing.final(a,n,c),12n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(Missing.final(a,n,c),10n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(Missing.final(a,n,c),9n) == W.Frame{0n} : W.Slot}:
  ({==},{==},Missing.restored(a,n,c,Missing.missing(n,X.index(a)),X.low(X.index(a))))

def message(+n: N.Context,xs: List<&2,Nat>) -> N.Context:
  +s = N.site(n)
  site : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),
    V.more(s),V.sources(s),V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),xs,1n}
  N.Chain{site,N.depth(n),N.stacks(n),N.data(n),N.frames(n),N.table(n),N.base(n),N.tokens(n)}

def context(a: X.Args,+n: N.Context) -> N.Context:
  message(n,Missing.full(a,n))

# Pop the program and the same mutable cursor, plus a view of the
# channel after all three appends. Earlier revisions are unusable.
def handoff(f: W.Flow,q: Nat) -> W.Locals:
  match f:
    case W.Run{_,W.Push{W.Listed{W.TextView{3n}},W.Push{cursor,W.Push{p,W.EmptyStack{}}}},
      W.Stores{W.Revising{W.Listed{W.TextOpen{S.Good{S.Buffer{Nil{},xs}}}},Nil{},3n,W.Frame{0n}},W.Copying{W.Saved{},24n,W.Unknown{}}}}:
      W.SetAt{2n,D.view(q,xs),W.SetAt{1n,cursor,W.SetAt{0n,p,W.BaseLocals{}}}}
    case _: W.BaseLocals{}

def outcome(a: X.Args,n: N.Context,c: P.Cursor,q: Nat,+m: Nat) -> P.Outcome:
  P.parse(handoff(X.send(X.inputs(a,n,c),m),q),m)

def current(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat) ->
  {handoff(W.Run{Missing.final(a,n,c),X.stack(n,c),X.held(Missing.full(a,n),3n)},q) ==
   P.inputs(c,P.program(A.data(context(a,n),q)),P.message(A.data(context(a,n),q))) : W.Locals}:
  {==}

def supplied(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,word: Missing.valid(n,X.index(a))) ->
  {outcome(a,n,c,q,m) == P.called(c,A.data(context(a,n),q),m) : P.Outcome}:
  +sent : W.Flow = W.Run{Missing.final(a,n,c),X.stack(n,c),X.held(Missing.full(a,n),3n)}
  %Equal.sym(W.Flow,X.send(X.inputs(a,n,c),m),sent,Missing.passed(a,n,c,m,word)) :
    {P.parse(handoff(_,q),m) == P.called(c,A.data(context(a,n),q),m) : P.Outcome}
  %Equal.sym(W.Locals,handoff(sent,q),P.inputs(c,P.program(A.data(context(a,n),q)),P.message(A.data(context(a,n),q))),current(a,n,c,q)) :
    {P.parse(_,m) == P.called(c,A.data(context(a,n),q),m) : P.Outcome}
  {==}

def reported(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,
             word: Missing.valid(n,X.index(a)),ok: P.permitted(c)) ->
  {outcome(a,n,c,q,m) == P.branch(c,A.data(context(a,n),q),P.report(c)) : P.Outcome}:
  +d = A.data(context(a,n),q)
  %Equal.sym(P.Outcome,outcome(a,n,c,q,m),P.called(c,d,m),supplied(a,n,c,q,m,word)) :
    {_ == P.branch(c,d,P.report(c)) : P.Outcome}
  P.agreed(c,d,m,ok)

def call(a: X.Args,n: N.Context,c: P.Cursor,q: Nat,+m: Nat) -> W.Locals:
  A.enter(outcome(a,n,c,q,m),m)

def connected(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+m: Nat,word: Missing.valid(n,X.index(a))) ->
  {call(a,n,c,q,m) == A.sent(c,context(a,n),q,m) : W.Locals}:
  +d = A.data(context(a,n),q)
  %Equal.sym(P.Outcome,outcome(a,n,c,q,m),P.called(c,d,m),supplied(a,n,c,q,m,word)) :
    {A.enter(_,m) == A.sent(c,context(a,n),q,m) : W.Locals}
  {==}

def location(a: X.Args,n: N.Context,c: P.Cursor) -> N.Context:
  A.location(c,context(a,n))

def recorded(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             word: Missing.valid(n,X.index(a)),go: A.forwards(c),
             +skip: {Cmp.is_le(Z.compare(N.depth(n),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
             +ok: F.position(N.site(location(a,n,c))),
             +room: {Nat.is_le(S.count(Missing.full(a,n)),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(a,n,c,q,m),m,V.message_at(N.site(n))),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(a,n,c)),x),spare,m) == B.output(N.site(location(a,n,c))) : O.Left}:
  +s = N.site(location(a,n,c))
  +entry = context(a,n)
  %Equal.sym(W.Locals,call(a,n,c,q,m),A.sent(c,entry,q,m),connected(a,n,c,q,m,word)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.recorded(c,entry,q,x,y,spare,m,go,skip,small,ok,room)

def quiet(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          word: Missing.valid(n,X.index(a)),go: A.forwards(c),
          +positive: {Cmp.is_le(Z.compare(N.depth(n),0n)) == False{} : Bool},
          skipped: N.Quiet(location(a,n,c),N.depth(n)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
          +ok: F.position(N.site(location(a,n,c))),
          +room: {Nat.is_le(S.count(Missing.full(a,n)),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(location(a,n,c),call(a,n,c,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
   B.line(N.site(location(a,n,c)),x),spare,m) == B.output(N.site(location(a,n,c))) : O.Left}:
  +loc = location(a,n,c)
  +s = N.site(loc)
  +entry = context(a,n)
  %Equal.sym(W.Locals,call(a,n,c,q,m),A.sent(c,entry,q,m),connected(a,n,c,q,m,word)) :
    {R.runs(Y.walk(loc,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  A.quiet(c,entry,q,x,y,spare,m,go,positive,skipped,small,ok,room)

def formatted(+a: X.Args,+n: N.Context,+c: P.Cursor,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,word: Missing.valid(n,X.index(a)),go: A.forwards(c),
              candidate: First.Candidate(location(a,n,c)),
              allowed: Spelling.Allowed(L.holding(location(a,n,c)),N.id(n,0n),First.prefix(location(a,n,c))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(n))))) == True{} : Bool},
              +ok: F.position(N.site(location(a,n,c))),
              +room: {Nat.is_le(S.count(First.full(location(a,n,c),Y.suffix(location(a,n,c)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(location(a,n,c),call(a,n,c,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(n))),y),
    B.line(N.site(location(a,n,c)),x),spare,m) == B.output(First.result(location(a,n,c),Y.suffix(location(a,n,c)))) : O.Left}:
  +loc = location(a,n,c)
  +s = N.site(loc)
  +entry = context(a,n)
  %Equal.sym(W.Locals,call(a,n,c,q,m),A.sent(c,entry,q,m),connected(a,n,c,q,m,word)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(First.result(loc,Y.suffix(loc))) : O.Left}
  A.formatted(c,entry,q,places,ptr,i0,i1,m,x,y,spare,go,candidate,allowed,small,ok,room)

def repeated(+a: X.Args,+n: N.Context,+c: P.Cursor,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,word: Missing.valid(n,X.index(a)),go: A.forwards(c),
             ok: U.Entry(location(a,n,c),i,spare)) ->
  U.Goal(location(a,n,c),i,call(a,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  +entry = context(a,n)
  %Equal.sym(W.Locals,call(a,n,c,q,m),A.sent(c,entry,q,m),connected(a,n,c,q,m,word)) :
    U.Goal(location(a,n,c),i,_,places,ptr,i0,i1,m,x,y,spare)
  A.repeated(c,entry,i,q,places,ptr,i0,i1,m,x,y,spare,go,ok)

def interleaved(+mark: Run.Marks,+a: X.Args,+n: N.Context,+c: P.Cursor,+base: Nat,+sites: Nat,+q: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
                +x: Nat,+y: Nat,+spare: Nat,word: Missing.valid(n,X.index(a)),go: A.forwards(c),
                ok: Run.Valid(mark,location(a,n,c),base,sites,spare)) ->
  Run.Recorded(mark,location(a,n,c),base,sites,call(a,n,c,q,m),places,ptr,i0,i1,m,x,y,spare):
  +entry = context(a,n)
  %Equal.sym(W.Locals,call(a,n,c,q,m),A.sent(c,entry,q,m),connected(a,n,c,q,m,word)) :
    Run.Recorded(mark,location(a,n,c),base,sites,_,places,ptr,i0,i1,m,x,y,spare)
  A.interleaved(mark,c,entry,base,sites,q,places,ptr,i0,i1,m,x,y,spare,go,ok)
