import Base
import ./DiagnosticRevisit.bend as U
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Record.bend as R
import ./Visit.bend as V
import ./Position.bend as P
import ./Write.bend as O
import ./CallerTarget.bend as T
import ./Target.bend as D
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as M
import ./DiagnosticSites.bend as N
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as A

# Give diagnose the instantiation stack together with its other fields.
# Both procedures use the same token table, including the end column.
def caller(+c: N.Context) -> B.Context:
  +s = N.site(c)
  fields : W.Slot = W.Cell{217n,N.stack(c),V.others(s)}
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),V.message(s),1n}
  B.Origin{record,N.depth(c),N.table(c),N.base(c),N.tokens(c)}

# The caller selects the main position. The stack and remaining fields
# of the program are unchanged, including on the fallback path.
def position(+c: N.Context,+pos: List<&2,Nat>) -> N.Context:
  +s = N.site(c)
  record : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),S.cell(pos,0n),S.cell(pos,1n),S.cell(pos,2n),V.message_at(s),V.message(s),1n}
  N.Chain{record,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def chosen(+c: N.Context,i: Nat) -> N.Context:
  position(c,T.source(N.tokens(c),i))

def aligned(+c: N.Context,+i: Nat) ->
  {B.chosen(caller(c),i) == N.given(chosen(c,i)) : V.Site}:
  {==}

def entered(+c: N.Context,+i: Nat,+q: Nat,+m: Nat) ->
  {B.sent(caller(c),i,q,m) == M.start(N.given(chosen(c,i)),N.depth(chosen(c,i)),q) : W.Locals}:
  %aligned(c,i) : {B.sent(caller(c),i,q,m) == M.start(_,N.depth(c),q) : W.Locals}
  B.entered(caller(c),i,q,m)

def walk(+c: N.Context,ls: W.Locals,+m: Nat) -> W.Locals:
  N.send(c,N.walk(1n+N.depth(c),N.follow(M.guard(ls,m),m),m))

# Every active site continues, including a site at the selected source
# and start. There may be more than eight skipped sites.
def quiet(+c: N.Context,+i: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          +positive: {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool},
          skipped: N.Quiet(chosen(c,i),N.depth(c)),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
          +ok: {P.valid(V.text(N.site(c)),V.sources(N.site(c)),V.source(N.site(chosen(c,i))),V.start(N.site(chosen(c,i)))) == True{} : Bool},
          +room: {Nat.is_le(S.count(V.message(N.site(c))),spare) == True{} : Bool}) ->
  {R.runs(walk(chosen(c,i),B.sent(caller(c),i,q,m),m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),B.line(N.site(chosen(c,i)),x),spare,m) ==
   B.output(N.site(chosen(c,i))) : O.Left}:
  +at = chosen(c,i)
  +s = N.site(at)
  %Equal.sym(W.Locals,B.sent(caller(c),i,q,m),M.start(N.given(at),N.depth(at),q),entered(c,i,q,m)) :
    {R.runs(walk(at,_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  N.recorded(at,q,x,y,spare,m,positive,skipped,small,ok,room)

# Run the emitting branch on those same five arguments. The location
# helper appends its bytes to the text already produced for the note.
def note(+c: N.Context,ls: W.Locals,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Locals:
  opened = N.follow(M.guard(ls,m),m)
  described = F.emit(c,opened,places,m)
  F.send(c,L.finish(M.ran(D.location_args(),described,m),V.text(N.site(c)),ptr,i0,i1,m),m)

def recorded(+c: N.Context,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
             +x: Nat,+y: Nat,+spare: Nat,candidate: F.Candidate(chosen(c,i)),location: F.Success(chosen(c,i),ys),
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             +ok: {P.valid(V.text(N.site(c)),V.sources(N.site(c)),V.source(N.site(chosen(c,i))),V.start(N.site(chosen(c,i)))) == True{} : Bool},
             +room: {Nat.is_le(S.count(F.full(chosen(c,i),ys)),spare) == True{} : Bool}) ->
  {R.runs(note(chosen(c,i),B.sent(caller(c),i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),B.line(N.site(chosen(c,i)),x),spare,m) ==
   B.output(F.result(chosen(c,i),ys)) : O.Left}:
  +at = chosen(c,i)
  +s = N.site(at)
  %Equal.sym(W.Locals,B.sent(caller(c),i,q,m),M.start(N.given(at),N.depth(at),q),entered(c,i,q,m)) :
    {R.runs(note(at,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(F.result(at,ys)) : O.Left}
  F.recorded(at,q,places,ptr,i0,i1,m,ys,x,y,spare,candidate,location,small,ok,room)

# Give the recorded bytes without assuming a successful location answer.
# Only the formatter's published entry condition is required of that call.
def suffix(+c: N.Context) -> List<&2,Nat>:
  A.suffix(L.holding(c),N.id(c,0n))

def formatted(+c: N.Context,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,candidate: F.Candidate(chosen(c,i)),
              allowed: A.Allowed(L.holding(chosen(c,i)),N.id(c,0n),F.prefix(chosen(c,i))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
              +ok: {P.valid(V.text(N.site(c)),V.sources(N.site(c)),V.source(N.site(chosen(c,i))),V.start(N.site(chosen(c,i)))) == True{} : Bool},
              +room: {Nat.is_le(S.count(F.full(chosen(c,i),suffix(chosen(c,i)))),spare) == True{} : Bool}) ->
  {R.runs(note(chosen(c,i),B.sent(caller(c),i,q,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(c))),y),B.line(N.site(chosen(c,i)),x),spare,m) ==
   B.output(F.result(chosen(c,i),suffix(chosen(c,i)))) : O.Left}:
  +at = chosen(c,i)
  recorded(c,i,q,places,ptr,i0,i1,m,suffix(at),x,y,spare,candidate,
    A.rendered(L.holding(at),N.id(at,0n),F.prefix(at),m,allowed),small,ok,room)

def repeated(+c: N.Context,+i: Nat,+j: Nat,+q: Nat,
             +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             ok: U.Entry(chosen(c,i),j,spare)) ->
  U.Goal(chosen(c,i),j,B.sent(caller(c),i,q,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(chosen(c,i),j,B.sent(caller(c),i,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    entered(c,i,q,m),ok)
