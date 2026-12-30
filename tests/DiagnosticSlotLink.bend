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
import ./DiagnosticSlot.bend as P
import ./DiagnosticSlotOwner.bend as Slot
import ./DiagnosticReferenceAddress.bend as H
import ./DiagnosticReferenceCache.bend as Q

# The program passed to diagnose contains the same node table,
# type table and cached properties checked by the slot caller.
def scope(+z: Slot.Input) -> N.Context:
  +c = Q.context(Slot.with_types(z),Slot.tables(z))
  +s = N.site(c)
  entry : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.slot_text(),1n}
  N.Chain{entry,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def token(+z: Slot.Input) -> Nat:
  H.position(Slot.tables(z),Slot.node(z))

def site(+z: Slot.Input) -> N.Context:
  Y.chosen(scope(z),token(z))

def call(+z: Slot.Input,+m: Nat) -> W.Locals:
  A.follow(A.sent(P.passed(z,m)),m)

def connected(+z: Slot.Input,+m: Nat,go: P.sends(z)) ->
  {call(z,m) == B.sent(Y.caller(scope(z)),token(z),Slot.image(z),m) : W.Locals}:
  %Equal.sym(W.Flow,P.passed(z,m),P.handoff(z),P.chosen(z,m,go)) :
    {A.follow(A.sent(_),m) == B.sent(Y.caller(scope(z)),token(z),Slot.image(z),m) : W.Locals}
  {==}

def entered(+z: Slot.Input,+m: Nat,
            go: P.sends(z)) ->
  {call(z,m) == D.start(N.given(site(z)),N.depth(Slot.context(z)),Slot.image(z)) : W.Locals}:
  +n = scope(z)
  %Equal.sym(W.Locals,call(z,m),B.sent(Y.caller(n),token(z),Slot.image(z),m),connected(z,m,go)) :
    {_ == D.start(N.given(site(z)),N.depth(Slot.context(z)),Slot.image(z)) : W.Locals}
  Y.entered(n,token(z),Slot.image(z),m)

def recorded(+z: Slot.Input,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             go: P.sends(z),+skip: {Cmp.is_le(Z.compare(N.depth(Slot.context(z)),0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(Slot.context(z)))))) == True{} : Bool},
             +ok: A.position(N.site(site(z))),+room: {Nat.is_le(S.count(T.slot_text()),spare) == True{} : Bool}) ->
  {R.runs(B.run(call(z,m),m,V.message_at(N.site(Slot.context(z)))),1n+Nat.add(S.rows(V.rows(N.site(Slot.context(z)))),y),
    B.line(N.site(site(z)),x),spare,m) == B.output(N.site(site(z))) : O.Left}:
  +s = N.site(site(z))
  +n = scope(z)
  %Equal.sym(W.Locals,call(z,m),B.sent(Y.caller(n),token(z),Slot.image(z),m),connected(z,m,go)) :
    {R.runs(B.run(_,m,V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  B.recorded(Y.caller(n),token(z),Slot.image(z),x,y,spare,m,skip,small,ok,room)

def repeated(+z: Slot.Input,+visits: Nat,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             go: P.sends(z),ok: U.Entry(site(z),visits,spare)) ->
  U.Goal(site(z),visits,call(z,m),places,ptr,i0,i1,m,x,y,spare):
  U.linked(site(z),visits,call(z,m),Slot.image(z),places,ptr,i0,i1,m,x,y,spare,entered(z,m,go),ok)

def interleaved(+mark: Run.Marks,+z: Slot.Input,+base: Nat,+sites: Nat,
                +places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                go: P.sends(z),ok: Run.Valid(mark,site(z),base,sites,spare)) ->
  Run.Recorded(mark,site(z),base,sites,call(z,m),places,ptr,i0,i1,m,x,y,spare):
  Run.linked(mark,site(z),base,sites,call(z,m),Slot.image(z),places,ptr,i0,i1,m,x,y,spare,entered(z,m,go),ok)

def quiet(+z: Slot.Input,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
          go: P.sends(z),+positive: {Cmp.is_le(Z.compare(N.depth(Slot.context(z)),0n)) == False{} : Bool},
          skipped: N.Quiet(site(z),N.depth(Slot.context(z))),
          +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(Slot.context(z)))))) == True{} : Bool},
          +ok: A.position(N.site(site(z))),+room: {Nat.is_le(S.count(T.slot_text()),spare) == True{} : Bool}) ->
  {R.runs(Y.walk(site(z),call(z,m),m),1n+Nat.add(S.rows(V.rows(N.site(Slot.context(z)))),y),
    B.line(N.site(site(z)),x),spare,m) == B.output(N.site(site(z))) : O.Left}:
  +n = scope(z)
  +s = N.site(site(z))
  %Equal.sym(W.Locals,call(z,m),B.sent(Y.caller(n),token(z),Slot.image(z),m),connected(z,m,go)) :
    {R.runs(Y.walk(site(z),_,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) == B.output(s) : O.Left}
  Y.quiet(n,token(z),Slot.image(z),x,y,spare,m,positive,skipped,small,ok,room)

def formatted(+z: Slot.Input,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,go: P.sends(z),candidate: F.Candidate(site(z)),
              allowed: Spelling.Allowed(L.holding(site(z)),N.id(Slot.context(z),0n),F.prefix(site(z))),
              +small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(Slot.context(z)))))) == True{} : Bool},
              +ok: A.position(N.site(site(z))),
              +room: {Nat.is_le(S.count(F.full(site(z),Y.suffix(site(z)))),spare) == True{} : Bool}) ->
  {R.runs(Y.note(site(z),call(z,m),places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(N.site(Slot.context(z)))),y),
    B.line(N.site(site(z)),x),spare,m) == B.output(F.result(site(z),Y.suffix(site(z)))) : O.Left}:
  +n = scope(z)
  +loc = site(z)
  +s = N.site(loc)
  %Equal.sym(W.Locals,call(z,m),B.sent(Y.caller(n),token(z),Slot.image(z),m),connected(z,m,go)) :
    {R.runs(Y.note(loc,_,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),
       B.line(s,x),spare,m) == B.output(F.result(loc,Y.suffix(loc))) : O.Left}
  Y.formatted(n,token(z),Slot.image(z),places,ptr,i0,i1,m,x,y,spare,candidate,allowed,small,ok,room)
