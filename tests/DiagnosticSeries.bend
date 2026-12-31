import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Visit.bend as V
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticNote.bend as E
import ./DiagnosticAvailable.bend as H
import ./DiagnosticValue.bend as K
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticRepeat.bend as Q
import ./DiagnosticRevisit.bend as U
import ./DiagnosticLocation.bend as L
import ./DiagnosticSpelling.bend as A

# A further note must differ from the last emitted token and point
# away from the main diagnostic in source or start.
def Emits(+c: N.Context,+i: Nat,+a: Q.Published) -> Type:
  {Q.full(a) == False{} : Bool} &
  {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool} &
  {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool} &
  {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool} &
  {N.low(c,i) == False{} : Bool} & {N.high(c,i) == False{} : Bool} &
  {Q.same(c,i,a) == False{} : Bool} &
  {Nat.is_lt(N.id(c,i),S.rows(N.tokens(c))) == True{} : Bool} &
  {Bool.or(N.different_source(c,i),N.different_start(c,i)) == True{} : Bool}

def leaves(+c: N.Context,+i: Nat,+a: Q.Published,ls: W.Locals) -> W.Flow:
  W.Jump{0n,Q.token(c,i,a,ls),Q.saved(c,i,a)}

def chosen(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+m: Nat,
           valid: {Nat.is_lt(N.id(c,i),S.rows(N.tokens(c))) == True{} : Bool},
           different: {Bool.or(N.different_source(c,i),N.different_start(c,i)) == True{} : Bool}) ->
  {N.place(W.Jump{0n,Q.visited(c,i,a,ls),Q.row(c,i,a)},m) == leaves(c,i,a,ls) : W.Flow}:
  +entry : W.Flow = W.Run{Q.visited(c,i,a,ls),W.EmptyStack{},Q.row(c,i,a)}
  +next = Q.found(c,i,a,ls)
  +end = leaves(c,i,a,ls)
  +in_range = Nat.is_lt(N.id(c,i),S.rows(N.tokens(c)))
  %Equal.sym(W.Flow,N.ran(T.read_token(),entry,m),Bool.pick(W.Flow,in_range,next,W.Trap{}),Q.copied(c,i,a,ls,m)) :
    {N.ran(T.same_place(),_,m) == end : W.Flow}
  %Equal.sym(Bool,in_range,True{},valid) :
    {N.ran(T.same_place(),Bool.pick(W.Flow,_,next,W.Trap{}),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.ran(T.same_place(),next,m),N.position(c,i,Q.token(c,i,a,ls),Q.saved(c,i,a)),Q.compared(c,i,a,ls,m)) :
    {_ == end : W.Flow}
  F.chosen(N.different_source(c,i),N.different_start(c,i),end,W.Jump{1n,Q.token(c,i,a,ls),Q.saved(c,i,a)},different)

def frame(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+m: Nat,ok: Emits(c,i,a)) ->
  {F.tested(Q.active(c,1n+i,a,ls),m) == leaves(c,i,a,ls) : W.Flow}:
  (room,positive,below,inside,low,high,prev,valid,different) = ok
  +start = Q.active(c,1n+i,a,ls)
  +end = leaves(c,i,a,ls)
  %Equal.sym(W.Flow,D.ran(T.countdown(),start,m),start,Q.visits(c,i,a,ls,m,positive,room)) :
    {N.place(N.select(_,m),m) == end : W.Flow}
  %Equal.sym(W.Flow,N.select(start,m),Q.filtered(c,i,a,ls),Q.selected(c,i,a,ls,m,below,inside)) :
    {N.place(_,m) == end : W.Flow}
  %Equal.sym(Bool,N.low(c,i),False{},low) :
    {N.place(Q.choice(_,N.high(c,i),Q.same(c,i,a),c,i,a,ls),m) == end : W.Flow}
  %Equal.sym(Bool,N.high(c,i),False{},high) :
    {N.place(Q.choice(False{},_,Q.same(c,i,a),c,i,a,ls),m) == end : W.Flow}
  %Equal.sym(Bool,Q.same(c,i,a),False{},prev) :
    {N.place(Q.choice(False{},False{},_,c,i,a,ls),m) == end : W.Flow}
  chosen(c,i,a,ls,m,valid,different)

def prefix(+c: N.Context,i: Nat,a: Q.Published) -> List<&2,Nat>:
  K.spelling(c,Q.text(a),U.label(c,i))

def version(c: N.Context,i: Nat,a: Q.Published) -> Nat:
  K.advance(Q.version(a),U.label(c,i))

def after(+c: N.Context,+i: Nat,a: Q.Published,ls: W.Locals,+places: E.Images) -> W.Locals:
  E.table(places,E.final(places,N.id(c,i),Q.token(c,i,a,ls)))

def ready(+c: N.Context,+i: Nat,+a: Q.Published,ls: W.Locals,places: E.Images) -> W.Flow:
  L.prepared(c,N.id(c,i),Q.shown(a),after(c,i,a,ls,places),prefix(c,i,a),version(c,i,a),U.fields(c,i))

def label(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+places: E.Images,+m: Nat,
          covered: K.Covered(c,N.decl(c,i))) ->
  {H.align(E.describe(F.begin(leaves(c,i,a,ls),places),m),places) == ready(c,i,a,ls,places) : W.Flow}:
  match a:
    case Q.Note{+t,+xs,+v,+n}:
      +state : Q.Published = Q.Note{t,xs,v,n}
      K.describe(v,c,places,N.id(c,i),Q.token(c,i,state,ls),N.decl(c,i),N.cells(c,i),xs,m,covered)

# Each quoted identifier adds two more revisions than an unquoted
# label. The linked location formatter advances the result once more.
def following(+c: N.Context,+i: Nat,+a: Q.Published) -> Q.Published:
  Q.Note{N.id(c,i),S.concat(prefix(c,i,a),U.suffix(c,i)),1n+version(c,i,a),S.sum(64n,Q.shown(a),1n)}

def carried(+c: N.Context,+i: Nat,+a: Q.Published,ls: W.Locals,places: E.Images) -> W.Locals:
  W.SetAt{6n,W.Long{S.sum(64n,Q.shown(a),1n)},L.live(c,N.id(c,i),Q.shown(a),after(c,i,a,ls,places))}

def displayed(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              allowed: A.Allowed(L.holding(c),N.id(c,i),prefix(c,i,a))) ->
  {U.rendered(c,ready(c,i,a,ls,places),ptr,i0,i1,m) ==
   Q.active(c,i,following(c,i,a),carried(c,i,a,ls,places)) : W.Flow}:
  +f = D.ran(T.location_args(),ready(c,i,a,ls,places),m)
  +live = carried(c,i,a,ls,places)
  +note : W.Flow = W.Jump{0n,live,L.store(S.concat(prefix(c,i,a),U.suffix(c,i)),1n+version(c,i,a),W.Unknown{})}
  %Equal.sym(W.Flow,L.finish(f,V.text(N.site(c)),ptr,i0,i1,m),note,
    L.continued(c,N.id(c,i),Q.shown(a),after(c,i,a,ls,places),prefix(c,i,a),version(c,i,a),U.fields(c,i),ptr,i0,i1,m,
      U.suffix(c,i),A.rendered(L.holding(c),N.id(c,i),prefix(c,i,a),m,allowed))) :
    {U.resume(_) == Q.active(c,i,following(c,i,a),live) : W.Flow}
  {==}

def Step(+c: N.Context,+i: Nat,+a: Q.Published) -> Type:
  Emits(c,i,a) & K.Covered(c,N.decl(c,i)) & A.Allowed(L.holding(c),N.id(c,i),prefix(c,i,a))

def run(c: N.Context,f: W.Flow,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  U.rendered(c,U.emit(f,places,m),ptr,i0,i1,m)

# After the first emission the same target code must also handle
# continues. Dispatch on the actual jump produced by the token tests.
def finish(c: N.Context,f: W.Flow,+places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}:
      label = H.align(E.describe(F.begin(W.Jump{0n,ls,st},places),m),places)
      U.rendered(c,label,ptr,i0,i1,m)
    case other: N.back(other)

def visit(c: N.Context,f: W.Flow,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  finish(c,F.tested(f,m),places,ptr,i0,i1,m)

def next(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
         ok: Step(c,i,a)) ->
  {visit(c,Q.active(c,1n+i,a,ls),places,ptr,i0,i1,m) ==
   Q.active(c,i,following(c,i,a),carried(c,i,a,ls,places)) : W.Flow}:
  (site,covered,allowed) = ok
  +entry = Q.active(c,1n+i,a,ls)
  +end = Q.active(c,i,following(c,i,a),carried(c,i,a,ls,places))
  +here = leaves(c,i,a,ls)
  %Equal.sym(W.Flow,F.tested(entry,m),here,frame(c,i,a,ls,m,site)) :
    {finish(c,_,places,ptr,i0,i1,m) == end : W.Flow}
  %Equal.sym(W.Flow,H.align(E.describe(F.begin(here,places),m),places),ready(c,i,a,ls,places),label(c,i,a,ls,places,m,covered)) :
    {U.rendered(c,_,ptr,i0,i1,m) == end : W.Flow}
  displayed(c,i,a,ls,places,ptr,i0,i1,m,allowed)
