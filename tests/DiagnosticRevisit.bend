import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Record.bend as R
import ./Visit.bend as V
import ./Position.bend as P
import ./Write.bend as O
import ./Target.bend as T
import ./DiagnosticBridge.bend as B
import ./DiagnosticSites.bend as N
import ./DiagnosticMessage.bend as D
import ./DiagnosticNote.bend as E
import ./DiagnosticAvailable.bend as H
import ./DiagnosticValue.bend as K
import ./DiagnosticSpelling.bend as A
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticLocation.bend as L
import ./DiagnosticRepeat.bend as Q

# Exactly one active frame emits. Newer frames are skipped before
# the first emission. Older frames may also repeat the emitted token.
def count(c: N.Context,i: Nat) -> Nat:
  Nat.sub(N.depth(c),1n+i)

def Newer(+c: N.Context,+i: Nat) -> Type:
  {N.depth(c) == Nat.add(1n+i,count(c,i)) : Nat} &
  {Cmp.is_le(Z.compare(N.depth(c),0n)) == False{} : Bool} &
  N.Skips(c,1n+i,count(c,i))

def approach(c: N.Context,i: Nat,f: W.Flow,m: Nat) -> W.Flow:
  F.prior(count(c,i),f,m)

def arrived(+c: N.Context,+i: Nat,+q: Nat,+m: Nat,ok: Newer(c,i)) ->
  N.Next(c,1n+i,approach(c,i,N.opening(c,q,m),m)):
  (depth,positive,prior) = ok
  +ls = N.initial(c,q)
  %Equal.sym(W.Flow,N.opening(c,q,m),N.active(c,N.depth(c),ls),N.opened(c,q,m,positive)) :
    N.Next(c,1n+i,approach(c,i,_,m))
  %Equal.sym(Nat,N.depth(c),Nat.add(1n+i,count(c,i)),depth) :
    N.Next(c,1n+i,approach(c,i,N.active(c,_,ls),m))
  F.skipped(1n+i,count(c,i),c,m)(ls,prior)

def label(+c: N.Context,i: Nat) -> K.Label:
  K.named(c,N.decl(c,i))

def prefix(+c: N.Context,i: Nat) -> List<&2,Nat>:
  K.spelling(c,V.message(N.site(c)),label(c,i))

def suffix(+c: N.Context,i: Nat) -> List<&2,Nat>:
  A.suffix(L.holding(c),N.id(c,i))

def full(+c: N.Context,+i: Nat) -> List<&2,Nat>:
  S.concat(prefix(c,i),suffix(c,i))

def version(c: N.Context,i: Nat) -> Nat:
  1n+K.revision(label(c,i))

def published(+c: N.Context,+i: Nat) -> Q.Published:
  Q.Note{N.id(c,i),full(c,i),version(c,i),1n}

def after(+c: N.Context,+i: Nat,ls: W.Locals,+places: E.Images) -> W.Locals:
  E.table(places,E.final(places,N.id(c,i),N.at_token(c,i,ls)))

def fields(+c: N.Context,+i: Nat) -> W.Slot:
  N.kept(N.decl(c,i),N.id(c,i),N.cells(c,i))

def ready(+c: N.Context,+i: Nat,ls: W.Locals,places: E.Images) -> W.Flow:
  L.prepared(c,N.id(c,i),0n,after(c,i,ls,places),prefix(c,i),K.revision(label(c,i)),fields(c,i))

def emit(f: W.Flow,+places: E.Images,+m: Nat) -> W.Flow:
  H.align(E.describe(F.begin(F.tested(f,m),places),m),places)

def described(+c: N.Context,+i: Nat,+ls: W.Locals,+places: E.Images,+m: Nat,
              +positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},ok: F.Emits(c,i)) ->
  {emit(N.active(c,1n+i,ls),places,m) == ready(c,i,ls,places) : W.Flow}:
  (below,inside,low,high,prev,valid,different,covered) = ok
  +end = ready(c,i,ls,places)
  %Equal.sym(W.Flow,F.tested(N.active(c,1n+i,ls),m),F.leaves(c,i,ls),
    F.selected(c,i,ls,m,positive,below,inside,low,high,prev,valid,different)) :
    {H.align(E.describe(F.begin(_,places),m),places) == end : W.Flow}
  K.described(c,places,N.id(c,i),N.at_token(c,i,ls),N.decl(c,i),N.cells(c,i),V.message(N.site(c)),m,covered)

def resume(f: W.Flow) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: W.Run{N.refresh(ls),W.EmptyStack{},st}
    case _: W.Trap{}

def rendered(+c: N.Context,f: W.Flow,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  resume(L.finish(D.ran(T.location_args(),f,m),V.text(N.site(c)),ptr,i0,i1,m))

def carried(+c: N.Context,+i: Nat,ls: W.Locals,places: E.Images) -> W.Locals:
  W.SetAt{6n,W.Long{1n},L.live(c,N.id(c,i),0n,after(c,i,ls,places))}

# Keep prev_tok and all row-copy temporaries through both text
# rendering steps, with no transfer of the old projected row.
def resumed(+c: N.Context,+i: Nat,+ls: W.Locals,+places: E.Images,+xs: List<&2,Nat>,+v: Nat) ->
  {resume(W.Jump{0n,carried(c,i,ls,places),L.store(xs,v,W.Unknown{})}) ==
   Q.active(c,i,Q.Note{N.id(c,i),xs,v,1n},carried(c,i,ls,places)) : W.Flow}:
  {==}

def displayed(+c: N.Context,+i: Nat,+ls: W.Locals,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              allowed: A.Allowed(L.holding(c),N.id(c,i),prefix(c,i))) ->
  {rendered(c,ready(c,i,ls,places),ptr,i0,i1,m) == Q.active(c,i,published(c,i),carried(c,i,ls,places)) : W.Flow}:
  +f = D.ran(T.location_args(),ready(c,i,ls,places),m)
  +live = carried(c,i,ls,places)
  +end = Q.active(c,i,published(c,i),live)
  +note : W.Flow = W.Jump{0n,live,L.store(full(c,i),version(c,i),W.Unknown{})}
  %Equal.sym(W.Flow,L.finish(f,V.text(N.site(c)),ptr,i0,i1,m),note,
    L.continued(c,N.id(c,i),0n,after(c,i,ls,places),prefix(c,i),K.revision(label(c,i)),fields(c,i),ptr,i0,i1,m,suffix(c,i),
      A.rendered(L.holding(c),N.id(c,i),prefix(c,i),m,allowed))) :
    {resume(_) == end : W.Flow}
  resumed(c,i,ls,places,full(c,i),version(c,i))

def exit(+c: N.Context,+i: Nat,f: W.Flow,+m: Nat) -> W.Locals:
  D.handoff_at(version(c,i),N.returns(N.walk(1n+i,f,m)),V.message_at(N.site(c)))

def current(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +j: current(j)

def dispense(+c: N.Context,+i: Nat,+v: Nat,+xs: List<&2,Nat>,+f: W.Flow,+m: Nat,
             end: Q.Finished(c,Q.Note{N.id(c,i),xs,v,1n},f,m)) ->
  {D.handoff_at(v,N.returns(f),V.message_at(N.site(c))) == R.inputs(F.with_text(c,xs)) : W.Locals}:
  (+ls,done) = end
  +a : Q.Published = Q.Note{N.id(c,i),xs,v,1n}
  +args = R.inputs(F.with_text(c,xs))
  %Equal.sym(W.Flow,f,D.ran(T.args(),Q.active(c,0n,a,ls),m),done) :
    {D.handoff_at(v,N.returns(_),V.message_at(N.site(c))) == args : W.Locals}
  %Equal.sym(Bool,Nat.is_eq(v,v),True{},current(v)) :
    {Bool.pick(W.Locals,Bool.and(_,_),args,W.BaseLocals{}) == args : W.Locals}
  {==}

def handed(+c: N.Context,+i: Nat,+ls: W.Locals,+m: Nat,
           sites: Q.Older(c,N.id(c,i),i)) ->
  {exit(c,i,Q.active(c,i,published(c,i),ls),m) == R.inputs(F.with_text(c,full(c,i))) : W.Locals}:
  +a = published(c,i)
  +v = version(c,i)
  dispense(c,i,v,full(c,i),N.walk(1n+i,Q.active(c,i,a,ls),m),m,Q.walked(c,a,i,m)(ls,{==},sites))

def sent(+c: N.Context,+i: Nat,ls: W.Locals,+places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Locals:
  open = N.follow(D.guard(ls,m),m)
  exit(c,i,rendered(c,emit(approach(c,i,open,m),places,m),ptr,i0,i1,m),m)

def Remaining(+c: N.Context,+i: Nat,+spare: Nat) -> Type:
  +s = N.site(c)
  {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool} &
  F.Emits(c,i) & A.Allowed(L.holding(c),N.id(c,i),prefix(c,i)) &
  Q.Older(c,N.id(c,i),i) &
  {Bool.not(Z.high(63n,S.rows(V.rows(s)))) == True{} : Bool} &
  {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool} &
  {Nat.is_le(S.count(full(c,i)),spare) == True{} : Bool}

def Entry(+c: N.Context,+i: Nat,+spare: Nat) -> Type:
  Newer(c,i) & Remaining(c,i,spare)

def Goal(+c: N.Context,+i: Nat,ls: W.Locals,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat,
         x: Nat,y: Nat,spare: Nat) -> Type:
  +s = N.site(c)
  {R.runs(sent(c,i,ls,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) ==
   B.output(F.with_text(c,full(c,i))) : O.Left}

def emitted(+c: N.Context,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
            +x: Nat,+y: Nat,+spare: Nat,reached: N.Next(c,1n+i,approach(c,i,N.opening(c,q,m),m)),
            ok: Remaining(c,i,spare)) ->
  Goal(c,i,D.start(N.given(c),N.depth(c),q),places,ptr,i0,i1,m,x,y,spare):
  (+ls,at) = reached
  (positive,hit,allowed,sites,small,valid,room) = ok
  +first = approach(c,i,N.opening(c,q,m),m)
  +head = ready(c,i,ls,places)
  +start = emit(N.active(c,1n+i,ls),places,m)
  +end = Q.active(c,i,published(c,i),carried(c,i,ls,places))
  +s = N.site(c)
  +result = F.with_text(c,full(c,i))
  +steps : Nat = 1n+Nat.add(S.rows(V.rows(s)),y)
  +line = B.line(s,x)
  %Equal.sym(W.Flow,first,N.active(c,1n+i,ls),at) :
    {R.runs(exit(c,i,rendered(c,emit(_,places,m),ptr,i0,i1,m),m),steps,line,spare,m) == B.output(result) : O.Left}
  %Equal.sym(W.Flow,start,head,described(c,i,ls,places,m,positive,hit)) :
    {R.runs(exit(c,i,rendered(c,_,ptr,i0,i1,m),m),steps,line,spare,m) == B.output(result) : O.Left}
  %Equal.sym(W.Flow,rendered(c,head,ptr,i0,i1,m),end,displayed(c,i,ls,places,ptr,i0,i1,m,allowed)) :
    {R.runs(exit(c,i,_,m),steps,line,spare,m) == B.output(result) : O.Left}
  %Equal.sym(W.Locals,exit(c,i,end,m),R.inputs(result),handed(c,i,carried(c,i,ls,places),m,sites)) :
    {R.runs(_,steps,line,spare,m) == B.output(result) : O.Left}
  R.recorded(result,x,y,spare,m,small,valid,room)

def recorded(+c: N.Context,+i: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,ok: Entry(c,i,spare)) ->
  Goal(c,i,D.start(N.given(c),N.depth(c),q),places,ptr,i0,i1,m,x,y,spare):
  (newer,rest) = ok
  emitted(c,i,q,places,ptr,i0,i1,m,x,y,spare,arrived(c,i,q,m,newer),rest)

def linked(+c: N.Context,+i: Nat,+ls: W.Locals,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
           +x: Nat,+y: Nat,+spare: Nat,entry: {ls == D.start(N.given(c),N.depth(c),q) : W.Locals},ok: Entry(c,i,spare)) ->
  Goal(c,i,ls,places,ptr,i0,i1,m,x,y,spare):
  %Equal.sym(W.Locals,ls,D.start(N.given(c),N.depth(c),q),entry) :
    Goal(c,i,_,places,ptr,i0,i1,m,x,y,spare)
  recorded(c,i,q,places,ptr,i0,i1,m,x,y,spare,ok)
