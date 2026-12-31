import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as Target
import ./Record.bend as R
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticRepeat.bend as Q
import ./DiagnosticRevisit.bend as U
import ./DiagnosticSeries.bend as T
import ./DiagnosticBoundary.bend as L

# A source-side prediction per visited index. Both alternatives need
# the precise frame and token guards. No prediction enters T.visit.
def Skip(+c: N.Context,+i: Nat,+a: Q.Published) -> Type:
  {Q.full(a) == False{} : Bool} &
  {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool} &
  {Nat.is_ge(i,S.rows(N.frames(c))) == False{} : Bool} &
  {Nat.is_lt(i,S.rows(N.frames(c))) == True{} : Bool} &
  N.Skip(N.low(c,i),N.high(c,i),Q.same(c,i,a),c,i)

def Need(emit: Bool,c: N.Context,i: Nat,a: Q.Published) -> Type:
  match emit:
    case True{}: T.Step(c,i,a)
    case False{}: Skip(c,i,a)

def after(emit: Bool,c: N.Context,i: Nat,a: Q.Published) -> Q.Published:
  match emit:
    case True{}: T.following(c,i,a)
    case False{}: a

def continued(+c: N.Context,+i: Nat,+a: Q.Published,+f: W.Flow,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              ok: Q.Continued(c,i,a,f)) ->
  Q.More(c,i,a,T.finish(c,f,places,ptr,i0,i1,m)):
  (+ls,+fields,hit,back) = ok
  %Equal.sym(W.Flow,f,W.Jump{1n,ls,Q.stored(a,fields)},hit) :
    Q.More(c,i,a,T.finish(c,_,places,ptr,i0,i1,m))
  (ls,back)

def skipped(+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
            ok: Skip(c,i,a)) ->
  Q.More(c,i,a,T.visit(c,Q.active(c,1n+i,a,ls),places,ptr,i0,i1,m)):
  (room,positive,below,inside,skip) = ok
  +start = Q.active(c,1n+i,a,ls)
  +end = Q.filtered(c,i,a,ls)
  %Equal.sym(W.Flow,D.ran(Target.countdown(),start,m),start,Q.visits(c,i,a,ls,m,positive,room)) :
    Q.More(c,i,a,T.finish(c,N.place(N.select(_,m),m),places,ptr,i0,i1,m))
  %Equal.sym(W.Flow,N.select(start,m),end,Q.selected(c,i,a,ls,m,below,inside)) :
    Q.More(c,i,a,T.finish(c,N.place(_,m),places,ptr,i0,i1,m))
  continued(c,i,a,N.place(end,m),places,ptr,i0,i1,m,
    Q.branch(N.low(c,i),N.high(c,i),Q.same(c,i,a),c,i,a,ls,m,skip))

def advanced(+emit: Bool,+c: N.Context,+i: Nat,+a: Q.Published,+ls: W.Locals,+places: E.Images,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,ok: Need(emit,c,i,a)) ->
  Q.More(c,i,after(emit,c,i,a),T.visit(c,Q.active(c,1n+i,a,ls),places,ptr,i0,i1,m)):
  match emit:
    case True{}: (T.carried(c,i,a,ls,places),T.next(c,i,a,ls,places,ptr,i0,i1,m,ok))
    case False{}: skipped(c,i,a,ls,places,ptr,i0,i1,m,ok)

# Exhaustion needs no count premise. To leave any earlier rows
# unvisited, the accumulated output must already have eight notes.
def Done(base: Nat,a: Q.Published) -> Type:
  match base:
    case 0n: Unit
    case 1n+i: {Q.shown(a) == 8n : Nat}

def enough(+base: Nat,+a: Q.Published,count: {Q.shown(a) == 8n : Nat}) -> Done(base,a):
  match base:
    case 0n: Unit{}
    case 1n+i: count

def complete(+base: Nat,+a: Q.Published,+c: N.Context,+ls: W.Locals,+m: Nat,done: Done(base,a)) ->
  {L.send(c,base,Q.version(a),Q.active(c,base,a,ls),m) == R.inputs(F.with_text(c,Q.text(a))) : W.Locals}:
  match base a:
    case 0n Q.Note{+t,+xs,+v,+n}:
      +args = R.inputs(F.with_text(c,xs))
      %Equal.sym(Bool,Nat.is_eq(v,v),True{},U.current(v)) :
        {Bool.pick(W.Locals,Bool.and(_,_),args,W.BaseLocals{}) == args : W.Locals}
      {==}
    case 1n+ +i Q.Note{+t,+xs,+v,+n}:
      %Equal.sym(Nat,n,8n,done) :
        {L.send(c,1n+i,v,Q.active(c,1n+i,Q.Note{t,xs,v,_},ls),m) == R.inputs(F.with_text(c,xs)) : W.Locals}
      L.handed(c,1n+i,t,ls,xs,v,m)
