import Base
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Record.bend as R
import ./Visit.bend as V
import ./Position.bend as P
import ./Write.bend as O
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticNote.bend as E
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticRepeat.bend as Q
import ./DiagnosticRevisit.bend as U
import ./DiagnosticBoundary.bend as L
import ./DiagnosticPositive.bend as C
import ./DiagnosticSeries.bend as T
import ./DiagnosticVisits.bend as J
import ./DiagnosticLocation.bend as X
import ./DiagnosticSpelling.bend as Y

# The source can mark each visited frame, starting at base, as
# emitting or skipped. The target loop never inspects these marks.
type Marks is Data:
  All{}
  Site{emit: Bool,rest: Marks}

def pick(mark: Marks,j: Nat) -> Bool:
  match mark j:
    case All{} _: True{}
    case Site{emit,_} 0n: emit
    case Site{_,rest} 1n+n: pick(rest,n)

def Series(+mark: Marks,+c: N.Context,+base: Nat,n: Nat,+a: Q.Published) -> Type:
  match n:
    case 0n: Unit
    case 1n+ +j:
      +i = Nat.add(base,j)
      J.Need(pick(mark,j),c,i,a) & Series(mark,c,base,j,J.after(pick(mark,j),c,i,a))

def result(+mark: Marks,+c: N.Context,+base: Nat,n: Nat,a: Q.Published) -> Q.Published:
  match n:
    case 0n: a
    case 1n+ +j: result(mark,c,base,j,J.after(pick(mark,j),c,Nat.add(base,j),a))

def more(+c: N.Context,n: Nat,f: W.Flow,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat) -> W.Flow:
  match n:
    case 0n: f
    case 1n+j: more(c,j,T.visit(c,f,places,ptr,i0,i1,m),places,ptr,i0,i1,m)

def Goal(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,+a: Q.Published,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat) -> Type:
  +b = result(mark,c,base,n,a)
  @+ls: W.Locals -> @ok: Series(mark,c,base,n,a) -> @count: J.Done(base,b) ->
  {L.send(c,base,Q.version(b),more(c,n,Q.active(c,Nat.add(base,n),a,ls),places,ptr,i0,i1,m),m) ==
   R.inputs(F.with_text(c,Q.text(b))) : W.Locals}

def final(+c: N.Context,+base: Nat,+a: Q.Published,+ls: W.Locals,+m: Nat,count: J.Done(base,a)) ->
  {L.send(c,base,Q.version(a),Q.active(c,Nat.add(base,0n),a,ls),m) == R.inputs(F.with_text(c,Q.text(a))) : W.Locals}:
  %Equal.sym(Nat,Nat.add(base,0n),base,A.right_zero(base)) :
    {L.send(c,base,Q.version(a),Q.active(c,_,a,ls),m) == R.inputs(F.with_text(c,Q.text(a))) : W.Locals}
  J.complete(base,a,c,ls,m,count)

def step(+mark: Marks,+c: N.Context,+base: Nat,+j: Nat,+a: Q.Published,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
         ih: Goal(mark,c,base,j,J.after(pick(mark,j),c,Nat.add(base,j),a),places,ptr,i0,i1,m),
         +ls: W.Locals,reached: Q.More(c,Nat.add(base,j),J.after(pick(mark,j),c,Nat.add(base,j),a),
           T.visit(c,Q.active(c,1n+Nat.add(base,j),a,ls),places,ptr,i0,i1,m)),
         rest: Series(mark,c,base,j,J.after(pick(mark,j),c,Nat.add(base,j),a)),
         count: J.Done(base,result(mark,c,base,1n+j,a))) ->
  {L.send(c,base,Q.version(result(mark,c,base,1n+j,a)),
      more(c,1n+j,Q.active(c,Nat.add(base,1n+j),a,ls),places,ptr,i0,i1,m),m) ==
   R.inputs(F.with_text(c,Q.text(result(mark,c,base,1n+j,a)))) : W.Locals}:
  (+next,back) = reached
  +i = Nat.add(base,j)
  +out = result(mark,c,base,1n+j,a)
  +v = Q.version(out)
  +end = R.inputs(F.with_text(c,Q.text(out)))
  +here = T.visit(c,Q.active(c,1n+i,a,ls),places,ptr,i0,i1,m)
  %Equal.sym(Nat,Nat.add(base,1n+j),1n+i,A.right_succ(base,j)) :
    {L.send(c,base,v,more(c,1n+j,Q.active(c,_,a,ls),places,ptr,i0,i1,m),m) == end : W.Locals}
  %Equal.sym(W.Flow,here,Q.active(c,i,J.after(pick(mark,j),c,i,a),next),back) :
    {L.send(c,base,v,more(c,j,_,places,ptr,i0,i1,m),m) == end : W.Locals}
  ih(next,rest,count)

def next(+mark: Marks,+c: N.Context,+base: Nat,+j: Nat,+a: Q.Published,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
         ih: Goal(mark,c,base,j,J.after(pick(mark,j),c,Nat.add(base,j),a),places,ptr,i0,i1,m),
         +ls: W.Locals,ok: Series(mark,c,base,1n+j,a),count: J.Done(base,result(mark,c,base,1n+j,a))) ->
  {L.send(c,base,Q.version(result(mark,c,base,1n+j,a)),
      more(c,1n+j,Q.active(c,Nat.add(base,1n+j),a,ls),places,ptr,i0,i1,m),m) ==
   R.inputs(F.with_text(c,Q.text(result(mark,c,base,1n+j,a)))) : W.Locals}:
  (site,rest) = ok
  +i = Nat.add(base,j)
  step(mark,c,base,j,a,places,ptr,i0,i1,m,ih,ls,J.advanced(pick(mark,j),c,i,a,ls,places,ptr,i0,i1,m,site),rest,count)

def walked(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,+a: Q.Published,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat) ->
  Goal(mark,c,base,n,a,places,ptr,i0,i1,m):
  match n:
    case 0n: +ls => ok => count => final(c,base,a,ls,m,count)
    case 1n+ +j: +ls => ok => count =>
      next(mark,c,base,j,a,places,ptr,i0,i1,m,walked(mark,c,base,j,J.after(pick(mark,j),c,Nat.add(base,j),a),places,ptr,i0,i1,m),ls,ok,count)

# The first note may use any covered label. Its concrete shown count
# and seven i64 increments imply the cutoff independently of the text.
def last(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat) -> Q.Published:
  result(mark,c,base,n,U.published(c,Nat.add(base,n)))

def counted(+c: N.Context,+base: Nat) -> {Q.shown(last(All{},c,base,7n)) == 8n : Nat}:
  {==}

def Notes(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,spare: Nat) -> Type:
  +i = Nat.add(base,n)
  +s = N.site(c)
  {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool} &
  F.Emits(c,i) & Y.Allowed(X.holding(c),N.id(c,i),U.prefix(c,i)) &
  Series(mark,c,base,n,U.published(c,i)) &
  {Bool.not(Z.high(63n,S.rows(V.rows(s)))) == True{} : Bool} &
  {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool} &
  {Nat.is_le(S.count(Q.text(last(mark,c,base,n))),spare) == True{} : Bool}

def Entry(+c: N.Context,+base: Nat,spare: Nat) -> Type:
  U.Newer(c,Nat.add(base,7n)) & Notes(All{},c,base,7n,spare)

def sent(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,ls: W.Locals,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat) -> W.Locals:
  open = N.follow(D.guard(ls,m),m)
  first = T.run(c,U.approach(c,Nat.add(base,n),open,m),places,ptr,i0,i1,m)
  L.send(c,base,Q.version(last(mark,c,base,n)),more(c,n,first,places,ptr,i0,i1,m),m)

def Recorded(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,ls: W.Locals,places: E.Images,ptr: Nat,i0: Nat,i1: Nat,+m: Nat,
             x: Nat,y: Nat,spare: Nat) -> Type:
  +s = N.site(c)
  {R.runs(sent(mark,c,base,n,ls,places,ptr,i0,i1,m),1n+Nat.add(S.rows(V.rows(s)),y),B.line(s,x),spare,m) ==
   B.output(F.with_text(c,Q.text(last(mark,c,base,n)))) : O.Left}

# Keep the remaining number of iterations abstract in the rewrites.
# Only the exact eight-note caller specializes it to seven.
def emitted(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
            +x: Nat,+y: Nat,+spare: Nat,reached: N.Next(c,1n+Nat.add(base,n),U.approach(c,Nat.add(base,n),N.opening(c,q,m),m)),
            ok: Notes(mark,c,base,n,spare),count: J.Done(base,last(mark,c,base,n))) ->
  Recorded(mark,c,base,n,D.start(N.given(c),N.depth(c),q),places,ptr,i0,i1,m,x,y,spare):
  (+ls,at) = reached
  (positive,site,allowed,series,small,valid,room) = ok
  +i = Nat.add(base,n)
  +a = U.published(c,i)
  +v = Q.version(last(mark,c,base,n))
  +entry = U.approach(c,i,N.opening(c,q,m),m)
  +head = U.ready(c,i,ls,places)
  +first = N.active(c,1n+i,ls)
  +next = U.carried(c,i,ls,places)
  +end = Q.active(c,i,a,next)
  +out = F.with_text(c,Q.text(last(mark,c,base,n)))
  +steps : Nat = 1n+Nat.add(S.rows(V.rows(N.site(c))),y)
  +line = B.line(N.site(c),x)
  %Equal.sym(W.Flow,entry,first,at) :
    {R.runs(L.send(c,base,v,more(c,n,T.run(c,_,places,ptr,i0,i1,m),places,ptr,i0,i1,m),m),steps,line,spare,m) == B.output(out) : O.Left}
  %Equal.sym(W.Flow,U.emit(first,places,m),head,U.described(c,i,ls,places,m,positive,site)) :
    {R.runs(L.send(c,base,v,more(c,n,U.rendered(c,_,ptr,i0,i1,m),places,ptr,i0,i1,m),m),steps,line,spare,m) == B.output(out) : O.Left}
  %Equal.sym(W.Flow,U.rendered(c,head,ptr,i0,i1,m),end,U.displayed(c,i,ls,places,ptr,i0,i1,m,allowed)) :
    {R.runs(L.send(c,base,v,more(c,n,_,places,ptr,i0,i1,m),m),steps,line,spare,m) == B.output(out) : O.Left}
  %Equal.sym(W.Locals,L.send(c,base,v,more(c,n,end,places,ptr,i0,i1,m),m),R.inputs(out),
    walked(mark,c,base,n,a,places,ptr,i0,i1,m)(next,series,count)) :
    {R.runs(_,steps,line,spare,m) == B.output(out) : O.Left}
  R.recorded(out,x,y,spare,m,small,valid,room)

def recorded(+c: N.Context,+base: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
             +x: Nat,+y: Nat,+spare: Nat,ok: Entry(c,base,spare)) ->
  Recorded(All{},c,base,7n,D.start(N.given(c),N.depth(c),q),places,ptr,i0,i1,m,x,y,spare):
  (newer,rest) = ok
  emitted(All{},c,base,7n,q,places,ptr,i0,i1,m,x,y,spare,U.arrived(c,Nat.add(base,7n),q,m,newer),rest,
    J.enough(base,last(All{},c,base,7n),counted(c,base)))

def diagnosed(+c: N.Context,+token: Nat,+base: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,
              +x: Nat,+y: Nat,+spare: Nat,ok: Entry(C.chosen(c,token),base,spare)) ->
  Recorded(All{},C.chosen(c,token),base,7n,B.sent(C.caller(c),token,q,m),places,ptr,i0,i1,m,x,y,spare):
  +at = C.chosen(c,token)
  %Equal.sym(W.Locals,B.sent(C.caller(c),token,q,m),D.start(N.given(at),N.depth(at),q),C.entered(c,token,q,m)) :
    Recorded(All{},at,base,7n,_,places,ptr,i0,i1,m,x,y,spare)
  recorded(at,base,q,places,ptr,i0,i1,m,x,y,spare,ok)

# General case. n is the number of visits after the first emission,
# including any skips. base counts the unvisited older frames.
def Valid(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,spare: Nat) -> Type:
  U.Newer(c,Nat.add(base,n)) & Notes(mark,c,base,n,spare) & J.Done(base,last(mark,c,base,n))

def mixed(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,+q: Nat,+places: E.Images,+ptr: Nat,+i0: Nat,+i1: Nat,
          +m: Nat,+x: Nat,+y: Nat,+spare: Nat,ok: Valid(mark,c,base,n,spare)) ->
  Recorded(mark,c,base,n,D.start(N.given(c),N.depth(c),q),places,ptr,i0,i1,m,x,y,spare):
  (newer,rest,done) = ok
  emitted(mark,c,base,n,q,places,ptr,i0,i1,m,x,y,spare,U.arrived(c,Nat.add(base,n),q,m,newer),rest,done)

def linked(+mark: Marks,+c: N.Context,+base: Nat,+n: Nat,+ls: W.Locals,+q: Nat,+places: E.Images,
           +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
           entry: {ls == D.start(N.given(c),N.depth(c),q) : W.Locals},ok: Valid(mark,c,base,n,spare)) ->
  Recorded(mark,c,base,n,ls,places,ptr,i0,i1,m,x,y,spare):
  %Equal.sym(W.Locals,ls,D.start(N.given(c),N.depth(c),q),entry) :
    Recorded(mark,c,base,n,_,places,ptr,i0,i1,m,x,y,spare)
  mixed(mark,c,base,n,q,places,ptr,i0,i1,m,x,y,spare,ok)

def interleaved(+mark: Marks,+c: N.Context,+token: Nat,+base: Nat,+n: Nat,+q: Nat,+places: E.Images,
                +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
                ok: Valid(mark,C.chosen(c,token),base,n,spare)) ->
  Recorded(mark,C.chosen(c,token),base,n,B.sent(C.caller(c),token,q,m),places,ptr,i0,i1,m,x,y,spare):
  linked(mark,C.chosen(c,token),base,n,B.sent(C.caller(c),token,q,m),q,places,ptr,i0,i1,m,x,y,spare,
    C.entered(c,token,q,m),ok)
