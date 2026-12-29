import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Record.bend as R
import ./Visit.bend as V
import ./Position.bend as P
import ./Write.bend as O
import ./DiagnosticBridge.bend as B
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./DiagnosticLocation.bend as L
import ./DiagnosticFirstNote.bend as F
import ./DiagnosticRevisit.bend as U
import ./DiagnosticSpelling.bend as A

# The previous notes are already in the current revision. The count,
# token and remaining frame index occupy distinct locals.
def live(c: N.Context,i: Nat,t: Nat,n: Nat,ls: W.Locals) -> W.Locals:
  N.live_at(c,i,W.Long{t},n,ls)

def back(c: N.Context,i: Nat,t: Nat,n: Nat,ls: W.Locals,xs: List<&2,Nat>,v: Nat) -> W.Flow:
  W.Run{live(c,i,t,n,ls),W.EmptyStack{},L.store(xs,v,W.Unknown{})}

def jump(c: N.Context,i: Nat,t: Nat,n: Nat,ls: W.Locals,xs: List<&2,Nat>,v: Nat) -> W.Flow:
  W.Jump{1n,live(c,i,t,n,ls),L.store(xs,v,W.Unknown{})}

def limit(+c: N.Context,+i: Nat,+t: Nat,+n: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {D.ran(T.countdown(),back(c,i,t,n,ls,xs,v),m) ==
   Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,0n)),jump(c,i,t,n,ls,xs,v),
     Bool.pick(W.Flow,Cmp.is_ge(Z.compare(n,8n)),jump(c,i,t,n,ls,xs,v),back(c,i,t,n,ls,xs,v))) : W.Flow}:
  {==}

# Seven notes still leave a chance to visit another frame.
def seven(+c: N.Context,+i: Nat,+t: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+m: Nat,
          positive: {Cmp.is_le(Z.compare(i,0n)) == False{} : Bool}) ->
  {D.ran(T.countdown(),back(c,i,t,7n,ls,xs,v),m) == back(c,i,t,7n,ls,xs,v) : W.Flow}:
  +f = back(c,i,t,7n,ls,xs,v)
  +end = jump(c,i,t,7n,ls,xs,v)
  +done = Cmp.is_le(Z.compare(i,0n))
  %Equal.sym(W.Flow,D.ran(T.countdown(),f,m),Bool.pick(W.Flow,done,end,f),limit(c,i,t,7n,ls,xs,v,m)) :
    {_ == f : W.Flow}
  %Equal.sym(Bool,done,False{},positive) : {Bool.pick(W.Flow,_,end,f) == f : W.Flow}
  {==}

def stop(+done: Bool,+f: W.Flow) ->
  {Bool.pick(W.Flow,done,f,f) == f : W.Flow}:
  match done:
    case True{}: {==}
    case False{}: {==}

def leave(+fuel: Nat,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {N.walk(fuel,W.Jump{1n,ls,st},m) == D.ran(T.args(),W.Run{ls,W.EmptyStack{},st},m) : W.Flow}:
  match fuel:
    case 0n: {==}
    case 1n+n: {==}

# At eight there is no next read, regardless of the index or older
# rows. Do not specialize to zero loop fuel or an empty frame table.
def eight(+c: N.Context,+i: Nat,+t: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {N.walk(1n+i,back(c,i,t,8n,ls,xs,v),m) == D.ran(T.args(),back(c,i,t,8n,ls,xs,v),m) : W.Flow}:
  +f = back(c,i,t,8n,ls,xs,v)
  +end = jump(c,i,t,8n,ls,xs,v)
  +done = Cmp.is_le(Z.compare(i,0n))
  %Equal.sym(W.Flow,D.ran(T.countdown(),f,m),Bool.pick(W.Flow,done,end,end),limit(c,i,t,8n,ls,xs,v,m)) :
    {N.walk(i,N.visit(_,m),m) == D.ran(T.args(),f,m) : W.Flow}
  %Equal.sym(W.Flow,Bool.pick(W.Flow,done,end,end),end,stop(done,end)) :
    {N.walk(i,N.visit(_,m),m) == D.ran(T.args(),f,m) : W.Flow}
  leave(i,live(c,i,t,8n,ls),L.store(xs,v,W.Unknown{}),m)

def send(c: N.Context,+i: Nat,v: Nat,f: W.Flow,m: Nat) -> W.Locals:
  D.handoff_at(v,N.returns(N.walk(1n+i,f,m)),V.message_at(N.site(c)))

def handed(+c: N.Context,+i: Nat,+t: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+m: Nat) ->
  {send(c,i,v,back(c,i,t,8n,ls,xs,v),m) == R.inputs(F.with_text(c,xs)) : W.Locals}:
  +f = back(c,i,t,8n,ls,xs,v)
  +args = R.inputs(F.with_text(c,xs))
  %Equal.sym(W.Flow,N.walk(1n+i,f,m),D.ran(T.args(),f,m),eight(c,i,t,ls,xs,v,m)) :
    {D.handoff_at(v,N.returns(_),V.message_at(N.site(c))) == args : W.Locals}
  %Equal.sym(Bool,Nat.is_eq(v,v),True{},U.current(v)) :
    {Bool.pick(W.Locals,Bool.and(_,_),args,W.BaseLocals{}) == args : W.Locals}
  {==}

# Begin at the eighth location call with the preceding seven notes
# and the new heading and label supplied as xs.
def ready(+c: N.Context,i: Nat,+t: Nat,ls: W.Locals,xs: List<&2,Nat>,v: Nat,fields: W.Slot) -> W.Flow:
  L.prepared(c,t,7n,live(c,i,t,7n,ls),xs,v,fields)

def carried(+c: N.Context,i: Nat,+t: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{8n},L.live(c,t,7n,live(c,i,t,7n,ls))}

def text(c: N.Context,t: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(xs,A.suffix(L.holding(c),t))

def finished(+c: N.Context,+i: Nat,+t: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+fields: W.Slot,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,allowed: A.Allowed(L.holding(c),t,xs)) ->
  {U.rendered(c,ready(c,i,t,ls,xs,v,fields),ptr,i0,i1,m) ==
   back(c,i,t,8n,carried(c,i,t,ls),text(c,t,xs),1n+v) : W.Flow}:
  +f = D.ran(T.location_args(),ready(c,i,t,ls,xs,v,fields),m)
  +here = carried(c,i,t,ls)
  +out = text(c,t,xs)
  +note : W.Flow = W.Jump{0n,here,L.store(out,1n+v,W.Unknown{})}
  %Equal.sym(W.Flow,L.finish(f,V.text(N.site(c)),ptr,i0,i1,m),note,
    L.continued(c,t,7n,live(c,i,t,7n,ls),xs,v,fields,ptr,i0,i1,m,A.suffix(L.holding(c),t),
      A.rendered(L.holding(c),t,xs,m,allowed))) :
    {U.resume(_) == back(c,i,t,8n,here,out,1n+v) : W.Flow}
  {==}

def recorded(+c: N.Context,+i: Nat,+t: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+v: Nat,+fields: W.Slot,
             +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+x: Nat,+y: Nat,+spare: Nat,
             allowed: A.Allowed(L.holding(c),t,xs),
             small: {Bool.not(Z.high(63n,S.rows(V.rows(N.site(c))))) == True{} : Bool},
             valid: {P.valid(V.text(N.site(c)),V.sources(N.site(c)),V.source(N.site(c)),V.start(N.site(c))) == True{} : Bool},
             room: {Nat.is_le(S.count(text(c,t,xs)),spare) == True{} : Bool}) ->
  {R.runs(send(c,i,1n+v,U.rendered(c,ready(c,i,t,ls,xs,v,fields),ptr,i0,i1,m),m),
      1n+Nat.add(S.rows(V.rows(N.site(c))),y),B.line(N.site(c),x),spare,m) ==
   B.output(F.with_text(c,text(c,t,xs))) : O.Left}:
  +out = text(c,t,xs)
  +start = U.rendered(c,ready(c,i,t,ls,xs,v,fields),ptr,i0,i1,m)
  +end = back(c,i,t,8n,carried(c,i,t,ls),out,1n+v)
  +result = F.with_text(c,out)
  +steps : Nat = 1n+Nat.add(S.rows(V.rows(N.site(c))),y)
  +line = B.line(N.site(c),x)
  %Equal.sym(W.Flow,start,end,finished(c,i,t,ls,xs,v,fields,ptr,i0,i1,m,allowed)) :
    {R.runs(send(c,i,1n+v,_,m),steps,line,spare,m) == B.output(result) : O.Left}
  %Equal.sym(W.Locals,send(c,i,1n+v,end,m),R.inputs(result),handed(c,i,t,carried(c,i,t,ls),out,1n+v,m)) :
    {R.runs(_,steps,line,spare,m) == B.output(result) : O.Left}
  R.recorded(result,x,y,spare,m,small,valid,room)
