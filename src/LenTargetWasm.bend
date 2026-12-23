import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Refine.bend as R
import ./SelectedFlow.bend as F
import ./IndexKey.bend as K
import ./TokenLoop.bend as L
import ./TokenCall.bend as C
import ./TokenWindow.bend as X
import ./WindowMachine.bend as M
import ./ArrayPath.bend as A
import ./ArrayPathShape.bend as V
import ./AnswerCall.bend as N
import ./ArrayPathMachine.bend as P
import ./LenTarget.bend as Spec
import ./LenTargetWorld.bend as O
import ./LenTargetMachine.bend as E
import ./LenTargetMember.bend as B
import ./LenTargetToken.bend as T
import ./Target.bend as Target
import ./Token.bend as Tok
import ./Window.bend as V1

def limit(+o: O.World) -> Nat:
  1n+S.rows(O.nodes(o))

def clean(+o: O.World, +j: Nat) -> V.Clean(O.path(o,j)):
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: V.result(xs,ys,zs,fs,b,c,j)

def matched(+o: O.World) -> S.Value:
  match o:
    case O.Make{text,tokens,+xs,ys,zs,fs,a,b,c,+i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: X.same(text,tokens,D.wide(D.value(xs,i,3n)),[108n,101n,110n])

def unmatched(+o: O.World, +ls: W.Locals, +m: Nat, regs: T.Kept(o,ls)) ->
  {T.failed(o,T.cell(False{},ls),m,limit(o)) == O.miss(o) : S.Value}:
  (_,_,p2,_,_) = regs
  +x = T.cell(False{},ls)
  %Equal.sym(S.Value,T.failed(o,x,m,limit(o)),T.cleared(o,x,m,limit(o),W.get(ls,2n)),T.clearing(o,False{},ls,m,limit(o))) : {_ == O.miss(o) : S.Value}
  %Equal.sym(W.Slot,W.get(ls,2n),O.output(o),p2) : {T.cleared(o,x,m,limit(o),_) == O.miss(o) : S.Value}
  T.missed(o,False{},ls,m,limit(o))

def token(+o: O.World) ->
  {S.within(Tok.valid(C.data(B.input(o)),C.rows(B.input(o)),C.id(B.input(o))),S.bit(V1.same(X.selected(C.data(B.input(o)),C.rows(B.input(o)),C.id(B.input(o))),V1.whole([108n,101n,110n])))) == matched(o) : S.Value}:
  match o:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: {==}

def base(+o: O.World) -> S.Value:
  S.within(Cmp.is_lt(T.order(o)),O.path(o,T.child(o)))

def replied(+o: O.World, +b: Bool, +ls: W.Locals, +m: Nat, regs: T.Kept(o,ls), more: T.Kept(o,ls)) ->
  {S.choose(S.bit(Bool.not(b)),T.failed(o,T.cell(b,ls),m,limit(o)),T.called(o,T.cell(b,ls),m,limit(o))) == S.choose(S.bit(b),base(o),O.miss(o)) : S.Value}:
  match b:
    case True{}: T.following(o,T.cell(True{},ls),m,clean(o,T.child(o)),regs,more)
    case False{}: unmatched(o,ls,m,regs)

def both(+o: O.World, +m: Nat, +ls: W.Locals, ok: C.Retained(B.site(o,limit(o)),M.saved(B.context(o,m)),ls) & C.Retained(B.site(o,limit(o)),M.saved(B.context(o,m)),ls)) -> T.Kept(o,ls) & T.Kept(o,ls):
  (x,y) = ok
  (T.kept(o,m,limit(o),ls,x),T.kept(o,m,limit(o),ls,y))

def pair(+o: O.World, +m: Nat, +ls: W.Locals, ok: C.Retained(B.site(o,limit(o)),M.saved(B.context(o,m)),ls)) -> T.Kept(o,ls) & T.Kept(o,ls):
  +r = B.site(o,limit(o))
  both(o,m,ls,R.duplicate(W.Locals,L.retain(r,ls),L.base_frame(r,M.saved(B.context(o,m))),ok))

def answered(+o: O.World, +b: Bool, +ls: W.Locals, +m: Nat, regs: T.Kept(o,ls), more: T.Kept(o,ls)) ->
  {B.decided(L.active(B.site(o,limit(o)),C.cell(B.site(o,limit(o)),b,ls)),m,limit(o)) == S.choose(S.bit(b),base(o),O.miss(o)) : S.Value}:
  %Equal.sym(S.Value,B.decided(L.active(B.site(o,limit(o)),C.cell(B.site(o,limit(o)),b,ls)),m,limit(o)),
      S.choose(S.bit(Bool.not(b)),T.failed(o,T.cell(b,ls),m,limit(o)),T.called(o,T.cell(b,ls),m,limit(o))),T.tested(o,b,ls,m,limit(o))) :
    {_ == S.choose(S.bit(b),base(o),O.miss(o)) : S.Value}
  replied(o,b,ls,m,regs,more)

def settled(+o: O.World, +b: Bool, +ls: W.Locals, +f: W.Flow, +m: Nat, regs: T.Kept(o,ls) & T.Kept(o,ls),
            done: {F.path(f) == L.active(B.site(o,limit(o)),C.cell(B.site(o,limit(o)),b,ls)) : W.Flow}) ->
  {B.decided(F.path(f),m,limit(o)) == S.choose(S.bit(b),base(o),O.miss(o)) : S.Value}:
  (one,two) = regs
  %Equal.sym(W.Flow,F.path(f),L.active(B.site(o,limit(o)),C.cell(B.site(o,limit(o)),b,ls)),done) :
    {B.decided(_,m,limit(o)) == S.choose(S.bit(b),base(o),O.miss(o)) : S.Value}
  answered(o,b,ls,m,one,two)

def result(+o: O.World, +ok: Bool, +b: Bool, +f: W.Flow, +m: Nat,
           end: C.Returned(B.site(o,limit(o)),B.context(o,m),S.within(ok,S.bit(b)),F.path(f))) ->
  {B.decided(F.path(f),m,limit(o)) == S.choose(S.within(ok,S.bit(b)),base(o),O.miss(o)) : S.Value}:
  match ok:
    case True{}:
      (+ls,done,frame) = end
      settled(o,b,ls,f,m,pair(o,m,ls,frame),done)
    case False{}:
      %Equal.sym(W.Flow,F.path(f),W.Trap{},end) : {B.decided(_,m,limit(o)) == S.Fault{} : S.Value}
      {==}

# The four arguments and the image are still in place at every spot.
def held(+o: O.World, +s: E.Spot, +m: Nat) -> C.Retained(B.site(o,limit(o)),M.saved(B.context(o,m)),E.left(s,o)):
  match o s:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Shape{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Flags{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Index{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.First{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Only{}: {==}

def compared(+o: O.World, +s: E.Spot, +m: Nat) ->
  {B.decided(B.compared(o,E.left(s,o),m,limit(o)),m,limit(o)) == S.choose(matched(o),base(o),O.miss(o)) : S.Value}:
  +ls = E.left(s,o)
  +f = B.compared(o,ls,m,limit(o))
  +x = B.input(o)
  %Equal.sym(S.Value,B.decided(f,m,limit(o)),B.decided(F.path(f),m,limit(o)),T.picked(f,m,limit(o))) : {_ == S.choose(matched(o),base(o),O.miss(o)) : S.Value}
  %token(o) : {B.decided(F.path(f),m,limit(o)) == S.choose(_,base(o),O.miss(o)) : S.Value}
  result(o,Tok.valid(C.data(x),C.rows(x),C.id(x)),V1.same(X.selected(C.data(x),C.rows(x),C.id(x)),V1.whole([108n,101n,110n])),f,m,
    C.execute(B.site(o,limit(o)),x,B.context(o,m),108n,[101n,110n],ls,held(o,s,m)))

# The value of the member part, before the row check is simplified.
def part(k: Bool, q: Bool, +order: Cmp, v: S.Value, p: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(k),S.choose(S.bit(q),Q.load(0n,order,S.choose(v,S.within(Cmp.is_lt(order),p),no)),no),no)

def member(+o: O.World) -> S.Value:
  part(Nat.is_eq(D.wide(O.cell(o,2n)),21n),Cmp.is_lt(Z.compare32(O.cell(o,11n),0n)),T.order(o),matched(o),O.path(o,T.child(o)),O.miss(o))

def rest(+o: O.World, +s: E.Spot, +m: Nat) -> {E.rest(o,E.left(s,o),m,limit(o)) == member(o) : S.Value}:
  %compared(o,s,m) : {E.rest(o,E.left(s,o),m,limit(o)) == S.choose(S.bit(Nat.is_eq(D.wide(O.cell(o,2n)),21n)),S.choose(S.bit(Cmp.is_lt(Z.compare32(O.cell(o,11n),0n))),
     Q.load(0n,Nat.cmp(O.node(o),S.rows(O.nodes(o))),_),O.miss(o)),O.miss(o)) : S.Value}
  B.entry(o,s,m,limit(o))

def argument(+o: O.World) -> Nat:
  D.wide(O.cell(o,4n))

def replaced(+o: O.World, +y: W.Locals, +m: Nat, ok: V.Clean(O.path(o,argument(o)))) ->
  {E.returned(E.member(),O.flow(o,argument(o),m,limit(o)),y,m,limit(o)) == O.path(o,argument(o)) : S.Value}:
  +f = O.flow(o,argument(o),m,limit(o))
  +same = O.answered(o,argument(o),m)
  Equal.trans(S.Value,E.returned(E.member(),f,y,m,limit(o)),P.strict(f),O.path(o,argument(o)),
    N.answered(N.Call{},f,y,m,limit(o),%Equal.sym(S.Value,P.strict(f),O.path(o,argument(o)),same) : V.Clean(_) ok),same)

def whole(+o: O.World, call: S.Value) -> S.Value:
  +order = T.order(o)
  S.choose(S.bit(Cmp.is_ge(Z.compare(O.node(o),0n))),Q.load(1n,order,Q.load(0n,order,call)),O.miss(o))

def compiled(+o: O.World, +m: Nat) ->
  {W.answer_in(Target.code(),O.locals(o),m,limit(o)) == whole(o,E.call(o,O.path(o,argument(o)),member(o),member(o),member(o),member(o),member(o))) : S.Value}:
  +n = limit(o)
  +out = W.answer_in(Target.code(),O.locals(o),m,n)
  +hit = O.path(o,argument(o))
  +k = E.rest(o,E.left(E.Shape{},o),m,n)
  +l = E.rest(o,E.left(E.Flags{},o),m,n)
  +x = E.rest(o,E.left(E.Index{},o),m,n)
  +f = E.rest(o,E.left(E.First{},o),m,n)
  +mem = member(o)
  %rest(o,E.Only{},m) : {out == whole(o,E.call(o,hit,mem,mem,mem,mem,_)) : S.Value}
  +z = E.rest(o,E.left(E.Only{},o),m,n)
  %rest(o,E.First{},m) : {out == whole(o,E.call(o,hit,mem,mem,mem,_,z)) : S.Value}
  %rest(o,E.Index{},m) : {out == whole(o,E.call(o,hit,mem,mem,_,f,z)) : S.Value}
  %rest(o,E.Flags{},m) : {out == whole(o,E.call(o,hit,mem,_,x,f,z)) : S.Value}
  %rest(o,E.Shape{},m) : {out == whole(o,E.call(o,hit,_,l,x,f,z)) : S.Value}
  %replaced(o,E.argument(o,E.left(E.Only{},o)),m,clean(o,argument(o))) : {out == whole(o,E.call(o,_,k,l,x,f,z)) : S.Value}
  E.entry(o,m,n)
