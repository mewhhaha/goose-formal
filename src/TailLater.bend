import Base
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as L
import ./RegionGraph.bend as E
import ./RegionGraphFrame.bend as T
import ./RegionGraphLater.bend as GL
import ./RegionGraphPreserve.bend as GP
import ./RegionGraphRows.bend as GR
import ./RegionGraphTotal.bend as Y
import ./RegionMagnitude.bend as RM
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as K
import ./StageRule.bend as W
import ./StorageGraph.bend as H
import ./StorageRule.bend as F
import ./TailGraph.bend as G
import ./TailHistory.bend as P
import ./TailRule.bend as U
import ./TailSafety.bend as V
import ./TailTotal.bend as VT

# A type that satisfied the condition of a tail query at the start of a
# search still satisfies it on every later table.
def width(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.width(xs,ys,k) == True{} : Bool}) ->
  {G.width(xs,zs,k) == True{} : Bool}:
  +s = F.plan(xs,ys)
  +old = E.valid(s,1n,xs,ys,D.At{k})
  +n = E.weight(s,1n,xs,ys,D.At{k})
  +m = E.weight(s,1n,xs,zs,D.At{k})
  +left = K.left(old,Bool.not(Z.high(31n,n)),ok)
  +low = Y.small(Z.high(31n,n),K.right(old,Bool.not(Z.high(31n,n)),ok))
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) :
    {Bool.and(E.valid(S.schedule(1n+_,1n+S.rows(xs)),1n,xs,zs,D.At{k}),
      Bool.not(Z.high(31n,E.weight(S.schedule(1n+_,1n+S.rows(xs)),1n,xs,zs,D.At{k})))) == True{} : Bool}
  %Equal.sym(Bool,Z.high(31n,m),False{},RM.limit(31n,m,n,
      GL.weight(s,True{},1n,xs,ys,zs,log,D.At{k},done,safe,L.schedule(1n+S.rows(ys),1n+S.rows(xs)),left),low)) :
    {Bool.and(E.valid(s,1n,xs,zs,D.At{k}),Bool.not(_)) == True{} : Bool}
  V.both(E.valid(s,1n,xs,zs,D.At{k}),True{},
    VT.moved(E.valid(s,1n,xs,zs,D.At{k}),old,GR.valid(s,1n,xs,ys,zs,D.At{k},GP.Logged{log},done,safe),left),{==})

def item(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.item(xs,ys,k) == True{} : Bool}) ->
  {G.item(xs,zs,k) == True{} : Bool}:
  +a = H.allowed(xs,ys,k)
  +b = G.width(xs,ys,k)
  V.both(H.allowed(xs,zs,k),G.width(xs,zs,k),VT.moved(H.allowed(xs,zs,k),a,P.storage(xs,ys,zs,log,k,done,safe),K.left(a,b,ok)),
    width(xs,ys,zs,log,k,done,safe,K.right(a,b,ok)))

def when(+t: Bool,+a: Bool,+b: Bool,go: @+x: {a == True{} : Bool} -> {b == True{} : Bool},
         ok: {Bool.pick(Bool,t,a,True{}) == True{} : Bool}) -> {Bool.pick(Bool,t,b,True{}) == True{} : Bool}:
  match t:
    case True{}: go(ok)
    case False{}: {==}

def pair(+a: Bool,+b: Bool,+c: Bool,+d: Bool,x: @+u: {a == True{} : Bool} -> {c == True{} : Bool},
         y: @+u: {b == True{} : Bool} -> {d == True{} : Bool},+ok: {Bool.and(a,b) == True{} : Bool}) -> {Bool.and(c,d) == True{} : Bool}:
  V.both(c,d,x(K.left(a,b,ok)),y(K.right(a,b,ok)))

def fields(+n: Nat,+stop: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+j: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.fields(n,stop,xs,ys,j) == True{} : Bool}) ->
  {G.fields(n,stop,xs,zs,j) == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n+ +m:
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +next = D.wide(row,6n)
      +in = Nat.is_lt(j,S.rows(xs))
      +old = Bool.pick(Bool,D.active(row),G.item(xs,ys,k),True{})
      +new = Bool.pick(Bool,D.active(row),G.item(xs,zs,k),True{})
      when(Bool.and(D.nonnegative(j),Nat.is_ne(j,stop)),Bool.and(in,Bool.and(old,G.fields(m,stop,xs,ys,next))),
        Bool.and(in,Bool.and(new,G.fields(m,stop,xs,zs,next))),
        +a => pair(in,Bool.and(old,G.fields(m,stop,xs,ys,next)),in,Bool.and(new,G.fields(m,stop,xs,zs,next)),+x => x,
          +b => pair(old,G.fields(m,stop,xs,ys,next),new,G.fields(m,stop,xs,zs,next),
            +c => when(D.active(row),G.item(xs,ys,k),G.item(xs,zs,k),+d => item(xs,ys,zs,log,k,done,safe,d),c),
            +c => fields(m,stop,xs,ys,zs,log,next,done,safe,c),b),a),ok)

def array(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.array(xs,ys,k) == True{} : Bool}) ->
  {G.array(xs,zs,k) == True{} : Bool}:
  +old = S.row_at(ys,k)
  +new = S.row_at(zs,k)
  +e = S.cell(old,1n)
  +a = V.opens(S.cell(old,9n),G.image(xs,ys,e))
  +b = H.allowed(xs,ys,e)
  +c = V.opens(S.cell(new,9n),G.image(xs,zs,S.cell(new,1n)))
  +d = H.allowed(xs,zs,S.cell(new,1n))
  %Equal.sym(Bool,W.growing(new),W.growing(old),V.tagged(xs,ys,zs,log,k,done,safe)) : {Bool.pick(Bool,_,Bool.and(c,d),True{}) == True{} : Bool}
  when(W.growing(old),Bool.and(a,b),Bool.and(c,d),+all => pair(a,b,c,d,+x => V.reference(xs,ys,zs,log,k,done,safe,x),
    +x => %Equal.sym(Nat,S.cell(new,1n),e,P.cell(xs,ys,zs,log,k,1n,done,safe,{==},{==})) : {H.allowed(xs,zs,_) == True{} : Bool}
      VT.moved(H.allowed(xs,zs,e),b,P.storage(xs,ys,zs,log,e,done,safe),x),all),ok)

def inside(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),ok: {G.inside(ys,k) == True{} : Bool}) -> {G.inside(zs,k) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) : {Bool.or(Cmp.is_lt(Z.compare(k,0n)),Nat.is_lt(k,_)) == True{} : Bool}
  ok

def sign(+t: Bool,+a: Bool,+b: Bool,go: @+x: {a == True{} : Bool} -> {b == True{} : Bool},ok: {Bool.or(t,a) == True{} : Bool}) ->
  {Bool.or(t,b) == True{} : Bool}:
  match t:
    case True{}: {==}
    case False{}: go(ok)

def Step(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows()) -> Type:
  @+k: Nat -> @+ok: {G.valid(n,xs,ys,k) == True{} : Bool} -> {G.valid(n,xs,zs,k) == True{} : Bool}

def record(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+decl: Nat,+stop: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),next: Step(n,xs,ys,zs),
           +ok: {G.record(xs,ys,i,decl,stop,+k => G.valid(n,xs,ys,k)) == True{} : Bool}) ->
  {G.record(xs,zs,i,decl,stop,+k => G.valid(n,xs,zs,k)) == True{} : Bool}:
  +k = D.wide(S.row_at(xs,stop),10n)
  +j = D.wide(S.row_at(xs,decl),4n)
  +m : Nat = 1n+S.rows(xs)
  +neg = Cmp.is_lt(Z.compare(k,0n))
  +a = Nat.is_lt(stop,S.rows(xs))
  +c = Bool.and(Bool.or(neg,G.array(xs,ys,k)),G.valid(n,xs,ys,k))
  +d = Bool.and(Bool.or(neg,G.array(xs,zs,k)),G.valid(n,xs,zs,k))
  +f = G.fields(m,stop,xs,ys,j)
  +g = G.fields(m,stop,xs,zs,j)
  +p = Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i))
  +q = Bool.and(A.allowed(xs,zs,i),H.allowed(xs,zs,i))
  pair(Bool.and(a,G.inside(ys,k)),Bool.and(p,Bool.and(f,c)),Bool.and(a,G.inside(zs,k)),Bool.and(q,Bool.and(g,d)),
    +x => pair(a,G.inside(ys,k),a,G.inside(zs,k),+u => u,+u => inside(xs,ys,zs,log,k,done,safe,u),x),
    +x => pair(p,Bool.and(f,c),q,Bool.and(g,d),
      +u => pair(A.allowed(xs,ys,i),H.allowed(xs,ys,i),A.allowed(xs,zs,i),H.allowed(xs,zs,i),
        +v => VT.moved(A.allowed(xs,zs,i),A.allowed(xs,ys,i),P.layout(xs,ys,zs,log,i,done,safe),v),
        +v => VT.moved(H.allowed(xs,zs,i),H.allowed(xs,ys,i),P.storage(xs,ys,zs,log,i,done,safe),v),u),
      +u => pair(f,c,g,d,+v => fields(m,stop,xs,ys,zs,log,j,done,safe,v),
        +v => pair(Bool.or(neg,G.array(xs,ys,k)),G.valid(n,xs,ys,k),Bool.or(neg,G.array(xs,zs,k)),G.valid(n,xs,zs,k),
          +w => sign(neg,G.array(xs,ys,k),G.array(xs,zs,k),+t => array(xs,ys,zs,log,k,done,safe,t),w),+w => next(k,w),v),u),x),ok)

def head(+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+d: Nat,+t: Nat,rest: @+k: Nat -> Bool) -> Bool:
  Bool.or(X.outside(i,zs),Bool.and(B.small(i),Bool.pick(Bool,Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),
    Bool.and(Nat.is_lt(d,S.rows(xs)),Bool.pick(Bool,D.nonnegative(t),G.record(xs,zs,i,d,t,rest),True{})),True{})))

def level(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),next: Step(n,xs,ys,zs),
          +ok: {G.level(xs,ys,i,+k => G.valid(n,xs,ys,k)) == True{} : Bool}) ->
  {G.level(xs,zs,i,+k => G.valid(n,xs,zs,k)) == True{} : Bool}:
  +old = S.row_at(ys,i)
  +new = S.row_at(zs,i)
  +k = S.cell(old,0n)
  +d = S.cell(old,3n)
  +t = S.cell(old,16n)
  +e = Nat.is_lt(d,S.rows(xs))
  +nm = Bool.and(Nat.is_eq(k,8n),D.nonnegative(d))
  +r = G.record(xs,ys,i,d,t,+k => G.valid(n,xs,ys,k))
  +s = G.record(xs,zs,i,d,t,+k => G.valid(n,xs,zs,k))
  +u = Bool.pick(Bool,D.nonnegative(t),r,True{})
  +v = Bool.pick(Bool,D.nonnegative(t),s,True{})
  %Equal.sym(Nat,S.cell(new,0n),k,P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    {head(xs,zs,i,_,S.cell(new,3n),S.cell(new,16n),+k => G.valid(n,xs,zs,k)) == True{} : Bool}
  %Equal.sym(Nat,S.cell(new,3n),d,P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    {head(xs,zs,i,k,_,S.cell(new,16n),+k => G.valid(n,xs,zs,k)) == True{} : Bool}
  %Equal.sym(Nat,S.cell(new,16n),t,P.cell(xs,ys,zs,log,i,16n,done,safe,{==},{==})) :
    {head(xs,zs,i,k,d,_,+k => G.valid(n,xs,zs,k)) == True{} : Bool}
  %Equal.sym(Bool,X.outside(i,zs),X.outside(i,ys),GP.outside(xs,ys,zs,log,i,done,safe)) :
    {Bool.or(_,Bool.and(B.small(i),Bool.pick(Bool,nm,Bool.and(e,v),True{}))) == True{} : Bool}
  sign(X.outside(i,ys),Bool.and(B.small(i),Bool.pick(Bool,nm,Bool.and(e,u),True{})),Bool.and(B.small(i),Bool.pick(Bool,nm,Bool.and(e,v),True{})),
    +x => pair(B.small(i),Bool.pick(Bool,nm,Bool.and(e,u),True{}),B.small(i),Bool.pick(Bool,nm,Bool.and(e,v),True{}),+y => y,
      +y => when(nm,Bool.and(e,u),Bool.and(e,v),+z => pair(e,u,e,v,+w => w,
        +w => when(D.nonnegative(t),r,s,+o => record(n,xs,ys,zs,log,i,d,t,done,safe,next,o),w),z),y),x),ok)

def valid(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log)) -> Step(n,xs,ys,zs):
  match n:
    case 0n: +k => +ok => K.impossible({G.valid(0n,xs,zs,k) == True{} : Bool},ok)
    case 1n+ +m: +k => +ok =>
      %Equal.sym(Bool,G.valid(1n+m,xs,zs,k),G.level(xs,zs,k,+j => G.valid(m,xs,zs,j)),G.unfold(m,xs,zs,k)) : {_ == True{} : Bool}
      level(m,xs,ys,zs,log,k,done,safe,valid(m,xs,ys,zs,log,done,safe),%G.unfold(m,xs,ys,k) : {_ == True{} : Bool} ok)

def allowed(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.allowed(xs,zs,i) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) : {G.valid(1n+_,xs,zs,i) == True{} : Bool}
  valid(1n+S.rows(ys),xs,ys,zs,log,done,safe)(i,ok)
