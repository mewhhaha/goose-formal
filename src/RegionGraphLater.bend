import Base
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphBound.bend as B
import ./RegionGraphFrame.bend as T
import ./RegionGraphPreserve.bend as P
import ./RegionGraphRows.bend as V
import ./RegionGraphStored.bend as W
import ./RegionJoin.bend as A
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

# A width query is certified against the first table. Certified writes
# never raise its charge, so the certificate also covers a call that
# starts from a later table.
def join(+largest: Bool,+a: Nat,+b: Nat,+m: Nat,+n: Nat,p: L.Le(a,m),q: L.Le(b,n)) ->
  L.Le(S.region_join(largest,a,b),S.region_join(largest,m,n)):
  match largest:
    case False{}: L.total(a,b,m,n,p,q)
    case True{}:
      +top = S.region_max(m,n)
      A.least(a,b,top,L.chain(a,m,top,p,A.maxLeft(m,n)),L.chain(b,n,top,q,A.maxRight(m,n)))

def skipped(+on: Bool,+a: Bool,+m: Nat,+n: Nat,ok: {Bool.pick(Bool,on,a,True{}) == True{} : Bool},
            le: @ok: {a == True{} : Bool} -> L.Le(m,n)) -> L.Le(Bool.pick(Nat,on,m,0n),Bool.pick(Nat,on,n,0n)):
  match on:
    case False{}: Unit{}
    case True{}: le(ok)

def visit(+sign: Bool,+inside: Bool,+largest: Bool,+on: Bool,+a: Bool,+b: Bool,+m: Nat,+n: Nat,+p: Nat,+q: Nat,
          ok: {Bool.pick(Bool,sign,Bool.and(inside,Bool.and(Bool.pick(Bool,on,a,True{}),b)),True{}) == True{} : Bool},
          left: @ok: {a == True{} : Bool} -> L.Le(m,n),right: @ok: {b == True{} : Bool} -> L.Le(p,q)) ->
  L.Le(Bool.pick(Nat,sign,S.region_join(largest,Bool.pick(Nat,on,m,0n),p),0n),
       Bool.pick(Nat,sign,S.region_join(largest,Bool.pick(Nat,on,n,0n),q),0n)):
  match sign:
    case False{}: Unit{}
    case True{}:
      +c = Bool.pick(Bool,on,a,True{})
      +both = U.right(inside,Bool.and(c,b),ok)
      join(largest,Bool.pick(Nat,on,m,0n),p,Bool.pick(Nat,on,n,0n),q,
        skipped(on,a,m,n,U.left(c,b,both),left),right(U.right(c,b,both)))

def query(+out: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+u: Nat,+v: Nat,
          left: @no: {out == False{} : Bool} -> {a == S.region_max(c,S.region_max(1n,u)) : Nat},
          right: @+no: {out == False{} : Bool} -> {b == S.region_max(d,S.region_max(1n,v)) : Nat},
          stored: @no: {out == False{} : Bool} -> L.Le(c,b),fields: @no: {out == False{} : Bool} -> L.Le(u,v),
          drop: @yes: {out == True{} : Bool} -> {a == 0n : Nat}) -> L.Le(a,b):
  match out:
    case True{}:
      %Equal.sym(Nat,a,0n,drop({==})) : L.Le(_,b)
      Unit{}
    case False{}:
      +one = S.region_max(1n,v)
      +top = S.region_max(d,one)
      %Equal.sym(Nat,a,S.region_max(c,S.region_max(1n,u)),left({==})) : L.Le(_,b)
      A.least(c,S.region_max(1n,u),b,stored({==}),
        (%Equal.sym(Nat,b,top,right({==})) : L.Le(S.region_max(1n,u),_)
         L.chain(S.region_max(1n,u),one,top,join(True{},1n,u,1n,v,Unit{},fields({==})),A.maxRight(d,one))))

def nothing(+out: Bool,+a: Nat,yes: {out == True{} : Bool}) -> {Bool.pick(Nat,out,0n,a) == 0n : Nat}:
  %Equal.sym(Bool,out,True{},yes) : {Bool.pick(Nat,_,0n,a) == 0n : Nat}
  {==}

def outside(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            yes: {X.outside(i,ys) == True{} : Bool}) -> {G.weight(S.Query{s},m,xs,ys,D.At{i}) == 0n : Nat}:
  +row = S.row_at(ys,i)
  nothing(X.outside(i,ys),S.region_max(G.cached(ys,i),S.region_max(1n,
    S.region_weight(s,S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},13n,4n,G.memo(),
      S.region_record(S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},row),S.region_enum(S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},row),
      xs,ys,S.region_head(S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},13n,4n,xs,row)))),yes)

def weight(+s: S.Schedule,+phase: Bool,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+at: D.Cursor,+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
           +shape: {J.valid(s,phase) == True{} : Bool},+ok: G.Safe(s,m,xs,ys,at)) ->
  L.Le(G.weight(s,m,xs,zs,at),G.weight(s,m,xs,ys,at)):
  match s phase at:
    case S.Query{+sub} True{} D.At{+i}:
      +old = S.row_at(ys,i)
      +new = S.row_at(zs,i)
      +a = G.weight(S.Query{sub},m,xs,zs,D.At{i})
      +b = G.weight(S.Query{sub},m,xs,ys,D.At{i})
      +u = G.cost(sub,xs,zs,new)
      +v = G.cost(sub,xs,ys,old)
      +out = X.outside(i,ys)
      +same = P.outside(xs,ys,zs,log,i,done,safe)
      query(out,a,b,G.cached(zs,i),G.cached(ys,i),u,v,
        no => G.amount(sub,m,xs,zs,i,Equal.trans(Bool,X.outside(i,zs),out,False{},same,no)),
        +no => G.amount(sub,m,xs,ys,i,no),
        no => %done : L.Le(G.cached(_,i),b) B.history(sub,xs,ys,log,i,safe,shape,ok,no),
        no => %Equal.sym(Nat,G.kind(new),G.kind(old),P.kind(xs,ys,zs,log,i,done,safe)) :
            L.Le(G.weight(sub,_,xs,zs,R.first(xs,new)),v)
          %Equal.sym(D.Cursor,R.first(xs,new),R.first(xs,old),P.first(xs,ys,zs,log,i,done,safe)) :
            L.Le(G.weight(sub,G.kind(old),xs,zs,_),v)
          weight(sub,False{},G.kind(old),xs,ys,zs,log,R.first(xs,old),done,safe,shape,G.follow(sub,m,xs,ys,i,no,ok)),
        yes => outside(sub,m,xs,zs,i,Equal.trans(Bool,X.outside(i,zs),out,True{},same,yes)))
    case S.Visit{+sub,+rest} False{} D.At{+i}:
      +row = S.row_at(xs,i)
      +j = G.child(row)
      +k = G.rest(row)
      +x = J.valid(sub,True{})
      +y = J.valid(rest,False{})
      visit(D.nonnegative(i),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(m,2n),R.active(m,row),
        G.valid(sub,1n,xs,ys,j),G.valid(rest,m,xs,ys,k),
        G.weight(sub,1n,xs,zs,j),G.weight(sub,1n,xs,ys,j),G.weight(rest,m,xs,zs,k),G.weight(rest,m,xs,ys,k),ok,
        good => weight(sub,True{},1n,xs,ys,zs,log,j,done,safe,U.left(x,y,shape),good),
        good => weight(rest,False{},m,xs,ys,zs,log,k,done,safe,U.right(x,y,shape),good))
    case S.Query{_} True{} D.NoFields{}: Unit{}
    case S.Query{_} True{} D.Outside{}: Unit{}
    case S.Visit{_,_} False{} D.NoFields{}: Unit{}
    case S.Visit{_,_} False{} D.Outside{}: Unit{}
    case S.NoChild{} _ _: Unit{}
    case S.Exhausted{} _ _: Unit{}
    case S.Query{+u} False{} _: U.impossible(L.Le(G.weight(S.Query{u},m,xs,zs,at),G.weight(S.Query{u},m,xs,ys,at)),shape)
    case S.Visit{+u,+v} True{} _: U.impossible(L.Le(G.weight(S.Visit{u,v},m,xs,zs,at),G.weight(S.Visit{u,v},m,xs,ys,at)),shape)
