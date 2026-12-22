import Base
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./RegionGraph.bend as G
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

# Two occurrences of a shared child can have different remaining
# schedules. Once both ranks succeed, the cost is independent of the
# remaining fuel. In particular a store justified at one occurrence
# can be used at every later occurrence.
def Same(a: Bool,b: Bool,m: Nat,n: Nat) -> Type:
  @left: {a == True{} : Bool} -> @right: {b == True{} : Bool} -> {m == n : Nat}

def skipped(+enabled: Bool,+a: Bool,+b: Bool,+m: Nat,+n: Nat,same: Same(a,b,m,n)) ->
  Same(Bool.pick(Bool,enabled,a,True{}),Bool.pick(Bool,enabled,b,True{}),
       Bool.pick(Nat,enabled,m,0n),Bool.pick(Nat,enabled,n,0n)):
  match enabled:
    case False{}: x => y => {==}
    case True{}: same

def lift(+largest: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,+m: Nat,+n: Nat,+p: Nat,+q: Nat,
         left: Same(a,b,m,n),right: Same(c,d,p,q),
         +x: {Bool.and(a,c) == True{} : Bool},+y: {Bool.and(b,d) == True{} : Bool}) ->
  {S.region_join(largest,m,p) == S.region_join(largest,n,q) : Nat}:
  %left(U.left(a,c,x),U.left(b,d,y)) : {S.region_join(largest,m,p) == S.region_join(largest,_,q) : Nat}
  %right(U.right(a,c,x),U.right(b,d,y)) : {S.region_join(largest,m,p) == S.region_join(largest,m,_) : Nat}
  {==}

def join(+sign: Bool,+inside: Bool,+largest: Bool,+a: Bool,+b: Bool,+c: Bool,+d: Bool,
         +m: Nat,+n: Nat,+p: Nat,+q: Nat,left: Same(a,b,m,n),right: Same(c,d,p,q)) ->
  Same(Bool.pick(Bool,sign,Bool.and(inside,Bool.and(a,c)),True{}),
       Bool.pick(Bool,sign,Bool.and(inside,Bool.and(b,d)),True{}),
       Bool.pick(Nat,sign,S.region_join(largest,m,p),0n),Bool.pick(Nat,sign,S.region_join(largest,n,q),0n)):
  match sign:
    case False{}: x => y => {==}
    case True{}:
      x => y => lift(largest,a,b,c,d,m,n,p,q,left,right,
        U.right(inside,Bool.and(a,c),x),U.right(inside,Bool.and(b,d),y))

def query(+out: Bool,+a: Nat,+b: Nat,+c: Nat,+u: Nat,+v: Nat,
          left: @no: {out == False{} : Bool} -> {a == S.region_max(c,S.region_max(1n,u)) : Nat},
          right: @no: {out == False{} : Bool} -> {b == S.region_max(c,S.region_max(1n,v)) : Nat},
          children: @+no: {out == False{} : Bool} -> {u == v : Nat},
          drop: @yes: {out == True{} : Bool} -> {a == b : Nat}) -> {a == b : Nat}:
  match out:
    case True{}: drop({==})
    case False{}:
      %Equal.sym(Nat,a,S.region_max(c,S.region_max(1n,u)),left({==})) : {_ == b : Nat}
      %Equal.sym(Nat,b,S.region_max(c,S.region_max(1n,v)),right({==})) : {S.region_max(c,S.region_max(1n,u)) == _ : Nat}
      %children({==}) : {S.region_max(c,S.region_max(1n,u)) == S.region_max(c,S.region_max(1n,_)) : Nat}
      {==}

def nothing(+out: Bool,+a: Nat,+b: Nat,yes: {out == True{} : Bool}) ->
  {Bool.pick(Nat,out,0n,a) == Bool.pick(Nat,out,0n,b) : Nat}:
  %Equal.sym(Bool,out,True{},yes) : {Bool.pick(Nat,_,0n,a) == Bool.pick(Nat,_,0n,b) : Nat}
  {==}

def full(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Nat:
  +row = S.row_at(ys,i)
  +shape : S.Layout = S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n}
  +cost = S.region_weight(s,shape,13n,4n,G.memo(),S.region_record(shape,row),S.region_enum(shape,row),
    xs,ys,S.region_head(shape,13n,4n,xs,row))
  S.region_max(G.cached(ys,i),S.region_max(1n,cost))

def Agree(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor) -> Type:
  Same(G.valid(s,mode,xs,ys,at),G.valid(t,mode,xs,ys,at),G.weight(s,mode,xs,ys,at),G.weight(t,mode,xs,ys,at))

def same(+s: S.Schedule,+t: S.Schedule,+phase: Bool,+m: Nat,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
         +l: {J.valid(s,phase) == True{} : Bool},+r: {J.valid(t,phase) == True{} : Bool}) ->
  Agree(s,t,m,xs,ys,at):
  match s t phase at:
    case S.Query{+u} S.Query{+v} True{} D.At{+i}:
      +row = S.row_at(ys,i)
      +out = X.outside(i,ys)
      +a = G.weight(S.Query{u},m,xs,ys,D.At{i})
      +b = G.weight(S.Query{v},m,xs,ys,D.At{i})
      x => y => query(out,a,b,G.cached(ys,i),G.cost(u,xs,ys,row),G.cost(v,xs,ys,row),
        no => G.amount(u,m,xs,ys,i,no),no => G.amount(v,m,xs,ys,i,no),
        +no => same(u,v,False{},G.kind(row),xs,ys,R.first(xs,row),l,r)(
          G.follow(u,m,xs,ys,i,no,x),G.follow(v,m,xs,ys,i,no,y)),
        yes => nothing(out,full(u,xs,ys,i),full(v,xs,ys,i),yes))
    case S.Query{_} S.Query{_} True{} D.NoFields{}: x => y => {==}
    case S.Query{_} S.Query{_} True{} D.Outside{}: x => y => {==}
    case S.Visit{+a,+c} S.Visit{+b,+d} False{} D.At{+i}:
      +row = S.row_at(xs,i)
      +k = G.child(row)
      +j = G.rest(row)
      +enabled = R.active(m,row)
      +u = G.valid(a,1n,xs,ys,k)
      +v = G.valid(b,1n,xs,ys,k)
      +p = G.weight(a,1n,xs,ys,k)
      +q = G.weight(b,1n,xs,ys,k)
      +la = J.valid(a,True{})
      +lc = J.valid(c,False{})
      +rb = J.valid(b,True{})
      +rd = J.valid(d,False{})
      join(D.nonnegative(i),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(m,2n),
        Bool.pick(Bool,enabled,u,True{}),Bool.pick(Bool,enabled,v,True{}),
        G.valid(c,m,xs,ys,j),G.valid(d,m,xs,ys,j),
        Bool.pick(Nat,enabled,p,0n),Bool.pick(Nat,enabled,q,0n),
        G.weight(c,m,xs,ys,j),G.weight(d,m,xs,ys,j),
        skipped(enabled,u,v,p,q,same(a,b,True{},1n,xs,ys,k,U.left(la,lc,l),U.left(rb,rd,r))),
        same(c,d,False{},m,xs,ys,j,U.right(la,lc,l),U.right(rb,rd,r)))
    case S.Visit{_,_} S.Visit{_,_} False{} D.NoFields{}: x => y => {==}
    case S.Visit{_,_} S.Visit{_,_} False{} D.Outside{}: x => y => {==}
    case S.NoChild{} _ _ _: x => y => U.impossible({0n == G.weight(t,m,xs,ys,at) : Nat},x)
    case S.Exhausted{} _ _ _: x => y => U.impossible({0n == G.weight(t,m,xs,ys,at) : Nat},x)
    case _ S.NoChild{} _ _: x => y => U.impossible({G.weight(s,m,xs,ys,at) == 0n : Nat},y)
    case _ S.Exhausted{} _ _: x => y => U.impossible({G.weight(s,m,xs,ys,at) == 0n : Nat},y)
    case S.Query{+u} S.Query{+v} False{} _: U.impossible(Agree(S.Query{u},S.Query{v},m,xs,ys,at),l)
    case S.Visit{+u,+v} S.Visit{+p,+q} True{} _: U.impossible(Agree(S.Visit{u,v},S.Visit{p,q},m,xs,ys,at),l)
    case S.Query{+u} S.Visit{+p,+q} True{} _: U.impossible(Agree(S.Query{u},S.Visit{p,q},m,xs,ys,at),r)
    case S.Query{+u} S.Visit{+p,+q} False{} _: U.impossible(Agree(S.Query{u},S.Visit{p,q},m,xs,ys,at),l)
    case S.Visit{+u,+v} S.Query{+p} True{} _: U.impossible(Agree(S.Visit{u,v},S.Query{p},m,xs,ys,at),l)
    case S.Visit{+u,+v} S.Query{+p} False{} _: U.impossible(Agree(S.Visit{u,v},S.Query{p},m,xs,ys,at),r)
