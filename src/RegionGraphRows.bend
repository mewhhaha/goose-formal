import Base
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphPreserve.bend as P
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D

def unfold(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.valid(S.Query{s},m,xs,ys,D.At{i}) ==
   Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),G.fields(s,xs,ys,S.row_at(ys,i)))) : Bool}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +start = S.region_head(H.shape(),13n,4n,xs,row)
  +old = G.valid(S.Query{s},m,xs,ys,D.At{i})
  %G.index(xs,row) :
    {old == Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),
      S.region(s,H.shape(),H.arrays(),13n,4n,Nat.is_eq(G.kind(row),0n),xs,ys,_))) : Bool}
  %G.skip(k,G.modes(k)) :
    {old == Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),
      S.region(s,H.shape(),H.arrays(),13n,4n,_,xs,ys,start))) : Bool}
  {==}

def links(+m: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,left: Bool,right: Bool) -> Bool:
  Bool.pick(Bool,D.nonnegative(i),Bool.and(Nat.is_lt(i,S.rows(xs)),
    Bool.and(Bool.pick(Bool,R.active(m,S.row_at(xs,i)),left,True{}),right)),True{})

def valid(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+at: D.Cursor,+op: P.Change,
          +done: P.Done(xs,ys,zs,op),+ok: P.Safe(xs,ys,op)) ->
  {G.valid(s,m,xs,zs,at) == G.valid(s,m,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+sub} D.At{+i}:
      +v = G.valid(S.Query{sub},m,xs,zs,D.At{i})
      +a = S.row_at(ys,i)
      +b = S.row_at(zs,i)
      +x = X.outside(i,zs)
      +c = G.call(xs,zs,i)
      +k = G.kind(b)
      +j = R.first(xs,b)
      %Equal.sym(Bool,G.valid(S.Query{sub},m,xs,ys,D.At{i}),
        Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),G.fields(sub,xs,ys,a))),unfold(sub,m,xs,ys,i)) :
        {v == _ : Bool}
      %P.outer(xs,ys,zs,op,i,done,ok) :
        {v == Bool.or(_,Bool.and(G.call(xs,ys,i),G.fields(sub,xs,ys,a))) : Bool}
      %P.check(xs,ys,zs,op,i,done,ok) :
        {v == Bool.or(x,Bool.and(_,G.fields(sub,xs,ys,a))) : Bool}
      %P.direction(xs,ys,zs,op,i,done,ok) :
        {v == Bool.or(x,Bool.and(c,G.valid(sub,_,xs,ys,R.first(xs,a)))) : Bool}
      %P.origin(xs,ys,zs,op,i,done,ok) :
        {v == Bool.or(x,Bool.and(c,G.valid(sub,k,xs,ys,_))) : Bool}
      %valid(sub,k,xs,ys,zs,j,op,done,ok) : {v == Bool.or(x,Bool.and(c,_)) : Bool}
      unfold(sub,m,xs,zs,i)
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +j = G.child(row)
      +k = G.rest(row)
      +left = G.valid(sub,1n,xs,zs,j)
      +right = G.valid(rest,m,xs,zs,k)
      %valid(sub,1n,xs,ys,zs,j,op,done,ok) :
        {links(m,xs,i,left,right) == links(m,xs,i,_,G.valid(rest,m,xs,ys,k)) : Bool}
      %valid(rest,m,xs,ys,zs,k,op,done,ok) :
        {links(m,xs,i,left,right) == links(m,xs,i,left,_) : Bool}
      {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def same(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+at: D.Cursor,+w: Nat,+p: S.Policy,+sub: S.Schedule,+k: Nat,
         done: {R.run(sub,p,1n,xs,ys,D.At{k},0n) == C.Width{w,zs} : C.Reply}) ->
  {G.valid(s,m,xs,zs,at) == G.valid(s,m,xs,ys,at) : Bool}:
  valid(s,m,xs,ys,zs,at,P.Width{sub,p,k,w},done,Unit{})

def searched(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +zs: List<&2,List<&2,Nat>>,+p: S.Policy,+i: Nat,
             +done: {X.run(p,xs,ys,i) == X.Flagged{False{},zs} : X.Reply}) ->
  {G.fields(s,xs,zs,S.row_at(zs,i)) == G.fields(s,xs,ys,S.row_at(ys,i)) : Bool}:
  +op : P.Change = P.Image{p,i}
  +m = G.kind(S.row_at(zs,i))
  +v = G.fields(s,xs,zs,S.row_at(zs,i))
  %P.direction(xs,ys,zs,op,i,done,Unit{}) :
    {v == G.valid(s,_,xs,ys,R.first(xs,S.row_at(ys,i))) : Bool}
  %P.origin(xs,ys,zs,op,i,done,Unit{}) :
    {v == G.valid(s,m,xs,ys,_) : Bool}
  valid(s,m,xs,ys,zs,R.first(xs,S.row_at(zs,i)),op,done,Unit{})
