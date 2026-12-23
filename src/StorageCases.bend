import Base
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageGraph.bend as H
import ./StorageRule.bend as R

# The two early returns of a query, at any plan with one visit.
def rooted(s: S.Schedule) -> Bool:
  match s:
    case S.Query{S.Visit{_,_}}: True{}
    case _: False{}

def outside(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            root: {rooted(s) == True{} : Bool},out: {X.outside(i,ys) == True{} : Bool}) ->
  {R.run(s,p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply}:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +rest = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
        X.select(ys,R.lookup(ys,i),R.commit(i,R.choose(xs,ys,S.row_at(ys,i),+zs => +k => R.run(sub,p,xs,zs,D.At{k}),
          +zs => +j => R.run(S.Visit{sub,tail},p,xs,zs,j)))),X.Failed{})
      %Equal.sym(Bool,X.outside(i,ys),True{},out) :
        {Bool.pick(X.Reply,_,X.Flagged{True{},ys},rest) == X.Flagged{True{},ys} : X.Reply}
      {==}
    case S.Query{S.Query{t}}: U.impossible({R.run(S.Query{S.Query{t}},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)
    case S.Query{S.NoChild{}}: U.impossible({R.run(S.Query{S.NoChild{}},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)
    case S.Query{S.Exhausted{}}: U.impossible({R.run(S.Query{S.Exhausted{}},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)
    case S.NoChild{}: U.impossible({R.run(S.NoChild{},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)
    case S.Exhausted{}: U.impossible({R.run(S.Exhausted{},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)
    case S.Visit{a,b}: U.impossible({R.run(S.Visit{a,b},p,xs,ys,D.At{i}) == X.Flagged{True{},ys} : X.Reply},root)

def cached(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
           root: {rooted(s) == True{} : Bool},+inside: {X.outside(i,ys) == False{} : Bool},
           narrow: {D.valid_key(p,i) == True{} : Bool},hit: {R.lookup(ys,i) == Some{c} : Maybe<&2,D.Class>}) ->
  {R.run(s,p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply}:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +miss = R.commit(i,R.choose(xs,ys,S.row_at(ys,i),+zs => +k => R.run(sub,p,xs,zs,D.At{k}),
        +zs => +j => R.run(S.Visit{sub,tail},p,xs,zs,j)))
      +live = Nat.is_lt(i,S.rows(ys))
      +goal : X.Reply = X.Flagged{Nat.is_eq(D.size(c),1n),ys}
      +old = R.lookup(ys,i)
      %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
        {Bool.pick(X.Reply,_,X.Flagged{True{},ys},Bool.pick(X.Reply,Bool.and(live,D.valid_key(p,i)),X.select(ys,old,miss),X.Failed{})) == goal : X.Reply}
      %Equal.sym(Bool,live,True{},H.inside(i,ys,inside)) :
        {Bool.pick(X.Reply,Bool.and(_,D.valid_key(p,i)),X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
      %Equal.sym(Bool,D.valid_key(p,i),True{},narrow) :
        {Bool.pick(X.Reply,_,X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
      %Equal.sym(Maybe<&2,D.Class>,old,Some{c},hit) : {X.select(ys,_,miss) == goal : X.Reply}
      {==}
    case S.Query{S.Query{t}}: U.impossible({R.run(S.Query{S.Query{t}},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Query{S.NoChild{}}: U.impossible({R.run(S.Query{S.NoChild{}},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Query{S.Exhausted{}}: U.impossible({R.run(S.Query{S.Exhausted{}},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.NoChild{}: U.impossible({R.run(S.NoChild{},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Exhausted{}: U.impossible({R.run(S.Exhausted{},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Visit{a,b}: U.impossible({R.run(S.Visit{a,b},p,xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
