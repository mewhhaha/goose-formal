import Base
import ./ImageTypeRule.bend as X
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as L
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageGraph.bend as H

# The two early returns of a query, at any plan with one visit.
def rooted(s: S.Schedule) -> Bool:
  match s:
    case S.Query{S.Visit{_,_}}: True{}
    case _: False{}

def outside(+s: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            root: {rooted(s) == True{} : Bool},out: {X.outside(i,ys) == True{} : Bool}) ->
  {Q.run(s,own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply}:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +rest = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
        X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,Q.choose(own,xs,ys,S.row_at(ys,i),+zs => +k => Q.run(sub,own,p,False{},xs,zs,D.At{k}),
          +t => +zs => +j => Q.run(S.Visit{sub,tail},own,p,t,xs,zs,j)))),X.Failed{})
      %Equal.sym(Bool,X.outside(i,ys),True{},out) :
        {Bool.pick(X.Reply,_,X.Flagged{False{},ys},rest) == X.Flagged{False{},ys} : X.Reply}
      {==}
    case S.Query{S.Query{t}}: U.impossible({Q.run(S.Query{S.Query{t}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)
    case S.Query{S.NoChild{}}: U.impossible({Q.run(S.Query{S.NoChild{}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)
    case S.Query{S.Exhausted{}}: U.impossible({Q.run(S.Query{S.Exhausted{}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)
    case S.NoChild{}: U.impossible({Q.run(S.NoChild{},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)
    case S.Exhausted{}: U.impossible({Q.run(S.Exhausted{},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)
    case S.Visit{a,b}: U.impossible({Q.run(S.Visit{a,b},own,p,False{},xs,ys,D.At{i}) == X.Flagged{False{},ys} : X.Reply},root)

def cached(+s: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
           root: {rooted(s) == True{} : Bool},+inside: {X.outside(i,ys) == False{} : Bool},
           narrow: {D.valid_key(p,i) == True{} : Bool},hit: {Q.lookup(own,ys,i) == Some{c} : Maybe<&2,D.Class>}) ->
  {Q.run(s,own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply}:
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +miss = Q.commit(own,i,Q.choose(own,xs,ys,S.row_at(ys,i),+zs => +k => Q.run(sub,own,p,False{},xs,zs,D.At{k}),
        +t => +zs => +j => Q.run(S.Visit{sub,tail},own,p,t,xs,zs,j)))
      +live = Nat.is_lt(i,S.rows(ys))
      +goal : X.Reply = X.Flagged{Nat.is_eq(D.size(c),1n),ys}
      +old = Q.lookup(own,ys,i)
      %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
        {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,D.valid_key(p,i)),X.select(ys,old,miss),X.Failed{})) == goal : X.Reply}
      %Equal.sym(Bool,live,True{},H.inside(i,ys,inside)) :
        {Bool.pick(X.Reply,Bool.and(_,D.valid_key(p,i)),X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
      %Equal.sym(Bool,D.valid_key(p,i),True{},narrow) :
        {Bool.pick(X.Reply,_,X.select(ys,old,miss),X.Failed{}) == goal : X.Reply}
      %Equal.sym(Maybe<&2,D.Class>,old,Some{c},hit) : {X.select(ys,_,miss) == goal : X.Reply}
      {==}
    case S.Query{S.Query{t}}: U.impossible({Q.run(S.Query{S.Query{t}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Query{S.NoChild{}}: U.impossible({Q.run(S.Query{S.NoChild{}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Query{S.Exhausted{}}: U.impossible({Q.run(S.Query{S.Exhausted{}},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.NoChild{}: U.impossible({Q.run(S.NoChild{},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Exhausted{}: U.impossible({Q.run(S.Exhausted{},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)
    case S.Visit{a,b}: U.impossible({Q.run(S.Visit{a,b},own,p,False{},xs,ys,D.At{i}) == X.Flagged{Nat.is_eq(D.size(c),1n),ys} : X.Reply},root)

def searched(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  Q.commit(own,i,Q.choose(own,xs,ys,S.row_at(ys,i),L.child(sub,own,p,xs),L.scan(S.Visit{sub,tail},own,p,xs)))

def missed(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +inside: {X.outside(i,ys) == False{} : Bool},narrow: {D.valid_key(p,i) == True{} : Bool},
           miss: {Q.lookup(own,ys,i) == None{} : Maybe<&2,D.Class>}) ->
  {Q.run(S.Query{S.Visit{sub,tail}},own,p,False{},xs,ys,D.At{i}) == searched(sub,tail,own,p,xs,ys,i) : X.Reply}:
  +goal = searched(sub,tail,own,p,xs,ys,i)
  +live = Nat.is_lt(i,S.rows(ys))
  +old = Q.lookup(own,ys,i)
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,D.valid_key(p,i)),X.select(ys,old,goal),X.Failed{})) == goal : X.Reply}
  %Equal.sym(Bool,live,True{},H.inside(i,ys,inside)) :
    {Bool.pick(X.Reply,Bool.and(_,D.valid_key(p,i)),X.select(ys,old,goal),X.Failed{}) == goal : X.Reply}
  %Equal.sym(Bool,D.valid_key(p,i),True{},narrow) :
    {Bool.pick(X.Reply,_,X.select(ys,old,goal),X.Failed{}) == goal : X.Reply}
  %Equal.sym(Maybe<&2,D.Class>,old,None{},miss) : {X.select(ys,_,goal) == goal : X.Reply}
  {==}
