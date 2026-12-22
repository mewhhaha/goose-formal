import Base
import ./CloneDepth.bend as L
import ./CloneGraph.bend as G
import ./CloneRule.bend as R
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F

# Each query receives a signed word. Visits begin after the cutoff
# check and retain the same depth until the edge is actually taken.
def Limit(query: Bool,+d: Nat) -> Type:
  match query:
    case True{}: @open: {L.cut(d) == False{} : Bool} -> {L.safe(d) == True{} : Bool}
    case False{}: {L.safe(d) == True{} : Bool}

def next(+d: Nat) -> Limit(True{},L.next(d)):
  open => L.valid(S.sum(64n,d,1n),L.bounded(d),open)

def Total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,q: Bool) -> Type:
  @+m: Nat -> @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+d: Nat ->
  @fit: Limit(q,d) -> @ok: G.Safe(s,m,xs,ys,at,d) -> T.Success(R.run(s,S.Exact{},m,xs,ys,at,d))

def split(t: Bool,+x: X.Reply,+y: X.Reply,
          yes: @ok: {t == True{} : Bool} -> T.Success(x),no: @ok: {t == False{} : Bool} -> T.Success(y)) ->
  T.Success(Bool.pick(X.Reply,t,x,y)):
  match t:
    case True{}: yes({==})
    case False{}: no({==})

def checked(+t: Bool,+r: X.Reply,ok: {t == True{} : Bool},good: T.Success(r)) ->
  T.Success(Bool.pick(X.Reply,t,r,X.Failed{})):
  %Equal.sym(Bool,t,True{},ok) : T.Success(Bool.pick(X.Reply,_,r,X.Failed{}))
  good

def commit(+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,good: T.Success(r),
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},count: C.Held(F.Count{},S.rows(ys),r)) ->
  T.Success(R.commit(i,d,r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{+b,+zs}:
      +v : X.Reply = X.Flagged{b,R.changed(zs,i,b)}
      +live = Nat.is_lt(i,S.rows(zs))
      T.choose(Nat.is_eq(d,0n),Bool.pick(X.Reply,live,v,X.Failed{}),X.Flagged{b,zs},
        checked(live,v,%Equal.sym(Nat,S.rows(zs),S.rows(ys),count) :
          {Nat.is_lt(i,_) == True{} : Bool} inside,Unit{}),Unit{})

def array(+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+d: Nat,
          fit: {L.safe(d) == True{} : Bool},child: Total(sub,xs,True{}),
          ok: {Bool.or(R.owner(S.cell(row,9n)),G.valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))) == True{} : Bool}) ->
  T.Success(R.array(S.Exact{},ys,row,d,C.child(sub,S.Exact{},xs))):
  +k = S.cell(row,1n)
  +v = R.run(sub,S.Exact{},1n,xs,ys,D.At{k},L.next(d))
  +valid = G.valid(sub,1n,xs,ys,D.At{k},L.next(d))
  split(R.owner(S.cell(row,9n)),X.Flagged{True{},ys},R.increment(S.Exact{},d,v),
    owned => Unit{},
    recurse => checked(L.safe(d),v,fit,child(1n,ys,D.At{k},L.next(d),next(d),
      %recurse : {Bool.or(_,valid) == True{} : Bool} ok)))

def choose(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
           +fit: {L.safe(d) == True{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +ok: {G.edge(sub,tail,xs,ys,S.row_at(ys,i),d) == True{} : Bool},
           child: Total(sub,xs,True{}),loop: Total(S.Visit{sub,tail},xs,False{})) ->
  T.Success(R.choose(S.Exact{},xs,ys,i,d,C.child(sub,S.Exact{},xs),C.fields(sub,tail,S.Exact{},xs,d))):
  +p : S.Policy = S.Exact{}
  +s : S.Schedule = S.Visit{sub,tail}
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +m = R.mode(k)
  +at = R.first(xs,row)
  +v = R.run(s,p,m,xs,ys,at,d)
  +t = R.container(k,S.cell(row,3n))
  +arr = R.array(p,ys,row,d,C.child(sub,p,xs))
  +fields = Bool.pick(X.Reply,t,v,X.Flagged{False{},ys})
  +key = S.cell(row,1n)
  +a = Bool.or(R.owner(S.cell(row,9n)),G.valid(sub,1n,xs,ys,D.At{key},L.next(d)))
  +b = G.valid(s,m,xs,ys,at,d)
  checked(Nat.is_lt(i,S.rows(ys)),Bool.pick(X.Reply,Nat.is_eq(k,5n),arr,fields),inside,
    split(Nat.is_eq(k,5n),arr,fields,
      yes => array(sub,xs,ys,row,d,fit,child,%yes : {Bool.pick(Bool,_,a,b) == True{} : Bool} ok),
      no => T.choose(t,v,X.Flagged{False{},ys},loop(m,ys,at,d,fit,
        %no : {Bool.pick(Bool,_,a,b) == True{} : Bool} ok),Unit{})))

def branch(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
           fit: Limit(True{},d),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           ok: {Bool.or(L.cut(d),G.edge(sub,tail,xs,ys,S.row_at(ys,i),d)) == True{} : Bool},
           child: Total(sub,xs,True{}),loop: Total(S.Visit{sub,tail},xs,False{})) ->
  T.Success(R.after(S.Exact{},xs,i,d,X.Flagged{False{},ys},C.child(sub,S.Exact{},xs),C.fields(sub,tail,S.Exact{},xs,d))):
  +p : S.Policy = S.Exact{}
  +v = R.choose(p,xs,ys,i,d,C.child(sub,p,xs),C.fields(sub,tail,p,xs,d))
  +g = G.edge(sub,tail,xs,ys,S.row_at(ys,i),d)
  +q : F.Probe = F.Count{}
  split(L.cut(d),X.Flagged{True{},ys},R.commit(i,d,v),stop => Unit{},+open =>
    commit(ys,i,d,v,choose(sub,tail,xs,ys,i,d,fit(open),inside,
      %open : {Bool.or(_,g) == True{} : Bool} ok,child,loop),inside,
      C.choose(q,p,xs,ys,i,d,sub,tail,
        +zs => +k => +n => C.frame(sub,q,p,1n,xs,zs,D.At{k},n,{==}),
        +m => +zs => +at => C.frame(S.Visit{sub,tail},q,p,m,xs,zs,at,d,{==}))))
