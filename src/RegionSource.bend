import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./RegionCache.bend as C
import ./RegionCalls.bend as B
import ./RegionRule.bend as R
import ./RegionSourceFrame.bend as A
import ./RegionVisit.bend as V
import ./RegionVisitSource.bend as W
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# Use precisely the same depth for the nested query in all recursive
# copies. Its entry theorem uses the preserved number of rows.
def expand(+check: Bool,+image: G.Expr,s: S.Schedule,+g: V.Group) -> G.Expr:
  match s:
    case S.Query{+fields}:
      G.Block{A.region(image,A.prepare(check),expand(check,image,fields,V.Structs{}),
        expand(check,image,fields,V.Tuples{}),expand(check,image,fields,V.Enums{}))}
    case S.Visit{sub,rest}:
      W.visit(g,expand(check,image,sub,V.Tuples{}),expand(check,image,rest,g))
    case _: G.Abort{}

def unroll(+g: V.Group,+n: Nat,+links: Nat,+child: G.Expr) ->
  {W.visit(g,child,W.loop(g,n,links,child)) == W.loop(g,1n+n,links,child) : G.Expr}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def empty(+g: V.Group,+links: Nat,+child: G.Expr) ->
  {G.Abort{} == W.loop(g,0n,links,child) : G.Expr}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def loop(+check: Bool,+image: G.Expr,+g: V.Group,+n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,
         +same: {expand(check,image,sub,V.Tuples{}) == child : G.Expr}) ->
  {expand(check,image,S.passes(n,sub),g) == W.loop(g,n,links,child) : G.Expr}:
  match n:
    case 0n: empty(g,links,child)
    case 1n++n:
      +head = expand(check,image,sub,V.Tuples{})
      +rest = expand(check,image,S.passes(n,sub),g)
      +goal = W.loop(g,1n+n,links,child)
      %Equal.sym(G.Expr,head,child,same) : {W.visit(g,_,rest) == goal : G.Expr}
      %Equal.sym(G.Expr,rest,W.loop(g,n,links,child),loop(check,image,g,n,links,sub,child,same)) :
        {W.visit(g,child,_) == goal : G.Expr}
      unroll(g,n,links,child)

def frame(check: Bool) -> G.Expr:
  +body = N.region_code()
  Bool.pick(G.Expr,check,K.enforce(body,Q.rules()),body)

def plug(+check: Bool,+depth: Nat,+links: Nat,+child: G.Expr) ->
  {G.plug(G.resolve(frame(check),depth,links),links,child) ==
   A.region(B.image(check,depth,links),A.prepare(check),
     W.loop(V.Structs{},links,links,child),W.loop(V.Tuples{},links,links,child),W.loop(V.Enums{},links,links,child)) : G.Expr}:
  match check:
    case False{}: {==}
    case True{}: {==}

def tree(+check: Bool,+depth: Nat,+links: Nat,n: Nat) -> G.Expr:
  G.descend(n,links,G.resolve(frame(check),depth,links))

def rejoin(+check: Bool,+depth: Nat,+links: Nat,n: Nat) ->
  {expand(check,B.image(check,depth,links),S.schedule(n,links),V.Tuples{}) == tree(check,depth,links,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +image = B.image(check,depth,links)
      +prepare = A.prepare(check)
      +sub = S.schedule(n,links)
      +child = tree(check,depth,links,n)
      +same = rejoin(check,depth,links,n)
      +a = expand(check,image,S.passes(links,sub),V.Structs{})
      +b = expand(check,image,S.passes(links,sub),V.Tuples{})
      +c = expand(check,image,S.passes(links,sub),V.Enums{})
      +u = W.loop(V.Structs{},links,links,child)
      +v = W.loop(V.Tuples{},links,links,child)
      +w = W.loop(V.Enums{},links,links,child)
      +goal : G.Expr = G.Block{A.region(image,prepare,a,b,c)}
      %Equal.sym(G.Expr,G.plug(G.resolve(frame(check),depth,links),links,child),A.region(image,prepare,u,v,w),
        plug(check,depth,links,child)) : {goal == G.Block{_} : G.Expr}
      %loop(check,image,V.Structs{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,_,v,w)} : G.Expr}
      %loop(check,image,V.Tuples{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,a,_,w)} : G.Expr}
      %loop(check,image,V.Enums{},links,links,sub,child,same) :
        {goal == G.Block{A.region(image,prepare,a,b,_)} : G.Expr}
      {==}

def code(+check: Bool,+s: S.Schedule,g: V.Group,xs: List<&2,List<&2,Nat>>,total: Nat) -> G.Expr:
  expand(check,B.image(check,1n+total,1n+S.rows(xs)),s,g)

def Goal(+check: Bool,+s: S.Schedule,query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  match query:
    case True{}: W.Call(check,s,code(check,s,V.Tuples{},xs,total),B.policy(check,p),xs,total)
    case False{}: W.Walk(check,s,code(check,s,g,xs,total),B.policy(check,p),g,xs,total)

def induction(+check: Bool,+s: S.Schedule,+query: Bool,+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +total: Nat,+valid: {L.valid(s,query) == True{} : Bool}) ->
  Goal(check,s,query,g,p,xs,total):
  match s query:
    case S.NoChild{} True{}: +ys => +i => +env => count => ok => {==}
    case S.Exhausted{} False{}: +ys => +j => +a => +env => r => c => v => count => ok => {==}
    case S.Query{+fields} True{}:
      B.simulate(check,fields,code(check,fields,V.Structs{},xs,total),code(check,fields,V.Tuples{},xs,total),
        code(check,fields,V.Enums{},xs,total),p,xs,total,
        induction(check,fields,False{},V.Structs{},p,xs,total,valid),
        induction(check,fields,False{},V.Tuples{},p,xs,total,valid),
        induction(check,fields,False{},V.Enums{},p,xs,total,valid))
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      W.simulate(check,sub,tail,B.policy(check,p),g,xs,total,code(check,sub,V.Tuples{},xs,total),code(check,tail,g,xs,total),
        induction(check,sub,True{},V.Tuples{},p,xs,total,L.head(a,b,L.both(a,b,valid))),
        induction(check,tail,False{},g,p,xs,total,L.tail(a,b,L.both(a,b,valid))))
    case S.NoChild{} False{}: L.absurd(Goal(check,S.NoChild{},False{},g,p,xs,total),L.impossible(valid))
    case S.Exhausted{} True{}: L.absurd(Goal(check,S.Exhausted{},True{},g,p,xs,total),L.impossible(valid))
    case S.Query{fields} False{}: L.absurd(Goal(check,S.Query{fields},False{},g,p,xs,total),L.impossible(valid))
    case S.Visit{sub,tail} True{}: L.absurd(Goal(check,S.Visit{sub,tail},True{},g,p,xs,total),L.impossible(valid))

# Keep the schedule and both spellings of the code opaque while they are joined:
# comparing them in place would run the whole scan.
def joined(+check: Bool,+p: S.Policy,+s: S.Schedule,+from: G.Expr,+to: G.Expr,same: {from == to : G.Expr},
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
           ran: W.Call(check,s,from,p,xs,S.rows(ys)),ok: W.Need(check,s,1n,xs,ys,D.At{i})) ->
  {G.execute(to,W.input(V.receiver(xs,ys),S.word(i),outer),p) == C.value(xs,R.run(s,p,1n,xs,ys,D.At{i},0n)) : S.Value}:
  %same : {G.execute(_,W.input(V.receiver(xs,ys),S.word(i),outer),p) == C.value(xs,R.run(s,p,1n,xs,ys,D.At{i},0n)) : S.Value}
  ran(ys,i,outer,{==},ok)

def execute(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
            ok: W.Need(check,S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,D.At{i})) ->
  {G.execute(tree(check,1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),
    W.input(V.receiver(xs,ys),S.word(i),outer),B.policy(check,p)) ==
   R.result(B.policy(check,p),xs,ys,i) : S.Value}:
  +s : S.Schedule = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  joined(check,B.policy(check,p),s,code(check,s,V.Tuples{},xs,S.rows(ys)),
    tree(check,1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),
    rejoin(check,1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),xs,ys,i,outer,
    induction(check,s,True{},V.Tuples{},p,xs,S.rows(ys),L.schedule(1n+S.rows(ys),1n+S.rows(xs))),ok)
