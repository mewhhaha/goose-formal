import Base
import ./CloneCalls.bend as B
import ./CloneDepth.bend as L
import ./CloneGraph.bend as H
import ./CloneModelBranch.bend as A
import ./CloneModelVisit.bend as V
import ./ClonePreserve.bend as M
import ./CloneRule.bend as R
import ./CloneSourceCache.bend as K
import ./CloneSourceFrame.bend as F
import ./CloneSourceGuard.bend as U
import ./CloneSourceQuery.bend as Q
import ./CloneSourceVisit.bend as W
import ./Goose.bend as G
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as P

def checked(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+env: G.Env,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {F.own(check,p,env,A.receiver(xs,ys),i) == A.owner(A.receiver(xs,ys),S.word(i)) : S.Value}:
  match check p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{_}: {==}
    case True{} S.Exact{}:
      +v = A.owner(A.receiver(xs,ys),S.word(i))
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {S.choose(S.bit(_),v,S.Fault{}) == v : S.Value}
      {==}

    case True{} S.Modulo{_}:
      +v = A.owner(A.receiver(xs,ys),S.word(i))
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {S.choose(S.bit(_),v,S.Fault{}) == v : S.Value}
      {==}

def entered(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+total: Nat,+i: Nat,+j: Nat,+d: Nat,+env: G.Env,
            depth: {G.lookup(env,2n) == S.word(d) : S.Value},count: {S.rows(ys) == total : Nat},
            ok: H.Need(check,s,V.tag(g),xs,ys,D.At{V.index(g,j)},d),ih: W.Walk(check,s,code,p,g,xs,total)) ->
  {F.loop(code,p,g,F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env),S.word(j)) ==
   X.value(xs,R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},d)) : S.Value}:
  match g:
    case V.Structs{}: ih(ys,j,d,G.Bind{48n,S.word(j),F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env)},{==},{==},depth,{==},count,ok)
    case V.Enums{}: ih(ys,j,d,G.Bind{50n,S.word(j),F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env)},{==},{==},depth,{==},count,ok)
    case V.Tuples{}: ih(ys,j,d,G.Bind{52n,S.word(j),F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env)},{==},{==},depth,{==},count,ok)

def declared(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,
             +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+i: Nat,+j: Nat,+d: Nat,+env: G.Env,
             +live: Bool,depth: {G.lookup(env,2n) == S.word(d) : S.Value},count: {S.rows(ys) == total : Nat},
             ok: H.Need(check,S.Visit{sub,tail},V.tag(g),xs,ys,Bool.pick(D.Cursor,live,D.At{V.index(g,j)},D.Outside{}),d),
             ih: W.Walk(check,S.Visit{sub,tail},code,p,g,xs,total)) ->
  {F.loop(code,p,g,F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env),S.within(live,S.word(j))) ==
   X.value(xs,R.run(S.Visit{sub,tail},p,V.tag(g),xs,ys,Bool.pick(D.Cursor,live,D.At{V.index(g,j)},D.Outside{}),d)) : S.Value}:
  match live:
    case False{}: {==}
    case True{}: entered(check,S.Visit{sub,tail},code,p,g,xs,ys,total,i,j,d,env,depth,count,ok,ih)

def selected(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+total: Nat,+i: Nat,+d: Nat,+env: G.Env,
             +code: G.Expr,+a: G.Expr,+b: G.Expr,+c: G.Expr,
             +depth: {G.lookup(env,2n) == S.word(d) : S.Value},+count: {S.rows(ys) == total : Nat},
             +outside: {X.outside(i,ys) == False{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             +open: {L.cut(d) == False{} : Bool},+ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d),
             child: W.Call(check,sub,code,p,xs,total),
             structs: W.Walk(check,S.Visit{sub,tail},a,p,V.Structs{},xs,total),
             enums: W.Walk(check,S.Visit{sub,tail},b,p,V.Enums{},xs,total),
             tuples: W.Walk(check,S.Visit{sub,tail},c,p,V.Tuples{},xs,total)) ->
  {F.branch(check,code,a,b,c,p,i,d,
     F.scope(X.value(xs,X.Flagged{False{},ys}),A.receiver(xs,ys),S.word(i),env),A.receiver(xs,ys),S.word(i)) ==
   X.value(xs,A.choose(sub,tail,p,xs,ys,i,d)) : S.Value}:
  +s : S.Schedule = S.Visit{sub,tail}
  +r = A.receiver(xs,ys)
  +scope = F.scope(X.value(xs,X.Flagged{False{},ys}),r,S.word(i),env)
  +row = S.row_at(ys,i)
  +key = S.cell(row,1n)
  +first = S.cell(row,4n)
  +decl = S.cell(row,3n)
  +head = A.column(r,4n,S.word(decl),4n)
  +u = F.loop(a,p,V.Structs{},scope,head)
  +v = F.loop(b,p,V.Enums{},scope,head)
  +w = F.loop(c,p,V.Tuples{},scope,S.word(first))
  +live = Nat.is_lt(decl,S.rows(xs))
  +j = S.cell(S.row_at(xs,decl),4n)
  +call = W.submit(code,p,scope,r,S.word(key),W.add(p,d))
  +own = F.own(check,p,scope,r,i)
  +goal = X.value(xs,A.choose(sub,tail,p,xs,ys,i,d))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {A.branch(r,S.word(i),own,W.submit(code,p,scope,r,S.within(_,S.word(key)),W.add(p,d)),
      F.loop(a,p,V.Structs{},scope,A.column(r,4n,S.within(_,S.word(decl)),4n)),
      F.loop(b,p,V.Enums{},scope,A.column(r,4n,S.within(_,S.word(decl)),4n)),
      F.loop(c,p,V.Tuples{},scope,S.within(_,S.word(first)))) == goal : S.Value}
  %Equal.sym(S.Value,own,A.owner(r,S.word(i)),checked(check,p,xs,ys,i,scope,inside)) :
    {A.branch(r,S.word(i),_,call,u,v,w) == goal : S.Value}
  A.agree(sub,tail,p,xs,ys,i,d,A.owner(r,S.word(i)),call,u,v,w,inside,
    arr => A.owned(xs,ys,i,inside,outside,arr),
    arr => no => W.increment(code,p,scope,xs,ys,key,d,R.run(sub,p,1n,xs,ys,D.At{key},L.next(d)),
      child(ys,key,L.next(d),scope,count,U.array(check,sub,tail,xs,ys,i,d,outside,open,arr,no,ok))),
    tag => yes => declared(check,sub,tail,a,p,V.Structs{},xs,ys,total,i,j,d,env,live,depth,count,
      U.structs(check,sub,tail,xs,ys,i,d,outside,open,tag,yes,ok),structs),
    tag => yes => declared(check,sub,tail,b,p,V.Enums{},xs,ys,total,i,j,d,env,live,depth,count,
      U.enums(check,sub,tail,xs,ys,i,d,outside,open,tag,yes,ok),enums),
    tag => entered(check,s,c,p,V.Tuples{},xs,ys,total,i,first,d,env,depth,count,
      U.tuples(check,sub,tail,xs,ys,i,d,outside,open,tag,ok),tuples))

def kept(+i: Nat,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         same: {S.rows(zs) == S.rows(ys) : Nat},outside: {X.outside(i,ys) == False{} : Bool}) ->
  {X.outside(i,zs) == False{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),same) :
    {Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) == False{} : Bool}
  outside

def good(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,
         +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+i: Nat,+d: Nat,+env: G.Env,
         +code: G.Expr,+a: G.Expr,+b: G.Expr,+c: G.Expr,depth: {G.lookup(env,2n) == S.word(d) : S.Value},
         count: {S.rows(ys) == total : Nat},ok: H.Need(check,S.Query{S.Visit{sub,tail}},1n,xs,ys,D.At{i},d),
         child: W.Call(check,sub,code,K.policy(check,p),xs,total),
         structs: W.Walk(check,S.Visit{sub,tail},a,K.policy(check,p),V.Structs{},xs,total),
         enums: W.Walk(check,S.Visit{sub,tail},b,K.policy(check,p),V.Enums{},xs,total),
         tuples: W.Walk(check,S.Visit{sub,tail},c,K.policy(check,p),V.Tuples{},xs,total)) ->
  Q.Good(sub,tail,K.policy(check,p),xs,ys,i,d,F.caller(check,p,code,a,b,c,i,d,env)):
  +zs => outside => inside => reached => open =>
    +s : S.Schedule = S.Query{S.Visit{sub,tail}}
    +op : M.Change = M.Image{K.policy(check,p),i}
    +reached = reached
    +same = M.read(xs,ys,zs,op,P.Count{},False{},reached,{==})
    next : H.Need(check,s,1n,xs,zs,D.At{i},d) =
      %Equal.sym(Bool,H.valid(s,1n,xs,zs,D.At{i},d),H.valid(s,1n,xs,ys,D.At{i},d),
        M.valid(s,1n,xs,ys,zs,D.At{i},d,op,False{},reached)) :
        {Bool.pick(Bool,check,_,True{}) == True{} : Bool}
      ok
    selected(check,sub,tail,K.policy(check,p),xs,zs,total,i,d,env,code,a,b,c,depth,
      Equal.trans(Nat,S.rows(zs),S.rows(ys),total,same,count),kept(i,ys,zs,same,outside),
      (%Equal.sym(Nat,S.rows(zs),S.rows(ys),same) : {Nat.is_lt(i,_) == True{} : Bool} inside),
      open,next,child,structs,enums,tuples)

# The nested query is expanded once using the entry table's row count.
def searched(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +total: Nat,+i: Nat,+env: G.Env,count: {S.rows(ys) == total : Nat},
             out: {X.outside(i,ys) == False{} : Bool},
             ready: K.Inside(check,ys,i) & K.Small(check,i) & {Bool.pick(Bool,check,H.call(xs,ys,i),True{}) == True{} : Bool}) ->
  K.Inside(check,ys,i) & K.Small(check,i) &
    {G.execute(B.image(check,1n+total,1n+S.rows(xs)),I.input(xs,ys,i,env),K.policy(check,p)) ==
      X.result(K.policy(check,p),xs,ys,i) : S.Value}:
  (bound,small,ok) = ready
  %count : K.Inside(check,ys,i) & K.Small(check,i) &
    {G.execute(B.image(check,1n+_,1n+S.rows(xs)),I.input(xs,ys,i,env),K.policy(check,p)) ==
      X.result(K.policy(check,p),xs,ys,i) : S.Value}
  (bound,small,B.searched(check,p,xs,ys,i,env,out,ok))

def simulate(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +total: Nat,+code: G.Expr,+a: G.Expr,+b: G.Expr,+c: G.Expr,
             child: W.Call(check,sub,code,K.policy(check,p),xs,total),
             structs: W.Walk(check,S.Visit{sub,tail},a,K.policy(check,p),V.Structs{},xs,total),
             enums: W.Walk(check,S.Visit{sub,tail},b,K.policy(check,p),V.Enums{},xs,total),
             tuples: W.Walk(check,S.Visit{sub,tail},c,K.policy(check,p),V.Tuples{},xs,total)) ->
  W.Call(check,S.Query{S.Visit{sub,tail}},
    G.Block{F.region(check,18n,B.image(check,1n+total,1n+S.rows(xs)),code,a,b,c)},K.policy(check,p),xs,total):
  +ys => +i => +d => +env => count => ok =>
    +ok = ok
    +count = count
    +q = K.policy(check,p)
    +image = B.image(check,1n+total,1n+S.rows(xs))
    +scope = F.base(check,p,xs,ys,i,d,18n,env)
    +frame = W.input(A.receiver(xs,ys),S.word(i),S.word(d),env)
    +body : G.Expr = G.Block{F.region(check,18n,image,code,a,b,c)}
    +goal = X.value(xs,R.run(S.Query{S.Visit{sub,tail}},q,1n,xs,ys,D.At{i},d))
    %Equal.sym(S.Value,G.execute(body,frame,q),F.inspect(check,p,image,code,a,b,c,xs,ys,i,d,18n,env),
      F.aligned(check,p,image,code,a,b,c,xs,ys,i,d,18n,env)) : {_ == goal : S.Value}
    Q.dispatch(check,sub,tail,p,xs,ys,i,d,G.execute(image,I.input(xs,ys,i,scope),q),
      F.caller(check,p,code,a,b,c,i,d,scope),
      out =>
        +out = out
        searched(check,p,xs,ys,total,i,scope,count,out,U.root(check,sub,tail,xs,ys,i,d,out,ok)),
      good(check,sub,tail,p,xs,ys,total,i,d,scope,code,a,b,c,{==},count,ok,child,structs,enums,tuples))
