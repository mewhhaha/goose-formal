import Base
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./RelativeBranch.bend as B
import ./RelativeCache.bend as K
import ./RelativeFrame.bend as F
import ./RelativeRule.bend as Q
import ./RelativeVisit.bend as V
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Signed.bend as Z
import ./StorageGraph.bend as H
import ./StorageRule.bend as R

# The value of one query. Its branches stay open. They receive the
# cached code and the row index that the source borrowed.
def Scope() -> Type:
  @+hit: S.Value -> @+at: S.Value -> S.Value

def Scan() -> Type:
  @+hit: S.Value -> @+at: S.Value -> @+z: S.Value -> @+j: S.Value -> S.Value

def pick(check: Bool,p: S.Policy,+i: Nat,k: Nat,+r: S.Value,body: Scope(),+hit: S.Value) -> S.Value:
  S.choose(F.ne(hit,0n),S.apply(~S.pair,F.eq(hit,2n),r),
    S.bind(F.borrow(r,5n,S.word(i)),+at => K.commit(check,p,i,k,body(hit,at))))

def inspect(+own: Bool,+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            body: Scope()) -> S.Value:
  +r = Y.input(xs,ys)
  +k = Q.shift(own)
  S.choose(Y.guard(i,ys),S.apply(~S.pair,S.bit(False{}),r),
    S.bind(K.read(check,p,ys,i,k),+hit => pick(check,p,i,k,r,body,hit)))

def element(child: G.Expr,+own: Bool,p: S.Policy,+r: S.Value,+i: Nat,env: G.Env) -> Scope():
  +hit => +at => F.submit(child,p,F.scope(S.word(Q.shift(own)),hit,at,F.input(r,S.word(i),S.bit(own),env)),r,F.column(r,5n,at,1n),S.bit(own))

def fields(rest: G.Expr,+own: Bool,p: S.Policy,+r: S.Value,+i: Nat,env: G.Env) -> Scan():
  +hit => +at => +z => +j => G.execute(rest,F.enter(z,j,F.scope(S.word(Q.shift(own)),hit,at,F.input(r,S.word(i),S.bit(own),env))),p)

def whole(child: G.Expr,rest: G.Expr,+own: Bool,+p: S.Policy,+r: S.Value,+i: Nat,+env: G.Env) -> Scope():
  +hit => +at => F.branch(r,S.bit(own),at,element(child,own,p,r,i,env)(hit,at),fields(rest,own,p,r,i,env)(hit,at))

# First run the part that picks the shift, then the rest at any shift.
def entered(+check: Bool,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+own: Bool,+r: S.Value,+v: S.Value,+env: G.Env) ->
  {G.execute(G.Block{F.region(check,child,rest)},F.input(r,v,S.bit(own),env),p) ==
   S.choose(F.either(F.lt(v),S.binary(S.SignedGe{},S.Exact{},v,S.length(S.member(r,5n)))),S.apply(~S.pair,S.bit(False{}),r),
     G.execute(F.core(check,child,rest),G.Bind{3n,S.word(Q.shift(own)),G.Bind{3n,S.word(8n),F.input(r,v,S.bit(own),env)}},p)) : S.Value}:
  match p own:
    case S.Exact{} True{}: {==}
    case S.Exact{} False{}: {==}
    case S.Modulo{m} True{}: {==}
    case S.Modulo{m} False{}: {==}

def open(child: G.Expr,rest: G.Expr,+p: S.Policy,+r: S.Value,+o: S.Value,+i: Nat,+k: Nat,+env: G.Env) -> Scope():
  +hit => +at =>
    +frame = F.scope(S.word(k),hit,at,F.input(r,S.word(i),o,env))
    F.branch(r,o,at,F.submit(child,p,frame,r,F.column(r,5n,at,1n),o),+z => +j => G.execute(rest,F.enter(z,j,frame),p))

def continued(+check: Bool,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+k: Nat,+own: Bool,+env: G.Env) ->
  {G.execute(F.core(check,child,rest),G.Bind{3n,S.word(k),G.Bind{3n,S.word(8n),F.input(Y.input(xs,ys),S.word(i),S.bit(own),env)}},K.policy(check,p)) ==
   S.bind(K.read(check,K.policy(check,p),ys,i,k),+hit => pick(check,K.policy(check,p),i,k,Y.input(xs,ys),
     open(child,rest,K.policy(check,p),Y.input(xs,ys),S.bit(own),i,k,env),hit)) : S.Value}:
  match check p:
    case True{} _: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def aligned(+check: Bool,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+own: Bool,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(G.Block{F.region(check,child,rest)},F.input(Y.input(xs,ys),S.word(i),S.bit(own),env),K.policy(check,p)) ==
   inspect(own,check,K.policy(check,p),xs,ys,i,whole(child,rest,own,K.policy(check,p),Y.input(xs,ys),i,env)) : S.Value}:
  +r = Y.input(xs,ys)
  +q = K.policy(check,p)
  +v = S.word(i)
  +k = Q.shift(own)
  +stop = S.apply(~S.pair,S.bit(False{}),r)
  +goal = inspect(own,check,q,xs,ys,i,whole(child,rest,own,q,r,i,env))
  +inner : G.Env = G.Bind{3n,S.word(k),G.Bind{3n,S.word(8n),F.input(r,v,S.bit(own),env)}}
  %Equal.sym(S.Value,G.execute(G.Block{F.region(check,child,rest)},F.input(r,v,S.bit(own),env),q),
    S.choose(Y.guard(i,ys),stop,G.execute(F.core(check,child,rest),inner,q)),entered(check,q,child,rest,own,r,v,env)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,G.execute(F.core(check,child,rest),inner,q),
    S.bind(K.read(check,q,ys,i,k),+hit => pick(check,q,i,k,r,open(child,rest,q,r,S.bit(own),i,k,env),hit)),
    continued(check,p,child,rest,xs,ys,i,k,own,env)) : {S.choose(Y.guard(i,ys),stop,_) == goal : S.Value}
  {==}

def either(+a: Bool,+b: Bool) -> {F.either(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def settled(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {F.settle(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},_}: {==}

def borrowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {F.borrow(Y.input(xs,ys),5n,S.word(i)) == S.word(i) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{S.row_at(ys,i)}}),S.word(i))) == S.word(i) : S.Value}
  {==}

# Start the scan at the first field. A bad declaration has no cursor.
def scanned(+check: Bool,+s: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+rest: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+env: G.Env,+hit: S.Value,+at: D.Cursor,row: V.Row(ys,i,tuple),ok: H.Need(check,s,xs,ys,at),
            bad: {Q.run(s,own,p,tuple,xs,ys,D.Outside{}) == X.Failed{} : X.Reply},more: V.Walk(check,s,rest,own,p,xs)) ->
  {S.bind(D.index(at),+j => F.settle(fields(rest,own,p,Y.input(xs,ys),i,env)(hit,S.word(i),S.boundary(True{},0n),j))) ==
   X.value(xs,Q.run(s,own,p,tuple,xs,ys,at)) : S.Value}:
  match at:
    case D.Outside{}:
      %Equal.sym(X.Reply,Q.run(s,own,p,tuple,xs,ys,D.Outside{}),X.Failed{},bad) : {S.Fault{} == X.value(xs,_) : S.Value}
      {==}
    case D.NoFields{}:
      +frame = F.enter(S.boundary(True{},0n),D.index(D.NoFields{}),F.scope(S.word(Q.shift(own)),hit,S.word(i),F.input(Y.input(xs,ys),S.word(i),S.bit(own),env)))
      +r = Q.run(s,own,p,tuple,xs,ys,D.NoFields{})
      %Equal.sym(S.Value,G.execute(rest,frame,p),X.value(xs,r),more(ys,D.NoFields{},i,tuple,frame,{==},{==},{==},{==},{==},row,ok)) :
        {F.settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)
    case D.At{+j}:
      +frame = F.enter(S.boundary(True{},0n),S.word(j),F.scope(S.word(Q.shift(own)),hit,S.word(i),F.input(Y.input(xs,ys),S.word(i),S.bit(own),env)))
      +r = Q.run(s,own,p,tuple,xs,ys,D.At{j})
      %Equal.sym(S.Value,G.execute(rest,frame,p),X.value(xs,r),more(ys,D.At{j},i,tuple,frame,{==},{==},{==},{==},{==},row,ok)) :
        {F.settle(_) == X.value(xs,r) : S.Value}
      settled(xs,r)

# Both recursive edges follow from the rank of this query.
def edge(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         out: {X.outside(i,ys) == False{} : Bool},ok: H.Need(check,S.Query{S.Visit{sub,tail}},xs,ys,D.At{i})) ->
  {Bool.pick(Bool,check,H.edge(sub,tail,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool}:
  match check:
    case False{}: {==}
    case True{}: H.follow(sub,tail,xs,ys,i,out,ok)

def small(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: H.Need(check,S.Query{S.Visit{sub,tail}},xs,ys,D.At{i})) ->
  K.Small(check,i):
  match check:
    case False{}: {==}
    case True{}: H.narrow(sub,tail,xs,ys,i,out,ok)

def within(+check: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  K.Inside(check,ys,i):
  match check:
    case False{}: {==}
    case True{}: inside

def item(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         arr: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool},
         shut: {R.closed(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n)) == True{} : Bool},
         need: {Bool.pick(Bool,check,H.edge(sub,tail,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool}) ->
  H.Need(check,sub,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)}):
  +row = S.row_at(ys,i)
  +child = H.valid(sub,xs,ys,D.At{S.cell(row,1n)})
  +rest = H.valid(S.Visit{sub,tail},xs,ys,R.first(xs,row))
  %shut : {Bool.pick(Bool,check,Bool.or(Bool.not(_),child),True{}) == True{} : Bool}
  %arr : {Bool.pick(Bool,check,Bool.pick(Bool,_,H.element(row,child),rest),True{}) == True{} : Bool}
  need

def body(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         other: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
         need: {Bool.pick(Bool,check,H.edge(sub,tail,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool}) ->
  H.Need(check,S.Visit{sub,tail},xs,ys,R.first(xs,S.row_at(ys,i))):
  +row = S.row_at(ys,i)
  +child = H.valid(sub,xs,ys,D.At{S.cell(row,1n)})
  +rest = H.valid(S.Visit{sub,tail},xs,ys,R.first(xs,row))
  %other : {Bool.pick(Bool,check,Bool.pick(Bool,_,H.element(row,child),rest),True{}) == True{} : Bool}
  need

def direct(+check: Bool,+sub: S.Schedule,+own: Bool,+p: S.Policy,+code: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+env: G.Env,+hit: S.Value,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           ok: H.Need(check,sub,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)}),ih: V.Call(check,sub,code,own,p,xs)) ->
  {element(code,own,p,Y.input(xs,ys),i,env)(hit,S.word(i)) ==
   X.value(xs,Q.run(sub,own,p,False{},xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : S.Value}:
  +r = Y.input(xs,ys)
  +key = S.cell(S.row_at(ys,i),1n)
  +scope = F.scope(S.word(Q.shift(own)),hit,S.word(i),F.input(r,S.word(i),S.bit(own),env))
  %Equal.sym(S.Value,F.column(r,5n,S.word(i),1n),S.word(key),B.opened(xs,ys,i,1n,inside)) :
    {F.submit(code,p,scope,r,_,S.bit(own)) == X.value(xs,Q.run(sub,own,p,False{},xs,ys,D.At{key})) : S.Value}
  ih(ys,key,scope,ok)

def begin(rest: G.Expr,+own: Bool,p: S.Policy,r: S.Value,+i: Nat,env: G.Env,hit: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => F.settle(fields(rest,own,p,r,i,env)(hit,S.word(i),S.boundary(True{},0n),j)))

def branched(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+code: G.Expr,+rest: G.Expr,
             +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+hit: S.Value,
             +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             +need: {Bool.pick(Bool,check,H.edge(sub,tail,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool},
             ih: V.Call(check,sub,code,own,p,xs),more: V.Walk(check,S.Visit{sub,tail},rest,own,p,xs)) ->
  {F.branch(Y.input(xs,ys),S.bit(own),S.word(i),element(code,own,p,Y.input(xs,ys),i,env)(hit,S.word(i)),
     fields(rest,own,p,Y.input(xs,ys),i,env)(hit,S.word(i))) == X.value(xs,B.chosen(sub,tail,own,p,xs,ys,i)) : S.Value}:
  +r = Y.input(xs,ys)
  +at = R.first(xs,S.row_at(ys,i))
  +child = element(code,own,p,r,i,env)(hit,S.word(i))
  +begun = F.start(r,S.word(i),S.boundary(True{},0n))
  B.agree(sub,tail,own,p,xs,ys,i,child,begin(rest,own,p,r,i,env,hit,begun),inside,
    yes => shut => direct(check,sub,own,p,code,xs,ys,i,env,hit,inside,item(check,sub,tail,xs,ys,i,yes,shut,need),ih),
    no => (%Equal.sym(S.Value,begun,D.index(at),B.start(xs,ys,i,inside)) :
        {begin(rest,own,p,r,i,env,hit,_) == X.value(xs,Q.run(S.Visit{sub,tail},own,p,B.tupled(ys,i),xs,ys,at)) : S.Value}
      scanned(check,S.Visit{sub,tail},own,p,B.tupled(ys,i),rest,xs,ys,i,env,hit,at,(inside,{==}),body(check,sub,tail,xs,ys,i,no,need),{==},more)))

def found(+own: Bool,+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          body: Scope(),+old: Maybe<&2,D.Class>,+r: X.Reply,
          valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i),
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          miss: {body(S.word(0n),S.word(i)) == X.value(xs,r) : S.Value}) ->
  {S.bind(K.encode(old),+hit => pick(check,K.policy(check,p),i,Q.shift(own),Y.input(xs,ys),body,hit)) ==
   X.value(xs,X.select(ys,old,Q.commit(own,i,r))) : S.Value}:
  match old:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      +q = K.policy(check,p)
      +v = Y.input(xs,ys)
      +z = S.word(0n)
      +goal = X.value(xs,Q.commit(own,i,r))
      %Equal.sym(S.Value,F.borrow(v,5n,S.word(i)),S.word(i),borrowed(xs,ys,i,inside)) :
        {S.bind(_,+at => K.commit(check,q,i,Q.shift(own),body(z,at))) == goal : S.Value}
      %Equal.sym(S.Value,body(z,S.word(i)),X.value(xs,r),miss) :
        {K.commit(check,q,i,Q.shift(own),_) == goal : S.Value}
      K.written(own,check,p,xs,i,r,valid,small)

def probed(+own: Bool,+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           body: Scope(),+r: X.Reply,+fits: Bool,
           valid: {D.valid_key(K.policy(check,p),i) == fits : Bool},small: K.Small(check,i),
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           miss: {body(S.word(0n),S.word(i)) == X.value(xs,r) : S.Value}) ->
  {S.bind(S.within(fits,K.encode(Q.lookup(own,ys,i))),+hit => pick(check,K.policy(check,p),i,Q.shift(own),Y.input(xs,ys),body,hit)) ==
   X.value(xs,Bool.pick(X.Reply,fits,X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,r)),X.Failed{})) : S.Value}:
  match fits:
    case False{}: {==}
    case True{}: found(own,check,p,xs,ys,i,env,body,Q.lookup(own,ys,i),r,valid,small,inside,miss)

def routed(+own: Bool,+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           body: Scope(),+r: X.Reply,+skip: Bool,out: {X.outside(i,ys) == skip : Bool},
           small: @no: {X.outside(i,ys) == False{} : Bool} -> K.Small(check,i),
           miss: @no: {X.outside(i,ys) == False{} : Bool} ->
             {body(S.word(0n),S.word(i)) == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(skip),S.apply(~S.pair,S.bit(False{}),Y.input(xs,ys)),
     S.bind(K.read(check,K.policy(check,p),ys,i,Q.shift(own)),+hit => pick(check,K.policy(check,p),i,Q.shift(own),Y.input(xs,ys),body,hit))) ==
   X.value(xs,Bool.pick(X.Reply,skip,X.Flagged{False{},ys},
     Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
       X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,r)),X.Failed{}))) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}:
      +out = out
      +q = K.policy(check,p)
      +fits = D.valid_key(q,i)
      +inside = H.inside(i,ys,out)
      +small = small(out)
      +goal = X.value(xs,Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),fits),X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,r)),X.Failed{}))
      %Equal.sym(S.Value,K.read(check,q,ys,i,Q.shift(own)),S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),fits),K.encode(Q.lookup(own,ys,i))),
        K.loaded(own,check,q,ys,i,within(check,ys,i,inside),small)) :
        {S.bind(_,+hit => pick(check,q,i,Q.shift(own),Y.input(xs,ys),body,hit)) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
        {S.bind(S.within(Bool.and(_,fits),K.encode(Q.lookup(own,ys,i))),+hit => pick(check,q,i,Q.shift(own),Y.input(xs,ys),body,hit)) ==
         X.value(xs,Bool.pick(X.Reply,Bool.and(_,fits),X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,r)),X.Failed{})) : S.Value}
      probed(own,check,p,xs,ys,i,env,body,r,fits,{==},small,inside,miss(out))

def simulate(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+code: G.Expr,+rest: G.Expr,
             ih: V.Call(check,sub,code,own,K.policy(check,p),xs),more: V.Walk(check,S.Visit{sub,tail},rest,own,K.policy(check,p),xs)) ->
  V.Call(check,S.Query{S.Visit{sub,tail}},G.Block{F.region(check,code,rest)},own,K.policy(check,p),xs):
  +ys => +i => +env => ok =>
    +ok = ok
    +q = K.policy(check,p)
    +r = Y.input(xs,ys)
    +n = Q.shift(own)
    +goal = X.value(xs,Q.run(S.Query{S.Visit{sub,tail}},own,q,False{},xs,ys,D.At{i}))
    %Equal.sym(S.Value,G.execute(G.Block{F.region(check,code,rest)},F.input(r,S.word(i),S.bit(own),env),q),
      inspect(own,check,q,xs,ys,i,whole(code,rest,own,q,r,i,env)),aligned(check,p,code,rest,own,xs,ys,i,env)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,Y.guard(i,ys),S.bit(X.outside(i,ys)),
      either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
      {S.choose(_,S.apply(~S.pair,S.bit(False{}),r),S.bind(K.read(check,q,ys,i,n),+hit => pick(check,q,i,n,r,whole(code,rest,own,q,r,i,env),hit))) == goal : S.Value}
    routed(own,check,p,xs,ys,i,env,whole(code,rest,own,q,r,i,env),
      B.chosen(sub,tail,own,q,xs,ys,i),X.outside(i,ys),{==},
      out => small(check,sub,tail,xs,ys,i,out,ok),
      out =>
        +out = out
        branched(check,sub,tail,own,q,code,rest,xs,ys,i,env,S.word(0n),H.inside(i,ys,out),edge(check,sub,tail,xs,ys,i,out,ok),ih,more))
