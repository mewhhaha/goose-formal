import Base
import ./BINDINGS.bend as BND
import ./Bits.bend as B
import ./FrameBody.bend as E
import ./FrameCache.bend as K
import ./FrameCacheSource.bend as Y
import ./FrameCalls.bend as N
import ./FrameCode.bend as F
import ./FrameRows.bend as H
import ./FrameRule.bend as R
import ./FrameShape.bend as Shape
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as L
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as T
import ./RegionRule.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as A
import ./SizeClass.bend as D
import ./SizeRoot.bend as O
import ./TailCount.bend as W
import ./TailRule.bend as U

# The nested calls, as facts about one receiver table.
def Images(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @fit: V.Fit(m,xs,ys) -> @out: {X.outside(i,ys) == False{} : Bool} ->
    {N.image(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(F.way(m),xs,ys,i)) : S.Value}

def Runs(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @fit: V.Fit(m,xs,ys) ->
    {N.run(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,U.self(F.way(m),xs,ys,i)) : S.Value}

def Roots(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
    @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
    {N.root(m,env,V.receiver(xs,ys),S.word(i)) == O.result(xs,S.row_at(ys,i),True{}) : S.Value}

def Tails(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @fit: V.Fit(m,xs,ys) ->
    {N.tail(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.tailed(F.way(m),xs,ys,i)) : S.Value}

def Regions(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @fit: V.Fit(m,xs,ys) ->
    {N.region(m,env,V.receiver(xs,ys),S.word(i)) == C.value(xs,R.width(F.way(m),xs,ys,i)) : S.Value}

def Prepares(+m: F.Mode,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
    {N.prepare(m,env,V.receiver(xs,ys),S.word(i)) ==
     Bool.pick(S.Value,U.strict(F.way(m)),S.within(A.small(i),T.prepare(F.policy(m),V.receiver(xs,ys),i)),T.prepare(F.policy(m),V.receiver(xs,ys),i)) : S.Value}

# The rule's two continuations for one schedule node.
def child(+m: F.Mode,s: S.Schedule,xs: List<&2,List<&2,Nat>>) -> R.Child():
  H.below(s,F.way(m),xs)

def fields(+m: F.Mode,s: S.Schedule,xs: List<&2,List<&2,Nat>>) -> R.Fields():
  H.loops(s,F.way(m),xs)

def rebuilt(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+r: C.Reply) -> {E.again(m,C.value(xs,r)) == C.value(xs,r) : S.Value}:
  match m r:
    case F.Model{} C.Failed{}: {==}
    case F.Model{} C.Width{w,ys}: {==}
    case F.Source{_,_,_} _: {==}

def checked(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+r: C.Reply) -> {V.pass(E.again(m,C.value(xs,r))) == C.value(xs,r) : S.Value}:
  %Equal.sym(S.Value,E.again(m,C.value(xs,r)),C.value(xs,r),rebuilt(m,xs,r)) : {V.pass(_) == C.value(xs,r) : S.Value}
  V.passed(xs,r)

def moved(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+n: Nat,+zs: List<&2,List<&2,Nat>>,same: {S.rows(zs) == n : Nat},
          fit: {V.extent(m,n,S.rows(xs)) == [n,S.rows(xs)] : List<&2,Nat>}) -> V.Fit(m,xs,zs):
  %Equal.sym(Nat,S.rows(zs),n,same) : {V.extent(m,_,S.rows(xs)) == [_,S.rows(xs)] : List<&2,Nat>}
  fit

# The nested trees were resolved for tables of this size.
def Sized(m: F.Mode,+xs: List<&2,List<&2,Nat>>,+n: Nat) -> Data:
  {V.extent(m,n,S.rows(xs)) == [n,S.rows(xs)] : List<&2,Nat>}

# The region pointer is added to the size after the tag.
def pointed(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+n: Nat,+r: C.Reply) ->
  {V.pass(S.chain(S.chain(C.value(xs,r),
      +x => S.bind(S.second(x),+q => V.pair(S.binary(S.SignedGt{},S.Exact{},S.first(x),S.word(0n)),q))),
    +x => S.bind(S.second(x),+q => S.choose(S.first(x),
      V.pair(S.calculate(S.Plus{},False{},p,S.word(n),S.word(8n)),q),V.pair(S.word(n),q))))) ==
   C.value(xs,R.region(p,n,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+w,+ys}:
      +yes = Cmp.is_gt(Z.compare(w,0n))
      +a = R.plus(p,n,8n,ys)
      +b : C.Reply = C.Width{n,ys}
      +out = R.region(p,n,C.Width{w,ys})
      +two = V.pair(S.calculate(S.Plus{},False{},p,S.word(n),S.word(8n)),V.receiver(xs,ys))
      %Equal.sym(S.Value,two,C.value(xs,a),V.sum(p,xs,ys,n,8n)) :
        {V.pass(S.choose(S.bit(yes),_,C.value(xs,b))) == C.value(xs,out) : S.Value}
      %Equal.sym(S.Value,S.choose(S.bit(yes),C.value(xs,a),C.value(xs,b)),C.value(xs,out),V.pick(xs,yes,a,b)) :
        {V.pass(_) == C.value(xs,out) : S.Value}
      V.passed(xs,out)

# A sum of two words is a word, or a fault where it must fit and doesn't.
def fits(p: S.Policy,+a: Nat,+n: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Plus{},63n,a,n)
    case S.Modulo{_}: True{}

def total(p: S.Policy,+a: Nat,+n: Nat) -> Nat:
  match p:
    case S.Exact{}: S.sum(64n,a,n)
    case S.Modulo{_}: S.sum(64n,a,n)

def settled(+p: S.Policy,+a: Nat,+n: Nat) ->
  {S.calculate(S.Plus{},False{},p,S.word(a),S.word(n)) == S.checked(fits(p,a,n),total(p,a,n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def within(env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,k: S.Value) -> G.Env:
  G.Bind{BND.at(2n),k,G.Bind{BND.at(162n),S.word(a),G.Bind{BND.at(0n),V.receiver(xs,ys),G.Bind{BND.at(167n),C.value(xs,C.Width{a,ys}),env}}}}

def ended(+m: F.Mode,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat,+valid: Bool,+n: Nat,fit: V.Fit(m,xs,ys),region: Regions(m,xs)) ->
  {S.bind(S.checked(valid,n),+k => V.pass(E.tagged(m,within(env,xs,ys,a,k),V.receiver(xs,ys),S.word(i),k))) ==
   C.value(xs,R.tagged(F.way(m),xs,i,Q.add(S.checked(valid,n),ys))) : S.Value}:
  match valid:
    case False{}: {==}
    case True{}:
      +r = R.width(F.way(m),xs,ys,i)
      %Equal.sym(S.Value,N.region(m,within(env,xs,ys,a,S.word(n)),V.receiver(xs,ys),S.word(i)),C.value(xs,r),region(ys,i,within(env,xs,ys,a,S.word(n)),fit)) :
        {V.pass(S.chain(S.chain(_,
            +x => S.bind(S.second(x),+q => V.pair(S.binary(S.SignedGt{},S.Exact{},S.first(x),S.word(0n)),q))),
          +x => S.bind(S.second(x),+q => S.choose(S.first(x),
            V.pair(S.calculate(S.Plus{},False{},F.policy(m),S.word(n),S.word(8n)),q),V.pair(S.word(n),q))))) ==
         C.value(xs,R.region(F.policy(m),n,r)) : S.Value}
      pointed(F.policy(m),xs,n,r)

def offset(+m: F.Mode,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: Bool,+a: Nat,+n: Nat,fit: V.Fit(m,xs,ys),region: Regions(m,xs)) ->
  {S.bind(S.calculate(S.Plus{},False{},F.policy(m),S.within(ok,S.word(a)),S.word(n)),+k =>
     V.pass(E.tagged(m,within(env,xs,ys,n,k),V.receiver(xs,ys),S.word(i),k))) ==
   C.value(xs,Bool.pick(C.Reply,ok,R.tagged(F.way(m),xs,i,R.plus(F.policy(m),a,n,ys)),C.Failed{})) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +p = F.policy(m)
      %Equal.sym(S.Value,S.calculate(S.Plus{},False{},p,S.word(a),S.word(n)),S.checked(fits(p,a,n),total(p,a,n)),settled(p,a,n)) :
        {S.bind(_,+k => V.pass(E.tagged(m,within(env,xs,ys,n,k),V.receiver(xs,ys),S.word(i),k))) ==
         C.value(xs,R.tagged(F.way(m),xs,i,Q.add(_,ys))) : S.Value}
      ended(m,env,xs,ys,i,n,fits(p,a,n),total(p,a,n),fit,region)

def paid(+m: F.Mode,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+r: C.Reply,held: H.Kept(n,r),fit: Sized(m,xs,n),region: Regions(m,xs)) ->
  {E.payload(m,env,S.word(i),S.word(i),C.value(xs,r)) == C.value(xs,R.payload(F.way(m),xs,i,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+w,+ys}: offset(m,env,xs,ys,i,Nat.is_lt(i,S.rows(ys)),S.cell(S.row_at(ys,i),11n),w,moved(m,xs,n,ys,held,fit),region)

# A loop starts at the first field, below the locals of its branch.
def Local(env: G.Env,slot: Nat,v: S.Value) -> Data:
  {G.lookup(env,slot) == v : S.Value}

def scanned(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +ok: Bool,+j: Nat,+a: Nat,+r: Local(G.Bind{F.cursor(g),S.word(j),env},BND.at(0n),V.receiver(xs,ys)),
            +c: Local(G.Bind{F.cursor(g),S.word(j),env},F.cursor(g),S.word(j)),
            +n: Local(G.Bind{F.cursor(g),S.word(j),env},F.size(g),S.word(a)),fit: V.Fit(m,xs,ys),ih: V.Walk(m,S.Visit{s,t},xs)) ->
  {E.scan(m,S.Visit{s,t},g,env,V.receiver(xs,ys),S.within(ok,S.word(j)),S.word(a)) ==
   C.value(xs,fields(m,S.Visit{s,t},xs)(g,ys,Bool.pick(D.Cursor,ok,D.At{V.index(g,j)},D.Outside{}),a)) : S.Value}:
  match ok:
    case True{}:
      +q = V.reply(m,S.Visit{s,t},g,xs,ys,j,a)
      +e : G.Env = G.Bind{F.cursor(g),S.word(j),env}
      %Equal.sym(S.Value,V.walk(m,S.Visit{s,t},g,e,xs,ys,j,a),C.value(xs,q),ih(g,ys,j,a,e,fit,r,c,n)) :
        {V.pass(E.again(m,_)) == C.value(xs,q) : S.Value}
      checked(m,xs,q)
    case False{}: {==}

def variants(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ok: Bool,+j: Nat,+o: Local(env,BND.at(0n),V.receiver(xs,ys)),+z: Local(env,BND.at(162n),S.word(0n)),
             +fit: V.Fit(m,xs,ys),ih: V.Walk(m,S.Visit{s,t},xs),region: Regions(m,xs)) ->
  {E.variants(m,S.Visit{s,t},env,V.receiver(xs,ys),S.word(i),S.word(i),S.within(ok,S.word(j))) ==
   C.value(xs,R.payload(F.way(m),xs,i,fields(m,S.Visit{s,t},xs)(R.Payloads{},ys,
     Bool.pick(D.Cursor,ok,D.At{V.index(R.Payloads{},j)},D.Outside{}),0n))) : S.Value}:
  match ok:
    case True{}:
      +r = V.reply(m,S.Visit{s,t},R.Payloads{},xs,ys,j,0n)
      +e : G.Env = G.Bind{BND.at(163n),S.word(j),env}
      %Equal.sym(S.Value,V.walk(m,S.Visit{s,t},R.Payloads{},e,xs,ys,j,0n),C.value(xs,r),ih(R.Payloads{},ys,j,0n,e,fit,o,{==},z)) :
        {E.payload(m,e,S.word(i),S.word(i),E.again(m,_)) == C.value(xs,R.payload(F.way(m),xs,i,r)) : S.Value}
      %Equal.sym(S.Value,E.again(m,C.value(xs,r)),C.value(xs,r),rebuilt(m,xs,r)) :
        {E.payload(m,e,S.word(i),S.word(i),_) == C.value(xs,R.payload(F.way(m),xs,i,r)) : S.Value}
      paid(m,e,xs,S.rows(ys),i,r,H.frame(S.Visit{s,t},F.way(m),R.Payloads{},xs,ys,D.At{V.index(R.Payloads{},j)},0n),fit,region)
    case False{}: {==}

def arms(a: S.Value,b: S.Value,c: S.Value,x: S.Value,y: S.Value,z: S.Value,w: S.Value) -> S.Value:
  S.choose(a,x,S.choose(b,y,S.choose(c,z,w)))

# The class of the type decides among the three aggregates.
def exposed(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: Bool) -> S.Value:
  +r = V.receiver(xs,ys)
  +row = S.row_at(ys,i)
  +k = S.within(ok,S.word(S.cell(row,0n)))
  +d = S.within(ok,S.word(S.cell(row,3n)))
  +n = S.within(ok,S.word(S.cell(row,7n)))
  +live = S.binary(S.SignedGe{},S.Exact{},d,S.word(0n))
  +first = V.column(r,4n,d,4n)
  arms(V.both(V.eq(k,8n),live),V.eq(k,13n),V.both(V.eq(k,9n),live),
    S.bind(n,+a => E.scan(m,s,R.Record{},G.Bind{BND.at(2n),a,env},r,first,a)),
    E.scan(m,s,R.Items{},env,r,S.within(ok,S.word(S.cell(row,4n))),S.word(0n)),
    E.variants(m,s,G.Bind{BND.at(162n),S.word(0n),env},r,S.word(i),S.word(i),first),
    V.pair(n,r))

def expose(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {E.aggregate(m,s,env,V.receiver(xs,ys),S.word(i),S.word(i)) == exposed(m,s,env,xs,ys,i,Nat.is_lt(i,S.rows(ys))) : S.Value}:
  {==}

def decided(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+row: List<&2,Nat>,+a: Bool,+b: Bool,+c: Bool,
            +s: S.Schedule) ->
  {arms(S.bit(a),S.bit(b),S.bit(c),
     C.value(xs,fields(m,s,xs)(R.Record{},ys,R.declared(xs,S.cell(row,3n)),S.cell(row,7n))),
     C.value(xs,fields(m,s,xs)(R.Items{},ys,D.At{S.cell(row,4n)},0n)),
     C.value(xs,R.payload(F.way(m),xs,i,fields(m,s,xs)(R.Payloads{},ys,R.declared(xs,S.cell(row,3n)),0n))),
     C.value(xs,C.Width{S.cell(row,7n),ys})) ==
   C.value(xs,R.aggregate(F.way(m),xs,ys,i,
     Bool.pick(R.Decision,a,R.Fold{R.Record{},R.declared(xs,S.cell(row,3n)),S.cell(row,7n)},
       Bool.pick(R.Decision,b,R.Fold{R.Items{},D.At{S.cell(row,4n)},0n},
         Bool.pick(R.Decision,c,R.Fold{R.Payloads{},R.declared(xs,S.cell(row,3n)),0n},R.Fixed{S.cell(row,7n)}))),fields(m,s,xs))) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def aggregated(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
               +o: Local(env,BND.at(0n),V.receiver(xs,ys)),+z: Local(env,BND.at(2n),S.word(0n)),+fit: V.Fit(m,xs,ys),
               ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),region: Regions(m,xs)) ->
  {exposed(m,S.Visit{s,t},env,xs,ys,i,True{}) ==
   C.value(xs,R.aggregate(F.way(m),xs,ys,i,R.decide(xs,S.row_at(ys,i)),fields(m,S.Visit{s,t},xs))) : S.Value}:
  +w : S.Schedule = S.Visit{s,t}
  +row = S.row_at(ys,i)
  +r = V.receiver(xs,ys)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +n = S.cell(row,7n)
  +live = D.nonnegative(d)
  +in = Nat.is_lt(d,S.rows(xs))
  +j = S.cell(S.row_at(xs,d),4n)
  +a = Bool.and(Nat.is_eq(k,8n),live)
  +b = Nat.is_eq(k,13n)
  +c = Bool.and(Nat.is_eq(k,9n),live)
  +e1 : G.Env = G.Bind{BND.at(2n),S.word(n),env}
  +e3 : G.Env = G.Bind{BND.at(162n),S.word(0n),env}
  +x0 = E.scan(m,w,R.Record{},e1,r,S.within(in,S.word(j)),S.word(n))
  +y0 = E.scan(m,w,R.Items{},env,r,S.word(S.cell(row,4n)),S.word(0n))
  +z0 = E.variants(m,w,e3,r,S.word(i),S.word(i),S.within(in,S.word(j)))
  +e0 = C.value(xs,C.Width{n,ys})
  +x1 = C.value(xs,fields(m,w,xs)(R.Record{},ys,R.declared(xs,d),n))
  +y1 = C.value(xs,fields(m,w,xs)(R.Items{},ys,D.At{S.cell(row,4n)},0n))
  +z1 = C.value(xs,R.payload(F.way(m),xs,i,fields(m,w,xs)(R.Payloads{},ys,R.declared(xs,d),0n)))
  +want = C.value(xs,R.aggregate(F.way(m),xs,ys,i,R.decide(xs,row),fields(m,w,xs)))
  %Equal.sym(S.Value,V.both(S.bit(Nat.is_eq(k,8n)),S.bit(live)),S.bit(a),T.both(Nat.is_eq(k,8n),live)) :
    {arms(_,S.bit(b),V.both(S.bit(Nat.is_eq(k,9n)),S.bit(live)),x0,y0,z0,e0) == want : S.Value}
  %Equal.sym(S.Value,V.both(S.bit(Nat.is_eq(k,9n)),S.bit(live)),S.bit(c),T.both(Nat.is_eq(k,9n),live)) :
    {arms(S.bit(a),S.bit(b),_,x0,y0,z0,e0) == want : S.Value}
  %Equal.sym(S.Value,x0,x1,scanned(m,s,t,R.Record{},e1,xs,ys,in,j,n,o,{==},{==},fit,ih1)) :
    {arms(S.bit(a),S.bit(b),S.bit(c),_,y0,z0,e0) == want : S.Value}
  %Equal.sym(S.Value,y0,y1,scanned(m,s,t,R.Items{},env,xs,ys,True{},S.cell(row,4n),0n,o,{==},z,fit,ih2)) :
    {arms(S.bit(a),S.bit(b),S.bit(c),x1,_,z0,e0) == want : S.Value}
  %Equal.sym(S.Value,z0,z1,variants(m,s,t,e3,xs,ys,i,in,j,o,{==},fit,ih3,region)) :
    {arms(S.bit(a),S.bit(b),S.bit(c),x1,y1,_,e0) == want : S.Value}
  decided(m,xs,ys,i,row,a,b,c,w)

# A relative tail needs its last field and that field's type.
def lasted(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+k: Nat,
           fit: V.Fit(m,xs,ys),valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs)) ->
  {V.plus(F.policy(m),8n,V.call(m,s,env,xs,ys,S.widen32(S.within(a,S.within(b,S.word(k)))))) ==
   C.value(xs,Bool.pick(C.Reply,Bool.and(a,b),R.add(F.policy(m),8n,child(m,s,xs)(ys,B.extend(31n,32n,k))),C.Failed{})) : S.Value}:
  match a b:
    case True{} True{}:
      +key = B.extend(31n,32n,k)
      +r = V.answer(m,s,xs,ys,key)
      %Equal.sym(S.Value,V.call(m,s,env,xs,ys,S.word(key)),C.value(xs,r),ih(ys,key,env,fit)) :
        {V.plus(F.policy(m),8n,_) == C.value(xs,R.add(F.policy(m),8n,r)) : S.Value}
      V.added(F.policy(m),xs,8n,r)
    case True{} False{}:
      %Equal.sym(S.Value,V.call(m,s,env,xs,ys,S.Fault{}),S.Fault{},V.invalid(m,s,env,xs,ys,valid)) :
        {V.plus(F.policy(m),8n,_) == S.Fault{} : S.Value}
      {==}
    case False{} _:
      %Equal.sym(S.Value,V.call(m,s,env,xs,ys,S.Fault{}),S.Fault{},V.invalid(m,s,env,xs,ys,valid)) :
        {V.plus(F.policy(m),8n,_) == S.Fault{} : S.Value}
      {==}

def reach(+xs: List<&2,List<&2,Nat>>,+ok: Bool,+t: Nat) ->
  {S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.within(ok,S.word(t)),S.word(10n))) ==
   S.within(ok,S.within(Nat.is_lt(t,S.rows(xs)),S.word(S.cell(S.row_at(xs,t),10n)))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def ending(env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{BND.at(0n),V.receiver(xs,ys),G.Bind{BND.at(146n),V.pair(S.word(8n),V.receiver(xs,ys)),env}}

def finished(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             fit: V.Fit(m,xs,ys),valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs)) ->
  {E.last(m,s,env,V.receiver(xs,ys),S.word(i)) ==
   C.value(xs,Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),Nat.is_lt(S.cell(S.row_at(ys,i),16n),S.rows(xs))),
     R.add(F.policy(m),8n,child(m,s,xs)(ys,D.wide(S.row_at(xs,S.cell(S.row_at(ys,i),16n)),10n))),C.Failed{})) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(ys))
  +t = S.cell(S.row_at(ys,i),16n)
  +in = Nat.is_lt(t,S.rows(xs))
  +k = S.cell(S.row_at(xs,t),10n)
  +out = Bool.pick(C.Reply,Bool.and(ok,in),R.add(F.policy(m),8n,child(m,s,xs)(ys,B.extend(31n,32n,k))),C.Failed{})
  %Equal.sym(S.Value,S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.within(ok,S.word(t)),S.word(10n))),
    S.within(ok,S.within(in,S.word(k))),reach(xs,ok,t)) :
    {V.plus(F.policy(m),8n,V.call(m,s,ending(env,xs,ys),xs,ys,S.widen32(_))) == C.value(xs,out) : S.Value}
  lasted(m,s,ending(env,xs,ys),xs,ys,ok,in,k,fit,valid,ih)

def bounded(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: Bool,
            +o: Local(env,BND.at(0n),V.receiver(xs,ys)),+z: Local(env,BND.at(2n),S.word(0n)),+fit: V.Fit(m,xs,ys),
            ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),region: Regions(m,xs)) ->
  {exposed(m,S.Visit{s,t},env,xs,ys,i,ok) ==
   C.value(xs,Bool.pick(C.Reply,ok,R.aggregate(F.way(m),xs,ys,i,R.decide(xs,S.row_at(ys,i)),fields(m,S.Visit{s,t},xs)),C.Failed{})) : S.Value}:
  match ok:
    case True{}: aggregated(m,s,t,env,xs,ys,i,o,z,fit,ih1,ih2,ih3,region)
    case False{}: {==}

# The locals after a call that answered with a flag.
def flagged(env: G.Env,slot: Nat,xs: List<&2,List<&2,Nat>>,b: Bool,ys: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{slot,X.value(xs,X.Flagged{b,ys}),env}

def related(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+w: X.Reply,
            held: W.Count(n,w),fit: Sized(m,xs,n),z: Local(env,BND.at(2n),S.word(0n)),
            valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),
            ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),region: Regions(m,xs)) ->
  {E.relative(m,s,S.Visit{s,t},env,S.word(i),S.word(i),X.value(xs,w)) ==
   C.value(xs,R.tail(F.way(m),xs,i,w,child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  match w:
    case X.Failed{}: {==}
    case X.Flagged{True{},+ys}:
      finished(m,s,G.Bind{BND.at(0n),V.receiver(xs,ys),flagged(env,BND.at(145n),xs,True{},ys)},xs,ys,i,moved(m,xs,n,ys,held,fit),valid,ih)
    case X.Flagged{False{},+ys}:
      bounded(m,s,t,G.Bind{BND.at(0n),V.receiver(xs,ys),flagged(env,BND.at(145n),xs,False{},ys)},xs,ys,i,Nat.is_lt(i,S.rows(ys)),{==},z,
        moved(m,xs,n,ys,held,fit),ih1,ih2,ih3,region)

def owned(+m: F.Mode,+a: Bool,+in: Bool,+b: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +s: S.Schedule,+t: S.Schedule) ->
  {S.choose(S.choose(S.bit(a),S.within(in,S.bit(b)),S.bit(False{})),
     C.value(xs,fields(m,t,xs)(R.Owner{},ys,R.declared(xs,S.cell(S.row_at(ys,i),3n)),0n)),
     C.value(xs,R.tail(F.way(m),xs,i,R.tailed(F.way(m),xs,ys,i),child(m,s,xs),fields(m,t,xs)))) ==
   C.value(xs,R.owner(F.way(m),xs,ys,i,
     Bool.pick(Maybe<&2,Bool>,a,Bool.pick(Maybe<&2,Bool>,in,Some{b},None{}),Some{False{}}),child(m,s,xs),fields(m,t,xs))) : S.Value}:
  match a in b:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}

def start(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: Bool) -> S.Value:
  V.column(V.receiver(xs,ys),4n,S.within(ok,S.word(S.cell(S.row_at(ys,i),3n))),4n)

def begun(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +o: Local(env,BND.at(0n),V.receiver(xs,ys)),+z: Local(env,BND.at(2n),S.word(0n)),+fit: V.Fit(m,xs,ys),
          +live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},ih: V.Walk(m,S.Visit{s,t},xs)) ->
  {E.scan(m,S.Visit{s,t},R.Owner{},env,V.receiver(xs,ys),E.head(V.receiver(xs,ys),S.word(i)),S.word(0n)) ==
   C.value(xs,fields(m,S.Visit{s,t},xs)(R.Owner{},ys,R.declared(xs,S.cell(S.row_at(ys,i),3n)),0n)) : S.Value}:
  +d = S.cell(S.row_at(ys,i),3n)
  +want = C.value(xs,fields(m,S.Visit{s,t},xs)(R.Owner{},ys,R.declared(xs,d),0n))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    {E.scan(m,S.Visit{s,t},R.Owner{},env,V.receiver(xs,ys),start(xs,ys,i,_),S.word(0n)) == want : S.Value}
  scanned(m,s,t,R.Owner{},env,xs,ys,Nat.is_lt(d,S.rows(xs)),S.cell(S.row_at(xs,d),4n),0n,o,{==},z,fit,ih)

def three(+xs: List<&2,List<&2,Nat>>,+x: S.Value,+x1: S.Value,+a: S.Value,+a1: S.Value,+b: S.Value,+b1: S.Value,+out: C.Reply,
          test: {x == x1 : S.Value},yes: {a == a1 : S.Value},no: {b == b1 : S.Value},
          all: {S.choose(x1,a1,b1) == C.value(xs,out) : S.Value}) ->
  {V.pass(S.choose(x,a,b)) == C.value(xs,out) : S.Value}:
  +want = C.value(xs,out)
  %Equal.sym(S.Value,x,x1,test) : {V.pass(S.choose(_,a,b)) == want : S.Value}
  %Equal.sym(S.Value,a,a1,yes) : {V.pass(S.choose(x1,_,b)) == want : S.Value}
  %Equal.sym(S.Value,b,b1,no) : {V.pass(S.choose(x1,a1,_)) == want : S.Value}
  %Equal.sym(S.Value,S.choose(x1,a1,b1),want,all) : {V.pass(_) == want : S.Value}
  V.passed(xs,out)

def trailing(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +fit: V.Fit(m,xs,ys),z: Local(env,BND.at(2n),S.word(0n)),
             valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),
             ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
             tails: Tails(m,xs),region: Regions(m,xs)) ->
  {E.relative(m,s,S.Visit{s,t},env,S.word(i),S.word(i),N.tail(m,env,V.receiver(xs,ys),S.word(i))) ==
   C.value(xs,R.tail(F.way(m),xs,i,R.tailed(F.way(m),xs,ys,i),child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  +w = R.tailed(F.way(m),xs,ys,i)
  %Equal.sym(S.Value,N.tail(m,env,V.receiver(xs,ys),S.word(i)),X.value(xs,w),tails(ys,i,env,fit)) :
    {E.relative(m,s,S.Visit{s,t},env,S.word(i),S.word(i),_) == C.value(xs,R.tail(F.way(m),xs,i,w,child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}
  related(m,s,t,env,xs,S.rows(ys),i,w,H.tailed(F.way(m),xs,ys,i),fit,z,valid,ih,ih1,ih2,ih3,region)

def chosen(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +o: Local(env,BND.at(0n),V.receiver(xs,ys)),+z: Local(env,BND.at(2n),S.word(0n)),+fit: V.Fit(m,xs,ys),
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},+live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),ih0: V.Walk(m,S.Visit{s,t},xs),
           ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
           roots: Roots(m,xs),tails: Tails(m,xs),region: Regions(m,xs)) ->
  {E.choose(m,s,S.Visit{s,t},env,V.receiver(xs,ys),S.word(i),S.word(i)) ==
   C.value(xs,R.owner(F.way(m),xs,ys,i,R.root(xs,S.row_at(ys,i)),child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  +w : S.Schedule = S.Visit{s,t}
  +r = V.receiver(xs,ys)
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +a1 = C.value(xs,fields(m,w,xs)(R.Owner{},ys,R.declared(xs,d),0n))
  +b1 = C.value(xs,R.tail(F.way(m),xs,i,R.tailed(F.way(m),xs,ys,i),child(m,s,xs),fields(m,w,xs)))
  three(xs,N.root(m,env,r,S.word(i)),O.result(xs,row,True{}),
    E.scan(m,w,R.Owner{},env,r,E.head(r,S.word(i)),S.word(0n)),a1,
    E.relative(m,s,w,env,S.word(i),S.word(i),N.tail(m,env,r,S.word(i))),b1,
    R.owner(F.way(m),xs,ys,i,R.root(xs,row),child(m,s,xs),fields(m,w,xs)),
    roots(ys,i,env,sign,live),begun(m,s,t,env,xs,ys,i,o,z,fit,live,ih0),
    trailing(m,s,t,env,xs,ys,i,fit,z,valid,ih,ih1,ih2,ih3,tails,region),
    owned(m,O.valid(row),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),xs,ys,i,s,w))

# The borrowed row also bounds the type before any of its columns is read.
def borrow(ok: Bool,row: List<&2,Nat>,+i: S.Value) -> S.Value:
  S.bind(i,+at => S.second(V.pair(S.within(ok,S.Good{S.Row{row}}),at)))

def seated(+i: Nat,+ok: Bool,+row: List<&2,Nat>,f: @+v: S.Value -> S.Value) ->
  {S.bind(borrow(ok,row,S.word(i)),f) == S.within(ok,f(S.word(i))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def inside(+xs: List<&2,List<&2,Nat>>,+ok: Bool,+u: S.Value,+r: C.Reply,
           live: @same: {ok == True{} : Bool} -> {u == C.value(xs,r) : S.Value}) ->
  {S.within(ok,u) == C.value(xs,Bool.pick(C.Reply,ok,r,C.Failed{})) : S.Value}:
  match ok:
    case True{}: live({==})
    case False{}: {==}

def settle(env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,v: S.Value) -> G.Env:
  G.Bind{BND.at(59n),v,G.Bind{BND.at(0n),V.receiver(xs,ys),flagged(env,BND.at(58n),xs,False{},ys)}}

def opened(+m: F.Mode,+s: S.Schedule,+w: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {E.self(m,s,w,env,S.word(i),X.value(xs,X.Flagged{False{},ys})) ==
   S.bind(borrow(Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),S.word(i)),
     +v => E.choose(m,s,w,settle(env,xs,ys,v),V.receiver(xs,ys),S.word(i),v)) : S.Value}:
  {==}

def ordinary(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +z: Local(env,BND.at(2n),S.word(0n)),+fit: V.Fit(m,xs,ys),
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),ih0: V.Walk(m,S.Visit{s,t},xs),
           ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
           roots: Roots(m,xs),tails: Tails(m,xs),region: Regions(m,xs)) ->
  {E.self(m,s,S.Visit{s,t},env,S.word(i),X.value(xs,X.Flagged{False{},ys})) ==
   C.value(xs,R.choose(F.way(m),xs,ys,i,child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  +w : S.Schedule = S.Visit{s,t}
  +ok = Nat.is_lt(i,S.rows(ys))
  +u = S.bind(borrow(ok,S.row_at(ys,i),S.word(i)),+v => E.choose(m,s,w,settle(env,xs,ys,v),V.receiver(xs,ys),S.word(i),v))
  +y = S.within(ok,E.choose(m,s,w,settle(env,xs,ys,S.word(i)),V.receiver(xs,ys),S.word(i),S.word(i)))
  +want = C.value(xs,R.choose(F.way(m),xs,ys,i,child(m,s,xs),fields(m,w,xs)))
  Equal.trans(S.Value,E.self(m,s,w,env,S.word(i),X.value(xs,X.Flagged{False{},ys})),u,want,opened(m,s,w,env,xs,ys,i),
    Equal.trans(S.Value,u,y,want,
      seated(i,ok,S.row_at(ys,i),+v => E.choose(m,s,w,settle(env,xs,ys,v),V.receiver(xs,ys),S.word(i),v)),
      inside(xs,ok,E.choose(m,s,w,settle(env,xs,ys,S.word(i)),V.receiver(xs,ys),S.word(i),S.word(i)),
        R.owner(F.way(m),xs,ys,i,R.root(xs,S.row_at(ys,i)),child(m,s,xs),fields(m,w,xs)),
        live => chosen(m,s,t,settle(env,xs,ys,S.word(i)),xs,ys,i,{==},z,fit,sign,live,valid,ih,ih0,ih1,ih2,ih3,roots,tails,region))))

def selfed(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+w: X.Reply,
           held: W.Count(n,w),fit: Sized(m,xs,n),z: Local(env,BND.at(2n),S.word(0n)),
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),ih0: V.Walk(m,S.Visit{s,t},xs),
           ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
           roots: Roots(m,xs),tails: Tails(m,xs),region: Regions(m,xs)) ->
  {E.self(m,s,S.Visit{s,t},env,S.word(i),X.value(xs,w)) ==
   C.value(xs,R.self(F.way(m),xs,i,w,child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  match w:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      ordinary(m,s,t,env,xs,ys,i,z,moved(m,xs,n,ys,held,fit),sign,valid,ih,ih0,ih1,ih2,ih3,roots,tails,region)

def imaged(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+w: X.Reply,
           held: W.Count(n,w),fit: Sized(m,xs,n),z: Local(env,BND.at(2n),S.word(0n)),
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),ih0: V.Walk(m,S.Visit{s,t},xs),
           ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
           runs: Runs(m,xs),roots: Roots(m,xs),tails: Tails(m,xs),region: Regions(m,xs)) ->
  {E.image(m,s,S.Visit{s,t},env,S.word(i),X.value(xs,w)) ==
   C.value(xs,R.image(F.way(m),xs,i,w,child(m,s,xs),fields(m,S.Visit{s,t},xs))) : S.Value}:
  match w:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      +v = U.self(F.way(m),xs,ys,i)
      +e : G.Env = G.Bind{BND.at(0n),V.receiver(xs,ys),flagged(env,BND.at(41n),xs,False{},ys)}
      +now = moved(m,xs,n,ys,held,fit)
      +want = C.value(xs,R.self(F.way(m),xs,i,v,child(m,s,xs),fields(m,S.Visit{s,t},xs)))
      %Equal.sym(S.Value,N.run(m,e,V.receiver(xs,ys),S.word(i)),X.value(xs,v),runs(ys,i,e,now)) :
        {E.self(m,s,S.Visit{s,t},e,S.word(i),_) == want : S.Value}
      selfed(m,s,t,e,xs,S.rows(ys),i,v,W.self(S.rows(ys),F.way(m),xs,i)(ys,{==}),now,z,sign,valid,ih,ih0,ih1,ih2,ih3,roots,tails,region)

def negative(+a: Bool,+b: Bool,out: {Bool.or(a,b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: L.absurd({True{} == False{} : Bool},L.impossible(Equal.sym(Bool,True{},False{},out)))

# The checked source tests the key again before the memo row is prepared.
def permitted(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+c: U.Mode,+ok: Bool,+w: Nat,+ys: List<&2,List<&2,Nat>>) ->
  {Y.put(i,Bool.pick(S.Value,U.strict(c),S.within(ok,T.prepare(p,V.receiver(xs,ys),i)),T.prepare(p,V.receiver(xs,ys),i)),S.word(w)) ==
   Y.save(p,i,C.value(xs,R.allow(c,ok,C.Width{w,ys}))) : S.Value}:
  match c ok:
    case U.Plain{_} _: {==}
    case U.Checked{} True{}: {==}
    case U.Checked{} False{}: {==}

def refused(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+c: U.Mode,+ok: Bool) ->
  {S.Fault{} == Y.save(p,i,C.value(xs,R.allow(c,ok,C.Failed{}))) : S.Value}:
  match c ok:
    case U.Plain{_} _: {==}
    case U.Checked{} True{}: {==}
    case U.Checked{} False{}: {==}

def seen(+i: Nat,+n: Nat,+k: Nat,same: {k == n : Nat},live: {Nat.is_lt(i,n) == True{} : Bool}) -> {Nat.is_lt(i,k) == True{} : Bool}:
  %Equal.sym(Nat,k,n,same) : {Nat.is_lt(i,_) == True{} : Bool}
  live

def saved(+m: F.Mode,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+r: C.Reply,held: H.Kept(n,r),
          live: {Nat.is_lt(i,n) == True{} : Bool},prepares: Prepares(m,xs)) ->
  {E.save(m,env,i,C.value(xs,r)) == Y.save(F.policy(m),i,C.value(xs,R.allow(F.way(m),A.small(i),r))) : S.Value}:
  match r:
    case C.Failed{}: refused(F.policy(m),xs,i,F.way(m),A.small(i))
    case C.Width{+w,+ys}:
      +e : G.Env = G.Bind{BND.at(2n),S.word(w),G.Bind{BND.at(0n),V.receiver(xs,ys),G.Bind{BND.at(172n),C.value(xs,C.Width{w,ys}),env}}}
      +p = Bool.pick(S.Value,U.strict(F.way(m)),S.within(A.small(i),T.prepare(F.policy(m),V.receiver(xs,ys),i)),T.prepare(F.policy(m),V.receiver(xs,ys),i))
      +now = seen(i,n,S.rows(ys),held,live)
      %Equal.sym(S.Value,N.prepare(m,e,V.receiver(xs,ys),S.word(i)),p,prepares(ys,i,e,now)) :
        {Y.put(i,_,S.word(w)) == Y.save(F.policy(m),i,C.value(xs,R.allow(F.way(m),A.small(i),C.Width{w,ys}))) : S.Value}
      permitted(F.policy(m),xs,i,F.way(m),A.small(i),w,ys)

def simulate(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,
             +valid: {L.valid(s,True{}) == True{} : Bool},ih: V.Call(m,s,xs),ih0: V.Walk(m,S.Visit{s,t},xs),
             ih1: V.Walk(m,S.Visit{s,t},xs),ih2: V.Walk(m,S.Visit{s,t},xs),ih3: V.Walk(m,S.Visit{s,t},xs),
             images: Images(m,xs),runs: Runs(m,xs),roots: Roots(m,xs),tails: Tails(m,xs),region: Regions(m,xs),prepares: Prepares(m,xs)) ->
  V.Call(m,S.Query{S.Visit{s,t}},xs):
  +ys => +i => +env => +fit =>
    +w : S.Schedule = S.Visit{s,t}
    +c = F.way(m)
    +e = E.base(xs,ys,i,env)
    +v = R.imaged(c,xs,ys,i)
    +r = R.image(c,xs,i,v,child(m,s,xs),fields(m,w,xs))
    +k = R.allow(c,A.small(i),r)
    +want = C.value(xs,K.write(i,k))
    +miss = E.save(m,e,i,E.work(m,s,t,env,xs,ys,i))
    %Equal.sym(S.Value,V.call(m,S.Query{w},env,xs,ys,S.word(i)),Y.begin(F.policy(m),xs,ys,i,miss),Shape.aligned(m,s,t,env,xs,ys,i)) :
      {_ == C.value(xs,V.answer(m,S.Query{w},xs,ys,i)) : S.Value}
    Y.query(F.policy(m),xs,ys,i,miss,k,+outside => live => fits => cold =>
      %Equal.sym(S.Value,N.image(m,e,V.receiver(xs,ys),S.word(i)),X.value(xs,v),images(ys,i,e,fit,outside)) :
        {E.save(m,e,i,E.image(m,s,w,e,S.word(i),_)) == want : S.Value}
      %Equal.sym(S.Value,E.image(m,s,w,e,S.word(i),X.value(xs,v)),C.value(xs,r),
        imaged(m,s,t,e,xs,S.rows(ys),i,v,H.imaged(c,xs,ys,i),fit,{==},
          negative(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),outside),
          valid,ih,ih0,ih1,ih2,ih3,runs,roots,tails,region)) :
        {E.save(m,e,i,_) == want : S.Value}
      Equal.trans(S.Value,E.save(m,e,i,C.value(xs,r)),Y.save(F.policy(m),i,C.value(xs,k)),want,
        saved(m,e,xs,S.rows(ys),i,r,
          H.image(S.rows(ys),c,xs,i,v,child(m,s,xs),fields(m,w,xs),H.imaged(c,xs,ys,i),
            +zs => +q => H.frame(s,c,R.Owner{},xs,zs,D.At{q},0n),
            +g => +zs => +j => +a => H.frame(w,c,g,xs,zs,j,a)),live,prepares),
        Y.commit(F.policy(m),xs,i,k,fits)))
