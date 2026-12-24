import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./RegionBranch.bend as A
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as K
import ./RegionGraph.bend as H
import ./RegionGraphRows.bend as L
import ./RegionRows.bend as F
import ./RegionRule.bend as R
import ./RegionVisit.bend as V
import ./RegionVisitSource.bend as W
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as P

# Ordinary and contract-instrumented code share the entire caller.
# The equality with the independently captured root checks every slot.
def region(image: G.Expr,prepare: G.Expr,fields: G.Expr, items: G.Expr, variants: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{N.region_slot(1n)}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{N.region_slot(1n)}, G.Length{G.Member{N.region_slot(0n), 5n}}}}, G.Block{G.Return{G.Pair{G.Integer{0n}, G.Name{N.region_slot(0n)}}}},
    G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Integer{24n}}}, G.Cast32{G.Name{N.region_slot(1n)}}}, G.Binary{S.Ne{}, G.Binary{S.BitAnd{32n}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Integer{25n}}}, G.Power{20n}}, G.Integer{0n}}}, G.Block{G.Return{G.Pair{G.Widen32{G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Integer{27n}}}}, G.Name{N.region_slot(0n)}}}},
    G.Let{N.region_slot(2n), G.Integer{0n},
    G.Let{N.region_slot(54n), G.Share{G.Let{N.region_slot(41n), G.Share{G.Call{N.region_image(), G.Let{N.region_slot(3n), G.Name{N.region_slot(0n)}, G.Let{N.region_slot(4n), G.Name{N.region_slot(1n)}, image}}}}, G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(41n)}}, G.If{G.First{G.Name{N.region_slot(41n)}}, G.Pair{G.Integer{1n}, G.Name{N.region_slot(0n)}}, G.Block{G.Let{N.region_slot(42n), G.Let{N.region_slot(42n), G.Name{N.region_slot(1n)}, G.Second{G.Pair{G.Index{G.Member{N.region_slot(0n), 5n}, G.Name{N.region_slot(42n)}}, G.Name{N.region_slot(42n)}}}},
    G.Let{N.region_slot(53n), G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{0n}}}, G.Constant{N.region_mark(1n), 5n}}, G.Pair{G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{9n}}}, G.Constant{N.region_mark(8n), 0n}}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{9n}}}, G.Constant{N.region_mark(2n), 1n}}}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{9n}}}, G.Constant{N.region_mark(3n), 2n}}}, G.Integer{0n}, G.Integer{1n}}, G.Name{N.region_slot(0n)}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{0n}}}, G.Constant{N.region_mark(4n), 8n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{N.region_slot(43n), G.Column{G.Member{N.region_slot(0n), 4n}, G.Pair{G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{N.region_slot(45n), G.Share{fields},
    G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(45n)}},
    G.Let{N.region_slot(2n), G.First{G.Name{N.region_slot(45n)}},
    G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{0n}}}, G.Constant{N.region_mark(13n), 13n}}, G.Block{G.Let{N.region_slot(46n), G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{4n}}},
    G.Let{N.region_slot(48n), G.Share{items},
    G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(48n)}},
    G.Let{N.region_slot(2n), G.First{G.Name{N.region_slot(48n)}},
    G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{0n}}}, G.Constant{N.region_mark(5n), 9n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{N.region_slot(49n), G.Column{G.Member{N.region_slot(0n), 4n}, G.Pair{G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(42n)}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{N.region_slot(52n), G.Share{variants},
    G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(52n)}},
    G.Let{N.region_slot(2n), G.First{G.Name{N.region_slot(52n)}},
    G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}}, G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}},
    G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(53n)}},
    G.Let{N.region_slot(2n), G.First{G.Name{N.region_slot(53n)}},
    G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}}}}}},
    G.Let{N.region_slot(0n), G.Second{G.Name{N.region_slot(54n)}},
    G.Let{N.region_slot(2n), G.First{G.Name{N.region_slot(54n)}},
    G.Let{N.region_slot(0n), G.Call{N.region_prepare_index(), G.Let{N.region_slot(31n), G.Name{N.region_slot(0n)}, G.Let{N.region_slot(32n), G.Name{N.region_slot(1n)}, prepare}}},
    G.Let{N.region_slot(0n), G.Update{N.region_slot(0n), 5n, G.Revise{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Pair{G.Integer{27n}, G.Cast32{G.Name{N.region_slot(2n)}}}}}},
    G.Let{N.region_slot(0n), G.Update{N.region_slot(0n), 5n, G.Revise{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Pair{G.Integer{25n}, G.Binary{S.BitOr{32n}, G.Column{G.Member{N.region_slot(0n), 5n}, G.Pair{G.Name{N.region_slot(1n)}, G.Integer{25n}}}, G.Power{20n}}}}}},
    G.Return{G.Pair{G.Name{N.region_slot(2n)}, G.Name{N.region_slot(0n)}}}}}}}}}}}}

def prepare(check: Bool) -> G.Expr:
  match check:
    case False{}: N.region_prepare()
    case True{}:
      G.If{G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{N.region_slot(32n)}, G.Length{G.Member{N.region_slot(31n), 5n}}},
        G.Binary{S.Lt{}, G.Name{N.region_slot(32n)}, G.Power{31n}}},N.region_prepare(),G.Abort{}}

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def loop(code: G.Expr,p: S.Policy,g: V.Group,env: G.Env,first: S.Value) -> S.Value:
  S.bind(first,+j => A.pass(G.execute(code,G.Bind{W.cursor(g),j,env},p)))

def classify(a: G.Expr,b: G.Expr,c: G.Expr,+p: S.Policy,+env: G.Env,+r: S.Value,+v: S.Value) -> S.Value:
  +d = column(r,5n,v,3n)
  +head = column(r,4n,d,4n)
  +k = column(r,5n,v,0n)
  +ok = S.binary(S.SignedGe{},S.Exact{},d,S.word(0n))
  +scope : G.Env = G.Bind{N.region_slot(42n),v,env}
  A.pass(S.choose(A.eq(k,5n),S.apply(~S.pair,S.choose(A.fixed(column(r,5n,v,9n)),S.word(0n),S.word(1n)),r),
    S.choose(S.binary(S.And{},S.Exact{},A.eq(k,8n),ok),loop(a,p,V.Structs{},scope,head),
      S.choose(A.eq(k,13n),loop(b,p,V.Tuples{},scope,column(r,5n,v,4n)),
        S.choose(S.binary(S.And{},S.Exact{},A.eq(k,9n),ok),loop(c,p,V.Enums{},scope,head),
          S.apply(~S.pair,S.word(0n),r))))))

def borrow(a: G.Expr,b: G.Expr,c: G.Expr,p: S.Policy,env: G.Env,+r: S.Value,+i: Nat) -> S.Value:
  index = S.apply(~S.index,S.member(r,5n),S.word(i))
  S.bind(S.second(S.apply(~S.pair,index,S.word(i))),+v => classify(a,b,c,p,env,r,v))

def body(a: G.Expr,b: G.Expr,c: G.Expr,p: S.Policy,env: G.Env,i: Nat,v: S.Value) -> S.Value:
  S.chain(v,+pair => S.bind(S.second(pair),+r =>
    S.choose(S.first(pair),S.apply(~S.pair,S.word(1n),r),borrow(a,b,c,p,G.Bind{N.region_slot(0n),r,G.Bind{N.region_slot(41n),pair,env}},r,i))))

def base(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,env: G.Env) -> G.Env:
  G.Bind{N.region_slot(2n),S.word(0n),W.input(V.receiver(xs,ys),S.word(i),env)}

def saved(check: Bool,+p: S.Policy,+i: Nat,env: G.Env,value: S.Value) -> S.Value:
  S.chain(value,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+w =>
    K.put(i,S.seq(r,G.execute(prepare(check),
        G.Bind{N.region_slot(32n),S.word(i),G.Bind{N.region_slot(31n),r,G.Bind{N.region_slot(2n),w,G.Bind{N.region_slot(0n),r,G.Bind{N.region_slot(54n),a,env}}}}},p)),S.cast32(p,w),w))))

def miss(check: Bool,image: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,+p: S.Policy,
         +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env) -> S.Value:
  +scope = base(xs,ys,i,env)
  saved(check,p,i,scope,body(a,b,c,p,scope,i,G.execute(image,I.input(xs,ys,i,scope),p)))

def aligned(+check: Bool,+image: G.Expr,+a: G.Expr,+b: G.Expr,+c: G.Expr,+p: S.Policy,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(G.Block{region(image,prepare(check),a,b,c)},W.input(V.receiver(xs,ys),S.word(i),env),p) ==
   K.begin(p,xs,ys,i,miss(check,image,a,b,c,p,xs,ys,i,env)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def rejected(+s: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {S.Fault{} == C.value(xs,R.run(s,p,V.tag(g),xs,ys,D.Outside{},0n)) : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Query{fields}: {==}
    case S.Exhausted{}: {==}
    case S.Visit{sub,tail}: {==}

def enter(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
          +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+j: Nat,
          r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},v: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
          count: {S.rows(ys) == total : Nat},ok: W.Need(check,s,V.tag(g),xs,ys,D.At{V.index(g,j)}),
          ih: W.Walk(check,s,code,p,g,xs,total)) ->
  {G.execute(code,G.Bind{W.cursor(g),S.word(j),env},p) ==
   C.value(xs,R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},0n)) : S.Value}:
  match g:
    case V.Structs{}: ih(ys,j,0n,G.Bind{N.region_slot(43n),S.word(j),env},r,{==},v,count,ok)
    case V.Tuples{}: ih(ys,j,0n,G.Bind{N.region_slot(46n),S.word(j),env},r,{==},v,count,ok)
    case V.Enums{}: ih(ys,j,0n,G.Bind{N.region_slot(49n),S.word(j),env},r,{==},v,count,ok)

def entered(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+j: Nat,
            r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},v: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
            count: {S.rows(ys) == total : Nat},ok: W.Need(check,s,V.tag(g),xs,ys,D.At{V.index(g,j)}),
            ih: W.Walk(check,s,code,p,g,xs,total)) ->
  {loop(code,p,g,env,S.word(j)) == C.value(xs,R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},0n)) : S.Value}:
  +reply = R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},0n)
  %Equal.sym(S.Value,G.execute(code,G.Bind{W.cursor(g),S.word(j),env},p),C.value(xs,reply),
    enter(check,s,code,p,g,xs,total,ys,env,j,r,v,count,ok,ih)) :
    {A.pass(_) == C.value(xs,reply) : S.Value}
  A.passed(xs,reply)

def declared(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
             +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+j: Nat,+inside: Bool,
             r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},v: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
             count: {S.rows(ys) == total : Nat},
             ok: W.Need(check,s,V.tag(g),xs,ys,Bool.pick(D.Cursor,inside,D.At{V.index(g,j)},D.Outside{})),
             ih: W.Walk(check,s,code,p,g,xs,total)) ->
  {loop(code,p,g,env,S.within(inside,S.word(j))) == C.value(xs,R.run(s,p,V.tag(g),xs,ys,
    Bool.pick(D.Cursor,inside,D.At{V.index(g,j)},D.Outside{}),0n)) : S.Value}:
  match inside:
    case False{}: rejected(s,p,g,xs,ys)
    case True{}: entered(check,s,code,p,g,xs,total,ys,env,j,r,v,count,ok,ih)

# A negative declaration skips the field traversal. Only a selected
# branch needs the graph certificate for its starting cursor.
def named(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
          +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+j: Nat,+inside: Bool,+active: Bool,
          r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},v: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
          count: {S.rows(ys) == total : Nat},
          ok: W.Need(check,s,V.tag(g),xs,ys,Bool.pick(D.Cursor,active,
            Bool.pick(D.Cursor,inside,D.At{V.index(g,j)},D.Outside{}),D.NoFields{})),
          ih: W.Walk(check,s,code,p,g,xs,total)) ->
  {S.choose(S.bit(active),loop(code,p,g,env,S.within(inside,S.word(j))),C.value(xs,C.Width{0n,ys})) ==
   S.choose(S.bit(active),C.value(xs,R.run(s,p,V.tag(g),xs,ys,
     Bool.pick(D.Cursor,inside,D.At{V.index(g,j)},D.Outside{}),0n)),C.value(xs,C.Width{0n,ys})) : S.Value}:
  match active:
    case False{}: {==}
    case True{}: declared(check,s,code,p,g,xs,total,ys,env,j,inside,r,v,count,ok,ih)

def arms(+check: Bool,+s: S.Schedule,+a: G.Expr,+b: G.Expr,+c: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
         +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+k: Nat,+d: Nat,+n: Nat,+first: Nat,
         r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},v: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
         count: {S.rows(ys) == total : Nat},
         ok: W.Need(check,s,R.mode(k),xs,ys,Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{first},D.first(xs,k,d))),
         structs: W.Walk(check,s,a,p,V.Structs{},xs,total),tuples: W.Walk(check,s,b,p,V.Tuples{},xs,total),
         enums: W.Walk(check,s,c,p,V.Enums{},xs,total)) ->
  {A.arms(xs,ys,S.word(k),S.word(d),S.word(n),
     loop(a,p,V.Structs{},env,column(V.receiver(xs,ys),4n,S.word(d),4n)),
     loop(b,p,V.Tuples{},env,S.word(first)),loop(c,p,V.Enums{},env,column(V.receiver(xs,ys),4n,S.word(d),4n))) ==
   A.arms(xs,ys,S.word(k),S.word(d),S.word(n),
      C.value(xs,R.run(s,p,0n,xs,ys,A.declared(xs,d),0n)),
      C.value(xs,R.run(s,p,1n,xs,ys,D.At{first},0n)),
      C.value(xs,R.run(s,p,2n,xs,ys,A.declared(xs,d),0n))) : S.Value}:
  match k:
    case 8n: named(check,s,a,p,V.Structs{},xs,total,ys,env,S.cell(S.row_at(xs,d),4n),
      Nat.is_lt(d,S.rows(xs)),D.nonnegative(d),r,v,count,ok,structs)
    case 9n: named(check,s,c,p,V.Enums{},xs,total,ys,env,S.cell(S.row_at(xs,d),4n),
      Nat.is_lt(d,S.rows(xs)),D.nonnegative(d),r,v,count,ok,enums)
    case 13n: entered(check,s,b,p,V.Tuples{},xs,total,ys,env,first,r,v,count,ok,tuples)
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 14n+n: {==}

def fields(+check: Bool,+s: S.Schedule,+a: G.Expr,+b: G.Expr,+c: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+i: Nat,
           owner: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value},seed: {G.lookup(env,N.region_slot(2n)) == S.word(0n) : S.Value},
           count: {S.rows(ys) == total : Nat},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           ok: {Bool.pick(Bool,check,H.fields(s,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool},
           structs: W.Walk(check,s,a,p,V.Structs{},xs,total),tuples: W.Walk(check,s,b,p,V.Tuples{},xs,total),
           enums: W.Walk(check,s,c,p,V.Enums{},xs,total)) ->
  {borrow(a,b,c,p,env,V.receiver(xs,ys),i) == C.value(xs,A.choose(s,p,xs,ys,i)) : S.Value}:
  +r = V.receiver(xs,ys)
  +scope : G.Env = G.Bind{N.region_slot(42n),S.word(i),env}
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +n = S.cell(row,9n)
  +first = S.cell(row,4n)
  +j = A.declared(xs,d)
  +u = C.value(xs,R.run(s,p,0n,xs,ys,j,0n))
  +v = C.value(xs,R.run(s,p,1n,xs,ys,D.At{first},0n))
  +w = C.value(xs,R.run(s,p,2n,xs,ys,j,0n))
  +reply = A.choose(s,p,xs,ys,i)
  +target = C.value(xs,reply)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {S.bind(S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{row}}),S.word(i))),+x =>
      classify(a,b,c,p,env,r,x)) == target : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {A.pass(A.arms(xs,ys,S.within(_,S.word(k)),S.within(_,S.word(d)),S.within(_,S.word(n)),
      loop(a,p,V.Structs{},scope,column(r,4n,S.within(_,S.word(d)),4n)),
      loop(b,p,V.Tuples{},scope,S.within(_,S.word(first))),
      loop(c,p,V.Enums{},scope,column(r,4n,S.within(_,S.word(d)),4n)))) == target : S.Value}
  +head = column(r,4n,S.word(d),4n)
  %Equal.sym(S.Value,A.arms(xs,ys,S.word(k),S.word(d),S.word(n),
      loop(a,p,V.Structs{},scope,head),loop(b,p,V.Tuples{},scope,S.word(first)),loop(c,p,V.Enums{},scope,head)),
    A.arms(xs,ys,S.word(k),S.word(d),S.word(n),u,v,w),
    arms(check,s,a,b,c,p,xs,total,ys,scope,k,d,n,first,owner,seed,count,ok,structs,tuples,enums)) :
    {A.pass(_) == target : S.Value}
  %inside : {A.pass(A.arms(xs,ys,S.within(_,S.word(k)),S.within(_,S.word(d)),S.within(_,S.word(n)),u,v,w)) == target : S.Value}
  %Equal.sym(S.Value,A.choice(xs,ys,i,u,v,w),target,A.branch(s,p,xs,ys,i,u,v,w,inside,{==},{==},{==})) :
    {A.pass(_) == target : S.Value}
  A.passed(xs,reply)

def after(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,v: X.Reply) -> C.Reply:
  R.after(xs,i,v,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n))

def follows(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            out: {X.outside(i,ys) == False{} : Bool},ok: W.Need(check,S.Query{s},1n,xs,ys,D.At{i})) ->
  {Bool.pick(Bool,check,H.fields(s,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool}:
  match check:
    case False{}: {==}
    case True{}: H.follow(s,1n,xs,ys,i,out,ok)

def inspect(+check: Bool,+s: S.Schedule,+a: G.Expr,+b: G.Expr,+c: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
            +total: Nat,+ys: List<&2,List<&2,Nat>>,+env: G.Env,+i: Nat,+v: X.Reply,
            count: {S.rows(ys) == total : Nat},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            ok: {Bool.pick(Bool,check,H.fields(s,xs,ys,S.row_at(ys,i)),True{}) == True{} : Bool},
            held: F.ImageHeld(P.Count{},S.rows(ys),v),done: {X.run(p,xs,ys,i) == v : X.Reply},
            structs: W.Walk(check,s,a,p,V.Structs{},xs,total),tuples: W.Walk(check,s,b,p,V.Tuples{},xs,total),
            enums: W.Walk(check,s,c,p,V.Enums{},xs,total)) ->
  {body(a,b,c,p,base(xs,ys,i,env),i,X.value(xs,v)) == C.value(xs,after(s,p,xs,i,v)) : S.Value}:
  match v:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},+zs}:
      +held : {S.rows(zs) == S.rows(ys) : Nat} = held
      +r = V.receiver(xs,zs)
      +scope : G.Env = G.Bind{N.region_slot(0n),r,G.Bind{N.region_slot(41n),X.value(xs,X.Flagged{False{},zs}),base(xs,ys,i,env)}}
      identity : {S.rows(zs) == total : Nat} =
        %count : {S.rows(zs) == _ : Nat}
        held
      bound : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),held) : {Nat.is_lt(i,_) == True{} : Bool}
        inside
      valid : {Bool.pick(Bool,check,H.fields(s,xs,zs,S.row_at(zs,i)),True{}) == True{} : Bool} =
        %Equal.sym(Bool,H.fields(s,xs,zs,S.row_at(zs,i)),H.fields(s,xs,ys,S.row_at(ys,i)),
          L.searched(s,xs,ys,zs,p,i,done)) : {Bool.pick(Bool,check,_,True{}) == True{} : Bool}
        ok
      fields(check,s,a,b,c,p,xs,total,zs,scope,i,{==},{==},identity,bound,valid,structs,tuples,enums)
