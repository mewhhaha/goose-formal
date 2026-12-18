import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./SizeRoot.bend as R
import ./SizeStart.bend as A
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z

def either(+a: Bool,+b: Bool) ->
  {A.either(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def one(+b: Bool) ->
  {S.choose(S.bit(b),S.word(1n),S.word(0n)) ==
   S.word(D.size(Bool.pick(D.Class,b,D.Class1{},D.Class0{}))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def choice(+a: Bool,+b: Bool,+c: Bool,+d: Bool) ->
  {S.choose(A.either(S.bit(a),R.test(S.bit(c),S.bit(d))),S.word(0n),
    S.choose(A.either(S.bit(b),S.bit(c)),S.word(1n),S.word(2n))) ==
   S.word(D.size(Bool.pick(D.Class,Bool.or(a,Bool.and(c,d)),D.Class0{},
    Bool.pick(D.Class,Bool.or(b,c),D.Class1{},D.Class2{})))) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} _ True{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} True{} False{} _: {==}
    case False{} False{} False{} _: {==}

def array(+mode: Nat,+count: Nat) ->
  {A.array(S.word(mode),S.word(count)) == S.word(D.size(D.array(mode,count))) : S.Value}:
  choice(Nat.is_eq(mode,0n),Nat.is_eq(mode,1n),Nat.is_eq(mode,2n),D.nonnegative(count))

def head(+active: Bool,+inside: Bool,+v: Nat) ->
  {S.choose(S.bit(active),S.widen32(S.within(inside,S.word(v))),S.boundary(True{},0n)) ==
   D.index(Bool.pick(D.Cursor,active,Bool.pick(D.Cursor,inside,D.At{S.link(True{},v)},D.Outside{}),D.NoFields{})) : S.Value}:
  match active inside:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def cursor(+xs: List<&2,List<&2,Nat>>, +kind: Nat,+d: Nat) ->
  {A.cursor(xs,S.word(kind),S.word(d)) == D.index(D.first(xs,kind,d)) : S.Value}:
  +a = Nat.is_eq(kind,8n)
  +b = Nat.is_eq(kind,9n)
  +c = D.nonnegative(d)
  +both = Bool.or(a,b)
  +inside = Nat.is_lt(d,S.rows(xs))
  +v = S.cell(S.row_at(xs,d),4n)
  +first = S.widen32(S.within(inside,S.word(v)))
  +goal = D.index(D.first(xs,kind,d))
  %Equal.sym(S.Value,A.either(S.bit(a),S.bit(b)),S.bit(both),either(a,b)) :
    {S.choose(R.test(_,S.bit(c)),first,S.boundary(True{},0n)) == goal : S.Value}
  %Equal.sym(S.Value,R.test(S.bit(both),S.bit(c)),S.bit(Bool.and(both,c)),R.predicate(both,c)) :
    {S.choose(_,first,S.boundary(True{},0n)) == goal : S.Value}
  head(Bool.and(both,c),inside,v)

def outside(+checks: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: D.Class) ->
  {S.Fault{} == D.value(xs,D.route(checks,s,p,xs,ys,i,D.Fields{D.Outside{},a})) : S.Value}:
  match s:
    case S.Exhausted{}: {==}
    case S.NoChild{}: {==}
    case S.Query{fields}: {==}
    case S.Visit{sub,again}: {==}

def use(+checks: Bool,+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
        +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
        +i: Nat,+e: G.Env,+j: D.Cursor,+a: D.Class,ih: P.Walk(checks,fields,s,p,xs),
        rule: R.Rule(helper,p,xs,i),
        r: {G.lookup(e,N.size_owner()) == P.input(xs,ys) : S.Value},
        sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {R.promote(helper,p,i,G.execute(fields,A.env(D.index(j),S.word(D.size(a)),e),p)) ==
    D.value(xs,D.route(checks,s,p,xs,ys,i,D.Fields{j,a})) : S.Value}:
  +env = A.env(D.index(j),S.word(D.size(a)),e)
  +reply = D.traverse(checks,s,p,xs,ys,j,a)
  %Equal.sym(S.Value,G.execute(fields,env,p),D.value(xs,reply),ih(ys,j,a,env,r,{==},{==})) :
    {R.promote(helper,p,i,_) == D.value(xs,D.override(xs,i,reply)) : S.Value}
  rule(reply,sign)

def start(+checks: Bool,+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
          +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +i: Nat,+e: G.Env,+j: D.Cursor,+a: D.Class,ih: P.Walk(checks,fields,s,p,xs),
          rule: R.Rule(helper,p,xs,i),
          r: {G.lookup(e,N.size_owner()) == P.input(xs,ys) : S.Value},
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {A.walk(helper,fields,p,i,e,S.word(D.size(a)),D.index(j)) ==
   D.value(xs,D.route(checks,s,p,xs,ys,i,D.Fields{j,a})) : S.Value}:
  match j:
    case D.NoFields{}: use(checks,helper,fields,s,p,xs,ys,i,e,D.NoFields{},a,ih,rule,r,sign)
    case D.At{+k}: use(checks,helper,fields,s,p,xs,ys,i,e,D.At{k},a,ih,rule,r,sign)
    case D.Outside{}: outside(checks,s,p,xs,ys,i,a)

def owner(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+value: S.Value,+a: D.Class,
          eq: {value == S.word(D.size(a)) : S.Value}) ->
  {S.apply(~S.pair,value,P.input(xs,ys)) == D.value(xs,D.Sized{a,ys}) : S.Value}:
  %Equal.sym(S.Value,value,S.word(D.size(a)),eq) :
    {S.apply(~S.pair,_,P.input(xs,ys)) == D.value(xs,D.Sized{a,ys}) : S.Value}
  {==}

def branch(+checks: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +i: Nat,+guard: S.Value,+b: Bool,+yes: S.Value,+no: S.Value,+l: D.Decision,+r: D.Decision,
           test: {guard == S.bit(b) : S.Value},
           hit: {yes == D.value(xs,D.route(checks,s,p,xs,ys,i,l)) : S.Value},
           miss: {no == D.value(xs,D.route(checks,s,p,xs,ys,i,r)) : S.Value}) ->
  {S.choose(guard,yes,no) == D.value(xs,D.route(checks,s,p,xs,ys,i,Bool.pick(D.Decision,b,l,r))) : S.Value}:
  match b:
    case True{}:
      %Equal.sym(S.Value,guard,S.bit(True{}),test) :
        {S.choose(_,yes,no) == D.value(xs,D.route(checks,s,p,xs,ys,i,l)) : S.Value}
      hit
    case False{}:
      %Equal.sym(S.Value,guard,S.bit(False{}),test) :
        {S.choose(_,yes,no) == D.value(xs,D.route(checks,s,p,xs,ys,i,r)) : S.Value}
      miss

def fallback(+checks: Bool,+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
             +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
             +i: Nat,+e: G.Env,+kind: Nat,+d: Nat,ih: P.Walk(checks,fields,s,p,xs),
             rule: R.Rule(helper,p,xs,i),
             r: {G.lookup(e,N.size_owner()) == P.input(xs,ys) : S.Value},
             sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {A.walk(helper,fields,p,i,e,S.choose(S.bit(Nat.is_eq(kind,9n)),S.word(1n),S.word(0n)),
    A.cursor(xs,S.word(kind),S.word(d))) ==
   D.value(xs,D.route(checks,s,p,xs,ys,i,D.Fields{D.first(xs,kind,d),
     Bool.pick(D.Class,Nat.is_eq(kind,9n),D.Class1{},D.Class0{})})) : S.Value}:
  +enum = Nat.is_eq(kind,9n)
  +a = Bool.pick(D.Class,enum,D.Class1{},D.Class0{})
  +j = D.first(xs,kind,d)
  +goal = D.value(xs,D.route(checks,s,p,xs,ys,i,D.Fields{j,a}))
  %Equal.sym(S.Value,S.choose(S.bit(enum),S.word(1n),S.word(0n)),S.word(D.size(a)),one(enum)) :
    {A.walk(helper,fields,p,i,e,_,A.cursor(xs,S.word(kind),S.word(d))) == goal : S.Value}
  %Equal.sym(S.Value,A.cursor(xs,S.word(kind),S.word(d)),D.index(j),cursor(xs,kind,d)) :
    {A.walk(helper,fields,p,i,e,S.word(D.size(a)),_) == goal : S.Value}
  start(checks,helper,fields,s,p,xs,ys,i,e,j,a,ih,rule,r,sign)

def read(+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
         +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat,+e: G.Env,+row: List<&2,Nat>, +ok: Bool) -> S.Value:
  +kind = S.within(ok,S.word(S.cell(row,0n)))
  +seed = S.choose(A.equal(kind,9n),S.word(1n),S.word(0n))
  first = A.cursor(xs,kind,S.within(ok,S.word(S.cell(row,3n))))
  A.select(P.input(xs,ys),kind,S.within(ok,S.word(S.cell(row,10n))),S.within(ok,S.word(S.cell(row,11n))),
    S.within(ok,S.word(S.cell(row,9n))),S.within(ok,S.word(S.cell(row,2n))),
    S.within(ok,S.word(S.cell(row,5n))),A.walk(helper,fields,p,i,e,seed,first))

def tree(+checks: Bool,+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
         +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat,+e: G.Env,+row: List<&2,Nat>,ih: P.Walk(checks,fields,s,p,xs),
         rule: R.Rule(helper,p,xs,i),
         r: {G.lookup(e,N.size_owner()) == P.input(xs,ys) : S.Value},
         sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {read(helper,fields,s,p,xs,ys,i,e,row,True{}) == D.value(xs,D.route(checks,s,p,xs,ys,i,D.choose(xs,row))) : S.Value}:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +m = S.cell(row,9n)
  +count = S.cell(row,2n)
  +t1 = Nat.is_ne(S.cell(row,10n),0n)
  +t2 = Nat.is_eq(S.cell(row,11n),0n)
  +a = Nat.is_eq(k,3n)
  +b = Nat.is_eq(k,7n)
  +c = Nat.is_eq(k,5n)
  +enum = Nat.is_eq(k,9n)
  +fixed = Nat.is_eq(B.single(31n,S.cell(row,5n)),0n)
  +small = Bool.and(enum,fixed)
  +guard = R.test(S.bit(enum),S.bit(fixed))
  +rec = P.input(xs,ys)
  +unitword = S.word(1n)
  +zero = S.word(0n)
  +x = S.choose(S.bit(t1),unitword,zero)
  +y = S.choose(S.bit(t2),unitword,zero)
  +z = A.array(S.word(m),S.word(count))
  +u = Bool.pick(D.Class,t1,D.Class1{},D.Class0{})
  +v = Bool.pick(D.Class,t2,D.Class1{},D.Class0{})
  +w = D.array(m,count)
  +f : D.Decision = D.Fields{D.first(xs,k,d),Bool.pick(D.Class,enum,D.Class1{},D.Class0{})}
  +l = A.walk(helper,fields,p,i,e,S.choose(S.bit(enum),unitword,zero),A.cursor(xs,S.word(k),S.word(d)))
  +h = S.apply(~S.pair,zero,rec)
  +p3 = S.choose(guard,h,l)
  +d3 = Bool.pick(D.Decision,small,D.Direct{D.Class0{}},f)
  +p2 = S.choose(S.bit(c),S.apply(~S.pair,z,rec),p3)
  +d2 = Bool.pick(D.Decision,c,D.Direct{w},d3)
  +p1 = S.choose(S.bit(b),S.apply(~S.pair,y,rec),p2)
  +d1 = Bool.pick(D.Decision,b,D.Direct{v},d2)
  branch(checks,s,p,xs,ys,i,S.bit(a),a,S.apply(~S.pair,x,rec),p1,D.Direct{u},d1,{==},owner(xs,ys,x,u,one(t1)),
    branch(checks,s,p,xs,ys,i,S.bit(b),b,S.apply(~S.pair,y,rec),p2,D.Direct{v},d2,{==},owner(xs,ys,y,v,one(t2)),
      branch(checks,s,p,xs,ys,i,S.bit(c),c,S.apply(~S.pair,z,rec),p3,D.Direct{w},d3,{==},owner(xs,ys,z,w,array(m,count)),
        branch(checks,s,p,xs,ys,i,guard,small,h,l,D.Direct{D.Class0{}},f,R.predicate(enum,fixed),{==},
          fallback(checks,helper,fields,s,p,xs,ys,i,e,k,d,ih,rule,r,sign)))))

def classify(+checks: Bool,+helper: G.Expr,+fields: G.Expr,+s: S.Schedule,+p: S.Policy,
             +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
             +i: Nat,+e: G.Env,ih: P.Walk(checks,fields,s,p,xs),
             rule: R.Rule(helper,p,xs,i),
             r: {G.lookup(e,N.size_owner()) == P.input(xs,ys) : S.Value},
             sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
             inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {A.compute(helper,fields,p,xs,ys,i,e,S.word(i)) ==
    D.value(xs,D.route(checks,s,p,xs,ys,i,D.choose(xs,S.row_at(ys,i)))) : S.Value}:
  +row = S.row_at(ys,i)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {read(helper,fields,s,p,xs,ys,i,e,row,_) == D.value(xs,D.route(checks,s,p,xs,ys,i,D.choose(xs,row))) : S.Value}
  tree(checks,helper,fields,s,p,xs,ys,i,e,row,ih,rule,r,sign)
