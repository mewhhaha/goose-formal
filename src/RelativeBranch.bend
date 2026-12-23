import Base
import ./ClassInvariant.bend as N
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./RelativeFrame.bend as F
import ./RelativeRule.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageRule.bend as R

# A kind cannot name a tuple and a declaration at once. The source and
# the rule can therefore test them in opposite orders.
def apart(+k: Nat,+t: Bool,same: {Nat.is_eq(k,13n) == t : Bool}) ->
  {Bool.and(t,Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n))) == False{} : Bool}:
  match t:
    case False{}: {==}
    case True{}:
      %Equal.sym(Nat,k,13n,N.index(k,13n,same)) : {Bool.or(Nat.is_eq(_,8n),Nat.is_eq(_,9n)) == False{} : Bool}
      {==}

# Records and variants use the same first link. The source tests the
# two kinds in turn, while the rule tests them together.
def Begin(+a: Bool,+b: Bool,+c: Bool,+t: Bool,+inside: Bool,+v: Nat,+e: Nat) -> Data:
  +head = S.widen32(S.within(inside,S.word(v)))
  {S.choose(F.both(S.bit(a),S.bit(c)),head,S.choose(F.both(S.bit(b),S.bit(c)),head,
     S.choose(S.bit(t),S.word(e),S.boundary(True{},0n)))) ==
   D.index(Bool.pick(D.Cursor,t,D.At{e},Bool.pick(D.Cursor,Bool.and(Bool.or(a,b),c),
     Bool.pick(D.Cursor,inside,D.At{S.link(True{},v)},D.Outside{}),D.NoFields{}))) : S.Value}

def begin(+t: Bool,+a: Bool,+b: Bool,+c: Bool,+inside: Bool,+v: Nat,+e: Nat,
          only: {Bool.and(t,Bool.or(a,b)) == False{} : Bool}) -> Begin(a,b,c,t,inside,v,e):
  match t a b c inside:
    case True{} True{} _ _ _: U.impossible(Begin(True{},b,c,True{},inside,v,e),Equal.sym(Bool,True{},False{},only))
    case True{} False{} True{} _ _: U.impossible(Begin(False{},True{},c,True{},inside,v,e),Equal.sym(Bool,True{},False{},only))
    case True{} False{} False{} _ _: {==}
    case False{} True{} _ True{} True{}: {==}
    case False{} True{} _ True{} False{}: {==}
    case False{} True{} True{} False{} _: {==}
    case False{} True{} False{} False{} _: {==}
    case False{} False{} True{} True{} True{}: {==}
    case False{} False{} True{} True{} False{}: {==}
    case False{} False{} True{} False{} _: {==}
    case False{} False{} False{} _ _: {==}

def opened(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {F.column(Y.input(xs,ys),5n,S.word(i),k) == S.word(S.cell(S.row_at(ys,i),k)) : S.Value}:
  +v = S.word(S.cell(S.row_at(ys,i),k))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {S.within(_,v) == v : S.Value}
  {==}

def cursor(+r: S.Value,+k: S.Value,+d: S.Value,e: S.Value,z: S.Value) -> S.Value:
  +head = S.widen32(F.column(r,4n,d,4n))
  S.choose(F.both(F.eq(k,8n),F.ge(d)),head,S.choose(F.both(F.eq(k,9n),F.ge(d)),head,S.choose(F.eq(k,13n),e,z)))

def start(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {F.start(Y.input(xs,ys),S.word(i),S.boundary(True{},0n)) == D.index(R.first(xs,S.row_at(ys,i))) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +z = S.boundary(True{},0n)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +goal = D.index(R.first(xs,row))
  %Equal.sym(S.Value,F.column(r,5n,v,0n),S.word(k),opened(xs,ys,i,0n,inside)) :
    {cursor(r,_,F.column(r,5n,v,3n),F.column(r,5n,v,4n),z) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,3n),S.word(d),opened(xs,ys,i,3n,inside)) :
    {cursor(r,S.word(k),_,F.column(r,5n,v,4n),z) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,4n),S.word(S.cell(row,4n)),opened(xs,ys,i,4n,inside)) :
    {cursor(r,S.word(k),S.word(d),_,z) == goal : S.Value}
  begin(Nat.is_eq(k,13n),Nat.is_eq(k,8n),Nat.is_eq(k,9n),D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),
    S.cell(S.row_at(xs,d),4n),S.cell(row,4n),apart(k,Nat.is_eq(k,13n),{==}))

# Each recursive result is needed only on the branch that uses it.
def route(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ref: Bool,+arr: Bool,+shut: Bool,+b: Bool,
          +child: S.Value,+scan: S.Value,+item: X.Reply,+all: X.Reply,
          one: @yes: {arr == True{} : Bool} -> @ok: {shut == True{} : Bool} -> {child == X.value(xs,item) : S.Value},
          two: @no: {arr == False{} : Bool} -> {scan == X.value(xs,all) : S.Value}) ->
  {S.choose(S.bit(ref),X.value(xs,X.Flagged{b,ys}),
     S.choose(S.bit(arr),S.choose(S.bit(shut),child,X.value(xs,X.Flagged{False{},ys})),scan)) ==
   X.value(xs,Bool.pick(X.Reply,ref,X.Flagged{b,ys},
     Bool.pick(X.Reply,arr,Bool.pick(X.Reply,shut,item,X.Flagged{False{},ys}),all))) : S.Value}:
  match ref arr shut:
    case True{} _ _: {==}
    case False{} True{} True{}: one({==},{==})
    case False{} True{} False{}: {==}
    case False{} False{} _: two({==})

def limited(+a: Bool,+b: Bool,+c: Bool) ->
  {F.either(S.bit(a),F.both(S.bit(b),S.bit(c))) == S.bit(Bool.or(a,Bool.and(b,c))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def together(+a: Bool,+b: Bool) -> {F.both(S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def linked(+a: Bool,+own: Bool,+c: Cmp) ->
  {F.both(S.bit(a),F.either(S.invert(S.bit(own)),S.bit(Cmp.is_lt(c)))) ==
   S.bit(Bool.and(a,Bool.or(Bool.not(own),Bool.not(Cmp.is_ge(c))))) : S.Value}:
  match a own c:
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}

def spread(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,link: S.Value,shut: S.Value,
           child: S.Value,scan: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(k,7n)),S.apply(~S.pair,link,Y.input(xs,ys)),
    S.choose(S.bit(Nat.is_eq(k,5n)),S.choose(shut,child,X.value(xs,X.Flagged{False{},ys})),scan))

def decided(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+len: Nat,+pool: Nat,+a: Nat,+n: Nat,
            +child: S.Value,+scan: S.Value) ->
  {F.arms(Y.input(xs,ys),S.bit(own),S.word(k),S.word(len),S.word(pool),S.word(a),S.word(n),child,scan) ==
   spread(xs,ys,k,S.bit(Bool.and(D.nonnegative(len),Bool.or(Bool.not(own),Bool.not(D.nonnegative(pool))))),
     S.bit(R.closed(a,n)),child,scan) : S.Value}:
  +c = Z.compare(pool,0n)
  +g = D.nonnegative(len)
  +link = F.both(S.bit(g),F.either(S.invert(S.bit(own)),S.bit(Cmp.is_lt(c))))
  +x = Nat.is_eq(a,0n)
  +y = Nat.is_eq(a,2n)
  +z = D.nonnegative(n)
  +shut = F.either(S.bit(x),F.both(S.bit(y),S.bit(z)))
  %linked(g,own,c) : {spread(xs,ys,k,link,shut,child,scan) == spread(xs,ys,k,_,S.bit(R.closed(a,n)),child,scan) : S.Value}
  %limited(x,y,z) : {spread(xs,ys,k,link,shut,child,scan) == spread(xs,ys,k,link,_,child,scan) : S.Value}
  {==}

def arms(+own: Bool,+r: S.Value,+v: S.Value,child: S.Value,scan: S.Value) -> S.Value:
  F.arms(r,S.bit(own),F.column(r,5n,v,0n),F.column(r,5n,v,11n),F.column(r,5n,v,13n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),child,scan)

def loaded(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+child: S.Value,+scan: S.Value,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {arms(own,Y.input(xs,ys),S.word(i),child,scan) ==
   spread(xs,ys,S.cell(S.row_at(ys,i),0n),S.bit(Q.link(own,S.row_at(ys,i))),
     S.bit(R.closed(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n))),child,scan) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +o = S.bit(own)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +len = S.cell(row,11n)
  +pool = S.cell(row,13n)
  +a = S.cell(row,9n)
  +n = S.cell(row,2n)
  +goal = spread(xs,ys,k,S.bit(Q.link(own,row)),S.bit(R.closed(a,n)),child,scan)
  %Equal.sym(S.Value,F.column(r,5n,v,0n),S.word(k),opened(xs,ys,i,0n,inside)) :
    {F.arms(r,o,_,F.column(r,5n,v,11n),F.column(r,5n,v,13n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,11n),S.word(len),opened(xs,ys,i,11n,inside)) :
    {F.arms(r,o,S.word(k),_,F.column(r,5n,v,13n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,13n),S.word(pool),opened(xs,ys,i,13n,inside)) :
    {F.arms(r,o,S.word(k),S.word(len),_,F.column(r,5n,v,9n),F.column(r,5n,v,2n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,9n),S.word(a),opened(xs,ys,i,9n,inside)) :
    {F.arms(r,o,S.word(k),S.word(len),S.word(pool),_,F.column(r,5n,v,2n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,2n),S.word(n),opened(xs,ys,i,2n,inside)) :
    {F.arms(r,o,S.word(k),S.word(len),S.word(pool),S.word(a),_,child,scan) == goal : S.Value}
  decided(own,xs,ys,k,len,pool,a,n,child,scan)

def tupled(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n)

def chosen(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  Q.choose(own,xs,ys,S.row_at(ys,i),+zs => +k => Q.run(sub,own,p,False{},xs,zs,D.At{k}),
    +t => +zs => +j => Q.run(S.Visit{sub,tail},own,p,t,xs,zs,j))

def agree(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +child: S.Value,+scan: S.Value,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          one: @yes: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool} ->
               @ok: {R.closed(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n)) == True{} : Bool} ->
               {child == X.value(xs,Q.run(sub,own,p,False{},xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : S.Value},
          two: @no: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool} ->
               {scan == X.value(xs,Q.run(S.Visit{sub,tail},own,p,tupled(ys,i),xs,ys,R.first(xs,S.row_at(ys,i)))) : S.Value}) ->
  {arms(own,Y.input(xs,ys),S.word(i),child,scan) == X.value(xs,chosen(sub,tail,own,p,xs,ys,i)) : S.Value}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +shut = R.closed(S.cell(row,9n),S.cell(row,2n))
  +link = Q.link(own,row)
  %Equal.sym(S.Value,arms(own,Y.input(xs,ys),S.word(i),child,scan),spread(xs,ys,k,S.bit(link),S.bit(shut),child,scan),
    loaded(own,xs,ys,i,child,scan,inside)) : {_ == X.value(xs,chosen(sub,tail,own,p,xs,ys,i)) : S.Value}
  route(xs,ys,Nat.is_eq(k,7n),Nat.is_eq(k,5n),shut,link,child,scan,
    Q.run(sub,own,p,False{},xs,ys,D.At{S.cell(row,1n)}),
    Q.run(S.Visit{sub,tail},own,p,tupled(ys,i),xs,ys,R.first(xs,row)),one,two)
