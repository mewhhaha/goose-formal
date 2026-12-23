import Base
import ./Bits.bend as B
import ./ClassInvariant.bend as N
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageFrame.bend as F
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

def Begin(+a: Bool,+b: Bool,+c: Bool,+t: Bool,+inside: Bool,+v: Nat,+e: Nat) -> Data:
  {S.choose(F.both(F.either(S.bit(a),S.bit(b)),S.bit(c)),S.widen32(S.within(inside,S.word(v))),
     S.choose(S.bit(t),S.word(e),S.boundary(True{},0n))) ==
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
    case False{} True{} _ False{} _: {==}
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
  S.choose(F.both(F.either(F.eq(k,8n),F.eq(k,9n)),F.ge(d)),S.widen32(F.column(r,4n,d,4n)),
    S.choose(F.eq(k,13n),e,z))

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
def route(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+int: Bool,+ref: Bool,+arr: Bool,+shut: Bool,
          +en: Bool,+a: Bool,+b: Bool,+child: S.Value,+scan: S.Value,+item: X.Reply,+all: X.Reply,
          one: @yes: {arr == True{} : Bool} -> @ok: {shut == True{} : Bool} -> {child == X.value(xs,item) : S.Value},
          two: @no: {arr == False{} : Bool} -> {scan == X.value(xs,all) : S.Value}) ->
  {S.choose(S.bit(int),X.value(xs,X.Flagged{a,ys}),S.choose(S.bit(ref),X.value(xs,X.Flagged{b,ys}),
     S.choose(S.bit(arr),S.choose(S.bit(shut),child,X.value(xs,X.Flagged{False{},ys})),
       S.choose(S.bit(en),X.value(xs,X.Flagged{False{},ys}),scan)))) ==
   X.value(xs,Bool.pick(X.Reply,int,X.Flagged{a,ys},Bool.pick(X.Reply,ref,X.Flagged{b,ys},
     Bool.pick(X.Reply,arr,Bool.pick(X.Reply,shut,item,X.Flagged{False{},ys}),
       Bool.pick(X.Reply,en,X.Flagged{False{},ys},all))))) : S.Value}:
  match int ref arr shut en:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} True{} _: one({==},{==})
    case False{} False{} True{} False{} _: {==}
    case False{} False{} False{} _ True{}: {==}
    case False{} False{} False{} _ False{}: two({==})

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

def spread(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+st: Nat,+len: Nat,shut: S.Value,en: S.Value,
           child: S.Value,scan: S.Value) -> S.Value:
  +no = X.value(xs,X.Flagged{False{},ys})
  S.choose(S.bit(Nat.is_eq(k,3n)),X.value(xs,X.Flagged{Nat.is_eq(st,0n),ys}),
    S.choose(S.bit(Nat.is_eq(k,7n)),X.value(xs,X.Flagged{Nat.is_ne(len,0n),ys}),
      S.choose(S.bit(Nat.is_eq(k,5n)),S.choose(shut,child,no),S.choose(en,no,scan))))

def decided(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+st: Nat,+len: Nat,+a: Nat,+n: Nat,+fl: Nat,
            +child: S.Value,+scan: S.Value) ->
  {F.arms(Y.input(xs,ys),S.word(k),S.word(st),S.word(len),S.word(a),S.word(n),S.word(fl),child,scan) ==
   spread(xs,ys,k,st,len,S.bit(R.closed(a,n)),S.bit(R.variable(k,fl)),child,scan) : S.Value}:
  +x = Nat.is_eq(a,0n)
  +y = Nat.is_eq(a,2n)
  +z = D.nonnegative(n)
  +u = Nat.is_eq(k,9n)
  +v = Nat.is_ne(B.single(31n,fl),0n)
  +shut = F.either(S.bit(x),F.both(S.bit(y),S.bit(z)))
  +en = F.both(S.bit(u),S.bit(v))
  %limited(x,y,z) : {spread(xs,ys,k,st,len,shut,en,child,scan) == spread(xs,ys,k,st,len,_,S.bit(R.variable(k,fl)),child,scan) : S.Value}
  %together(u,v) : {spread(xs,ys,k,st,len,shut,en,child,scan) == spread(xs,ys,k,st,len,shut,_,child,scan) : S.Value}
  {==}

def arms(+r: S.Value,+v: S.Value,child: S.Value,scan: S.Value) -> S.Value:
  F.arms(r,F.column(r,5n,v,0n),F.column(r,5n,v,10n),F.column(r,5n,v,11n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),
    F.column(r,5n,v,5n),child,scan)

def loaded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+child: S.Value,+scan: S.Value,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {arms(Y.input(xs,ys),S.word(i),child,scan) ==
   spread(xs,ys,S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),10n),S.cell(S.row_at(ys,i),11n),
     S.bit(R.closed(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n))),
     S.bit(R.variable(S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),5n))),child,scan) : S.Value}:
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +st = S.cell(row,10n)
  +len = S.cell(row,11n)
  +a = S.cell(row,9n)
  +n = S.cell(row,2n)
  +fl = S.cell(row,5n)
  +goal = spread(xs,ys,k,st,len,S.bit(R.closed(a,n)),S.bit(R.variable(k,fl)),child,scan)
  %Equal.sym(S.Value,F.column(r,5n,v,0n),S.word(k),opened(xs,ys,i,0n,inside)) :
    {F.arms(r,_,F.column(r,5n,v,10n),F.column(r,5n,v,11n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),F.column(r,5n,v,5n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,10n),S.word(st),opened(xs,ys,i,10n,inside)) :
    {F.arms(r,S.word(k),_,F.column(r,5n,v,11n),F.column(r,5n,v,9n),F.column(r,5n,v,2n),F.column(r,5n,v,5n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,11n),S.word(len),opened(xs,ys,i,11n,inside)) :
    {F.arms(r,S.word(k),S.word(st),_,F.column(r,5n,v,9n),F.column(r,5n,v,2n),F.column(r,5n,v,5n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,9n),S.word(a),opened(xs,ys,i,9n,inside)) :
    {F.arms(r,S.word(k),S.word(st),S.word(len),_,F.column(r,5n,v,2n),F.column(r,5n,v,5n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,2n),S.word(n),opened(xs,ys,i,2n,inside)) :
    {F.arms(r,S.word(k),S.word(st),S.word(len),S.word(a),_,F.column(r,5n,v,5n),child,scan) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,5n,v,5n),S.word(fl),opened(xs,ys,i,5n,inside)) :
    {F.arms(r,S.word(k),S.word(st),S.word(len),S.word(a),S.word(n),_,child,scan) == goal : S.Value}
  decided(xs,ys,k,st,len,a,n,fl,child,scan)

def chosen(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  R.choose(xs,ys,S.row_at(ys,i),+zs => +k => R.run(sub,p,xs,zs,D.At{k}),+zs => +j => R.run(S.Visit{sub,tail},p,xs,zs,j))

def agree(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +child: S.Value,+scan: S.Value,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          one: @yes: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == True{} : Bool} ->
               @ok: {R.closed(S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n)) == True{} : Bool} ->
               {child == X.value(xs,R.run(sub,p,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)})) : S.Value},
          two: @no: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool} ->
               {scan == X.value(xs,R.run(S.Visit{sub,tail},p,xs,ys,R.first(xs,S.row_at(ys,i)))) : S.Value}) ->
  {arms(Y.input(xs,ys),S.word(i),child,scan) == X.value(xs,chosen(sub,tail,p,xs,ys,i)) : S.Value}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +st = S.cell(row,10n)
  +len = S.cell(row,11n)
  +shut = R.closed(S.cell(row,9n),S.cell(row,2n))
  +en = R.variable(k,S.cell(row,5n))
  %Equal.sym(S.Value,arms(Y.input(xs,ys),S.word(i),child,scan),spread(xs,ys,k,st,len,S.bit(shut),S.bit(en),child,scan),
    loaded(xs,ys,i,child,scan,inside)) : {_ == X.value(xs,chosen(sub,tail,p,xs,ys,i)) : S.Value}
  route(xs,ys,Nat.is_eq(k,3n),Nat.is_eq(k,7n),Nat.is_eq(k,5n),shut,en,Nat.is_eq(st,0n),Nat.is_ne(len,0n),child,scan,
    R.run(sub,p,xs,ys,D.At{S.cell(row,1n)}),R.run(S.Visit{sub,tail},p,xs,ys,R.first(xs,row)),one,two)
