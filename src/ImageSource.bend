import Base
import ./ImageRule.bend as A
import ./ImageAgreement.bend as P
import ./SizeClass.bend as R
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Bits.bend as B
import ./Signed.bend as Z

def prove(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: R.Cursor) -> Data:
  {M.search0(s,P.owner(xs,ys),R.index(at)) == A.value(A.run(s,xs,ys,at)) : S.Value}

def All(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+at: R.Cursor -> prove(s,xs,ys,at)

def test(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def step(+enabled: Bool,+child: Maybe<&2,Bool>,+tail: Maybe<&2,Bool>) ->
  {S.choose(test(S.bit(enabled),A.value(child)),S.bit(True{}),A.value(tail)) ==
   A.value(A.step(enabled,child,tail)) : S.Value}:
  match enabled child:
    case False{} _: {==}
    case True{} None{}: {==}
    case True{} Some{True{}}: {==}
    case True{} Some{False{}}: {==}

def walk(+active: Bool,+used: Bool,+sub: S.Schedule,+rest: S.Schedule,
         +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+next: Nat,
         child: All(sub,xs,ys),tail: All(rest,xs,ys)) ->
  {S.choose(S.bit(active),S.choose(test(S.bit(used),M.search0(sub,P.owner(xs,ys),S.word(k))),
      S.bit(True{}),M.search0(rest,P.owner(xs,ys),S.word(next))),S.bit(False{})) ==
    A.value(A.walk(active,True{},A.step(used,A.run(sub,xs,ys,R.At{k}),A.run(rest,xs,ys,R.At{next})))) : S.Value}:
  match active:
    case False{}: {==}
    case True{}:
      +x = A.run(sub,xs,ys,R.At{k})
      +y = A.run(rest,xs,ys,R.At{next})
      +z = M.search0(rest,P.owner(xs,ys),S.word(next))
      %Equal.sym(S.Value,M.search0(sub,P.owner(xs,ys),S.word(k)),A.value(x),child(R.At{k})) :
        {S.choose(test(S.bit(used),_),S.bit(True{}),z) == A.value(A.step(used,x,y)) : S.Value}
      %Equal.sym(S.Value,z,A.value(y),tail(R.At{next})) :
        {S.choose(test(S.bit(used),A.value(x)),S.bit(True{}),_) == A.value(A.step(used,x,y)) : S.Value}
      step(used,x,y)

def body(+active: Bool,+row: S.Value,+s: S.Schedule,+t: S.Schedule,+r: S.Value) -> S.Value:
  hit = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.member(row,1n),S.power(19n)),S.word(0n))
  key = S.widen32(S.member(row,10n))
  +next = S.seq(row,S.widen32(S.member(row,6n)))
  S.choose(S.bit(active),
    S.choose(S.seq(row,test(hit,M.search0(s,r,key))),S.seq(row,S.bit(True{})),
      S.seq(next,M.search0(t,r,next))),S.bit(False{}))

def miss(+b: Bool,+r: Maybe<&2,Bool>) ->
  {S.choose(S.bit(b),S.Fault{},S.bit(False{})) == A.value(A.walk(b,False{},r)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def link(+active: Bool,+inside: Bool,+row: List<&2,Nat>,+s: S.Schedule,+t: S.Schedule,
         +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,child: All(s,xs,ys),tail: All(t,xs,ys)) ->
  {body(active,S.within(inside,S.Good{S.Row{row}}),s,t,P.owner(xs,ys)) ==
   A.value(A.walk(active,inside,A.step(A.active(row),A.run(s,xs,ys,R.At{R.wide(row,10n)}),
     A.run(t,xs,ys,R.At{R.wide(row,6n)})))) : S.Value}:
  match inside:
    case True{}: walk(active,A.active(row),s,t,xs,ys,R.wide(row,10n),R.wide(row,6n),child,tail)
    case False{}:
      miss(active,A.step(A.active(row),A.run(s,xs,ys,R.At{R.wide(row,10n)}),
        A.run(t,xs,ys,R.At{R.wide(row,6n)})))

def visit(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          child: All(s,xs,ys),tail: All(t,xs,ys),+i: Nat) ->
  prove(S.Visit{s,t},xs,ys,R.At{i}):
  link(R.nonnegative(i),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),s,t,xs,ys,child,tail)

def cursor(+xs: List<&2,List<&2,Nat>>,+kind: Nat,+d: Nat) -> S.Value:
  yes = test(either(S.bit(Nat.is_eq(kind,8n)),S.bit(Nat.is_eq(kind,9n))),S.bit(R.nonnegative(d)))
  first = S.widen32(S.within(Nat.is_lt(d,S.rows(xs)),S.word(S.cell(S.row_at(xs,d),4n))))
  S.choose(yes,first,S.boundary(True{},0n))

def start(+a: Bool,+b: Bool,+c: Bool,+ok: Bool,+v: Nat) ->
  {S.choose(test(either(S.bit(a),S.bit(b)),S.bit(c)),S.widen32(S.within(ok,S.word(v))),S.boundary(True{},0n)) ==
   R.index(Bool.pick(R.Cursor,Bool.and(Bool.or(a,b),c),
     Bool.pick(R.Cursor,ok,R.At{S.link(True{},v)},R.Outside{}),R.NoFields{})) : S.Value}:
  match a b c ok:
    case True{} _ True{} True{}: {==}
    case True{} _ True{} False{}: {==}
    case True{} _ False{} _: {==}
    case False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} False{} _: {==}
    case False{} False{} _ _: {==}

def first(+xs: List<&2,List<&2,Nat>>,+kind: Nat,+d: Nat) ->
  {cursor(xs,kind,d) == R.index(R.first(xs,kind,d)) : S.Value}:
  start(Nat.is_eq(kind,8n),Nat.is_eq(kind,9n),R.nonnegative(d),
    Nat.is_lt(d,S.rows(xs)),S.cell(S.row_at(xs,d),4n))

def outside(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {S.Fault{} == A.value(A.run(s,xs,ys,R.Outside{})) : S.Value}:
  match s:
    case S.Query{S.Visit{_,_}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Query{S.Query{_}}: {==}
    case S.Visit{_,_}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def scan(+s: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(i,M.search0(s,r,i))

def path(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: R.Cursor,
         next: All(s,xs,ys)) ->
  {scan(s,P.owner(xs,ys),R.index(at)) == A.value(A.run(s,xs,ys,at)) : S.Value}:
  match at:
    case R.Outside{}: outside(s,xs,ys)
    case R.NoFields{}: next(R.NoFields{})
    case R.At{+i}: next(R.At{i})

def fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           next: All(s,xs,ys)) ->
  {scan(s,P.owner(xs,ys),cursor(xs,S.cell(row,0n),S.cell(row,3n))) ==
   A.value(A.run(s,xs,ys,A.head(xs,row))) : S.Value}:
  +i = A.head(xs,row)
  %Equal.sym(S.Value,cursor(xs,S.cell(row,0n),S.cell(row,3n)),R.index(i),
      first(xs,S.cell(row,0n),S.cell(row,3n))) :
    {scan(s,P.owner(xs,ys),_) == A.value(A.run(s,xs,ys,i)) : S.Value}
  path(s,xs,ys,i,next)

def modes(+a: Bool,+b: Bool,+c: Bool,+x: Maybe<&2,Bool>) ->
  {either(either(S.bit(a),test(S.bit(b),S.bit(c))),A.value(x)) ==
   A.value(A.pick(Bool.or(a,Bool.and(b,c)),Some{True{}},x)) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def choose(+b: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+v: S.Value,
           same: {v == A.value(y) : S.Value}) ->
  {S.choose(S.bit(b),A.value(x),v) == A.value(A.pick(b,x,y)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: same

def array(+mode: Nat,n: Nat,child: S.Value) -> S.Value:
  either(either(S.bit(Nat.is_eq(mode,1n)),test(S.bit(Nat.is_eq(mode,2n)),S.bit(Cmp.is_lt(Z.compare(n,0n))))),child)

def choice(+is_array: Bool,+mode: Nat,+n: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>) ->
  {S.choose(S.bit(is_array),array(mode,n,A.value(x)),A.value(y)) ==
   A.value(A.pick(is_array,A.pick(A.open(mode,n),Some{True{}},x),y)) : S.Value}:
  match is_array:
    case True{}: modes(Nat.is_eq(mode,1n),Nat.is_eq(mode,2n),Cmp.is_lt(Z.compare(n,0n)),x)
    case False{}: {==}

def leaf(+b: Bool,+c: Bool,+x: S.Value,+y: Maybe<&2,Bool>,same: {x == A.value(y) : S.Value}) ->
  {S.choose(test(S.bit(b),S.bit(c)),S.bit(True{}),x) ==
   A.value(A.pick(Bool.and(b,c),Some{True{}},y)) : S.Value}:
  match b c:
    case True{} True{}: {==}
    case True{} False{}: same
    case False{} _: same

def decision(+row: List<&2,Nat>,element: S.Value,fields: S.Value) -> S.Value:
  +k = S.cell(row,0n)
  flag = Nat.is_ne(B.single(31n,S.cell(row,5n)),0n)
  S.choose(test(S.bit(Nat.is_eq(k,9n)),S.bit(flag)),S.bit(True{}),
    S.choose(S.bit(Nat.is_eq(k,3n)),S.bit(Nat.is_ne(S.cell(row,10n),0n)),
      S.choose(S.bit(Nat.is_eq(k,7n)),S.bit(Nat.is_eq(S.cell(row,11n),0n)),
        S.choose(S.bit(Nat.is_eq(k,5n)),array(S.cell(row,9n),S.cell(row,2n),element),fields))))

def decide(+row: List<&2,Nat>,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>) ->
  {decision(row,A.value(x),A.value(y)) == A.value(A.decide(row,x,y)) : S.Value}:
  +k = S.cell(row,0n)
  +a = Nat.is_eq(k,5n)
  +b = Nat.is_eq(k,7n)
  +c = Nat.is_eq(k,3n)
  +int = Nat.is_ne(S.cell(row,10n),0n)
  +ref = Nat.is_eq(S.cell(row,11n),0n)
  +m = S.cell(row,9n)
  +n = S.cell(row,2n)
  +final = A.pick(a,A.pick(A.open(m,n),Some{True{}},x),y)
  +last = A.pick(b,Some{ref},final)
  +array_or_scan = S.choose(S.bit(a),array(m,n,A.value(x)),A.value(y))
  +next = S.choose(S.bit(b),S.bit(ref),array_or_scan)
  leaf(Nat.is_eq(k,9n),Nat.is_ne(B.single(31n,S.cell(row,5n)),0n),
    S.choose(S.bit(c),S.bit(int),next),A.pick(c,Some{int},last),
    choose(c,Some{int},last,next,choose(b,Some{ref},final,array_or_scan,choice(a,m,n,x,y))))

def inside(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +row: List<&2,Nat>,child: All(s,xs,ys),tail: All(t,xs,ys)) ->
  {decision(row,M.search0(s,P.owner(xs,ys),S.word(S.cell(row,1n))),
     scan(t,P.owner(xs,ys),cursor(xs,S.cell(row,0n),S.cell(row,3n)))) ==
   A.value(A.decide(row,A.run(s,xs,ys,R.At{S.cell(row,1n)}),A.run(t,xs,ys,A.head(xs,row)))) : S.Value}:
  +k : R.Cursor = R.At{S.cell(row,1n)}
  +x = A.run(s,xs,ys,k)
  +y = A.run(t,xs,ys,A.head(xs,row))
  +z = scan(t,P.owner(xs,ys),cursor(xs,S.cell(row,0n),S.cell(row,3n)))
  %Equal.sym(S.Value,M.search0(s,P.owner(xs,ys),R.index(k)),A.value(x),child(k)) :
    {decision(row,_,z) == A.value(A.decide(row,x,y)) : S.Value}
  %Equal.sym(S.Value,z,A.value(y),fields(t,xs,ys,row,tail)) :
    {decision(row,A.value(x),_) == A.value(A.decide(row,x,y)) : S.Value}
  decide(row,x,y)

def eq(x: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,S.word(k))

def nz(x: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},x,S.word(0n))

def begin(s: S.Schedule,t: S.Schedule,+r: S.Value,+row: S.Value) -> S.Value:
  +k = S.member(row,0n)
  +d = S.member(row,3n)
  +m = S.member(row,9n)
  flag = nz(S.binary(S.BitAnd{64n},S.Exact{},S.member(row,5n),S.power(31n)))
  open = either(eq(m,1n),test(eq(m,2n),S.binary(S.SignedLt{},S.Exact{},S.member(row,2n),S.word(0n))))
  guard = test(either(eq(k,8n),eq(k,9n)),S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)))
  first = S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,d,S.word(4n))))
  S.seq(row,S.choose(test(eq(k,9n),flag),S.bit(True{}),
    S.choose(eq(k,3n),nz(S.member(row,10n)),
      S.choose(eq(k,7n),eq(S.member(row,11n),0n),
        S.choose(eq(k,5n),either(open,M.search0(s,r,S.member(row,1n))),
          scan(t,r,S.choose(guard,first,S.boundary(True{},0n))))))))

def read(+ok: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>,child: All(s,xs,ys),tail: All(t,xs,ys)) ->
  {begin(s,t,P.owner(xs,ys),S.within(ok,S.Good{S.Row{row}})) ==
   A.value(A.pick(ok,A.decide(row,A.run(s,xs,ys,R.At{S.cell(row,1n)}),A.run(t,xs,ys,A.head(xs,row))),None{})) : S.Value}:
  match ok:
    case True{}: inside(s,t,xs,ys,row,child,tail)
    case False{}: {==}

def query(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          child: All(s,xs,ys),tail: All(t,xs,ys),+i: Nat) ->
  prove(S.Query{S.Visit{s,t}},xs,ys,R.At{i}):
  read(Nat.is_lt(i,S.rows(ys)),s,t,xs,ys,S.row_at(ys,i),child,tail)

def induction(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: R.Cursor) ->
  prove(s,xs,ys,at):
  match s at:
    case S.Query{S.Visit{+sub,+rest}} R.At{+i}:
      query(sub,rest,xs,ys,+k => induction(sub,xs,ys,k),+k => induction(rest,xs,ys,k),i)
    case S.Visit{+sub,+rest} R.At{+i}:
      visit(sub,rest,xs,ys,+k => induction(sub,xs,ys,k),+k => induction(rest,xs,ys,k),i)
    case S.Query{S.Visit{_,_}} R.NoFields{}: {==}
    case S.Query{S.Visit{_,_}} R.Outside{}: {==}
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Visit{_,_} R.NoFields{}: {==}
    case S.Visit{_,_} R.Outside{}: {==}
    case S.NoChild{} R.At{_}: {==}
    case S.NoChild{} R.NoFields{}: {==}
    case S.NoChild{} R.Outside{}: {==}
    case S.Exhausted{} _: {==}

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == A.value(A.result(xs,ys,i)) : S.Value}:
  %P.agree(p,xs,ys,i) : {_ == A.value(A.result(xs,ys,i)) : S.Value}
  induction(A.plan(xs,ys),xs,ys,R.At{i})

def recover(+r: Maybe<&2,Bool>) ->
  {S.predicate(A.value(r)) == r : Maybe<&2,Bool>}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == A.result(xs,ys,i) : Maybe<&2,Bool>}:
  +r = A.result(xs,ys,i)
  %Equal.sym(S.Value,M.search0(A.plan(xs,ys),P.owner(xs,ys),S.word(i)),A.value(r),
    induction(A.plan(xs,ys),xs,ys,R.At{i})) : {S.predicate(_) == r : Maybe<&2,Bool>}
  recover(r)
