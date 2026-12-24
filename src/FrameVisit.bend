import Base
import ./BINDINGS.bend as BND
import ./Bits.bend as B
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./LinkedGuard.bend as J
import ./RegionCache.bend as C
import ./FrameRows.bend as H
import ./RegionRule.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./TailRule.bend as U

def tag(g: R.Group) -> Nat:
  match g:
    case R.Owner{}: 0n
    case R.Record{}: 1n
    case R.Items{}: 2n
    case R.Payloads{}: 3n

# Only the item loop holds an i64 cursor. The others compare the original
# i32 field, then sign-extend it when indexing the node table.
def index(g: R.Group,j: Nat) -> Nat:
  match g:
    case R.Items{}: j
    case _: B.extend(31n,32n,j)

def follow(g: R.Group,j: Nat) -> Nat:
  match g:
    case R.Items{}: B.extend(31n,32n,j)
    case _: j

def receiver(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

# One node of the schedule. The source runs it in its environment, where a
# loop also finds the record, the cursor and the size so far.
def go(m: F.Mode,s: S.Schedule,g: R.Group,env: G.Env,r: S.Value,j: S.Value,a: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_query(s,tag(g),r,j,a)
    case F.Source{+c,n,l}: G.execute(F.expand(c,n,l,s,g),env,U.policy(c))

# A call for one type. Its arguments are evaluated once, before the body.
def ask(m: F.Mode,s: S.Schedule,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_query(s,0n,r,i,S.Fault{})
    case F.Source{+c,n,l}: S.seq(r,S.seq(i,G.execute(F.expand(c,n,l,s,R.Owner{}),G.Bind{BND.at(1n),i,G.Bind{BND.at(0n),r,env}},U.policy(c))))

def call(m: F.Mode,s: S.Schedule,env: G.Env,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: S.Value) -> S.Value:
  ask(m,s,env,receiver(xs,ys),i)

def answer(+m: F.Mode,s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> C.Reply:
  R.run(s,F.way(m),R.Owner{},xs,ys,D.At{i},0n)

# Every table that a source call meets has the size that its trees were
# resolved with.
def extent(m: F.Mode,types: Nat,nodes: Nat) -> List<&2,Nat>:
  match m:
    case F.Model{}: [types,nodes]
    case F.Source{_,n,l}: [n,l]

def Fit(m: F.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Data:
  {extent(m,S.rows(ys),S.rows(xs)) == [S.rows(ys),S.rows(xs)] : List<&2,Nat>}

def moved(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          same: {S.rows(zs) == S.rows(ys) : Nat},fit: Fit(m,xs,ys)) -> Fit(m,xs,zs):
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),same) : {extent(m,_,S.rows(xs)) == [_,S.rows(xs)] : List<&2,Nat>}
  fit

def Call(+m: F.Mode,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @fit: Fit(m,xs,ys) ->
  {call(m,s,env,xs,ys,S.word(i)) == C.value(xs,answer(m,s,xs,ys,i)) : S.Value}

def walk(m: F.Mode,s: S.Schedule,g: R.Group,env: G.Env,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,a: Nat) -> S.Value:
  go(m,s,g,env,receiver(xs,ys),S.word(j),S.word(a))

def reply(+m: F.Mode,s: S.Schedule,+g: R.Group,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,a: Nat) -> C.Reply:
  R.run(s,F.way(m),g,xs,ys,D.At{index(g,j)},a)

def Walk(+m: F.Mode,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+g: R.Group -> @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+a: Nat -> @+env: G.Env -> @fit: Fit(m,xs,ys) ->
  @+r: {G.lookup(env,BND.at(0n)) == receiver(xs,ys) : S.Value} -> @+c: {G.lookup(env,F.cursor(g)) == S.word(j) : S.Value} ->
  @+n: {G.lookup(env,F.size(g)) == S.word(a) : S.Value} ->
  {walk(m,s,g,env,xs,ys,j,a) == C.value(xs,reply(m,s,g,xs,ys,j,a)) : S.Value}

def eq(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def ne(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},v,S.word(k))

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def pair(a: S.Value,b: S.Value) -> S.Value:
  S.apply(~S.pair,a,b)

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def test(g: R.Group,j: S.Value) -> S.Value:
  match g:
    case R.Items{}: S.binary(S.SignedGe{},S.Exact{},j,S.word(0n))
    case _: S.binary(S.SignedGe32{},S.Exact{},j,S.word(0n))

def gate(+g: R.Group,+j: Nat) -> {test(g,S.word(j)) == S.bit(D.nonnegative(index(g,j))) : S.Value}:
  match g:
    case R.Owner{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}
    case R.Record{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}
    case R.Items{}: {==}
    case R.Payloads{}:
      %J.zero(j) : {S.bit(Cmp.is_ge(Z.compare32(j,0n))) == S.bit(Cmp.is_ge(_)) : S.Value}
      {==}

# Every branch of the source rebinds the size and the owner.
def pass(v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+a => pair(a,r))))

def passed(+xs: List<&2,List<&2,Nat>>,+r: C.Reply) ->
  {pass(C.value(xs,r)) == C.value(xs,r) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{w,ys}: {==}

def held(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+valid: Bool,+w: Nat) ->
  {pair(S.checked(valid,w),receiver(xs,ys)) == C.value(xs,Q.add(S.checked(valid,w),ys)) : S.Value}:
  match valid:
    case True{}: {==}
    case False{}: {==}

def sum(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+n: Nat) ->
  {pair(S.calculate(S.Plus{},False{},p,S.word(a),S.word(n)),receiver(xs,ys)) == C.value(xs,R.plus(p,a,n,ys)) : S.Value}:
  match p:
    case S.Exact{}: held(xs,ys,S.safe(S.Plus{},63n,a,n),S.sum(64n,a,n))
    case S.Modulo{_}: {==}

def less(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+m: Nat) ->
  {pair(S.calculate(S.Minus{},False{},p,S.word(n),S.word(m)),receiver(xs,ys)) ==
   C.value(xs,Q.add(S.calculate(S.Minus{},False{},p,S.word(n),S.word(m)),ys)) : S.Value}:
  match p:
    case S.Exact{}: held(xs,ys,S.safe(S.Minus{},63n,n,m),S.difference(64n,n,m))
    case S.Modulo{_}: {==}

# The component helper, whose integer test guards the recursive call.
def part(+r: S.Value,+k: S.Value,child: S.Value) -> S.Value:
  S.seq(r,S.seq(k,S.choose(both(both(S.binary(S.SignedGe{},S.Exact{},k,S.word(0n)),eq(column(r,5n,k,0n),3n)),
    eq(column(r,5n,k,10n),1n)),pair(S.word(10n),r),child)))

def part_case(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+c: C.Reply,
              +n: Bool,+ok: Bool,+a: Bool,+b: Bool) ->
  {S.choose(both(both(S.bit(n),S.within(ok,S.bit(a))),S.within(ok,S.bit(b))),pair(S.word(10n),receiver(xs,ys)),C.value(xs,c)) ==
   C.value(xs,Bool.pick(C.Reply,n,Bool.pick(C.Reply,ok,Bool.pick(C.Reply,Bool.and(a,b),C.Width{10n,ys},c),C.Failed{}),c)) : S.Value}:
  match n ok a b:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def eased(+ok: Bool,+v: Nat,+k: Nat) ->
  {eq(S.within(ok,S.word(v)),k) == S.within(ok,S.bit(Nat.is_eq(v,k))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def component(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+c: C.Reply) ->
  {part(receiver(xs,ys),S.word(k),C.value(xs,c)) == C.value(xs,R.component(ys,k,c)) : S.Value}:
  +n = D.nonnegative(k)
  +ok = Nat.is_lt(k,S.rows(ys))
  +row = S.row_at(ys,k)
  +x = S.cell(row,0n)
  +y = S.cell(row,10n)
  +want = C.value(xs,R.component(ys,k,c))
  %Equal.sym(S.Value,eq(S.within(ok,S.word(x)),3n),S.within(ok,S.bit(Nat.is_eq(x,3n))),eased(ok,x,3n)) :
    {S.choose(both(both(S.bit(n),_),eq(S.within(ok,S.word(y)),1n)),pair(S.word(10n),receiver(xs,ys)),C.value(xs,c)) == want : S.Value}
  %Equal.sym(S.Value,eq(S.within(ok,S.word(y)),1n),S.within(ok,S.bit(Nat.is_eq(y,1n))),eased(ok,y,1n)) :
    {S.choose(both(both(S.bit(n),S.within(ok,S.bit(Nat.is_eq(x,3n)))),_),pair(S.word(10n),receiver(xs,ys)),C.value(xs,c)) == want : S.Value}
  part_case(xs,ys,c,n,ok,Nat.is_eq(x,3n),Nat.is_eq(y,1n))

def plus(+p: S.Policy,+a: Nat,v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => pair(S.calculate(S.Plus{},False{},p,S.word(a),S.first(x)),r)))

def added(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+a: Nat,+r: C.Reply) ->
  {plus(p,a,C.value(xs,r)) == C.value(xs,R.add(p,a,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+n,ys}: sum(p,xs,ys,a,n)

# A record subtracts the checked size read from the returned table.
def minus(+p: S.Policy,+k: Nat,v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r =>
    pair(S.calculate(S.Minus{},False{},p,S.first(x),column(r,5n,S.word(k),7n)),r)))

def swapped(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ok: Bool,+a: Nat,+n: Nat,+m: Nat) ->
  {plus(p,a,pair(S.calculate(S.Minus{},False{},p,S.word(n),S.within(ok,S.word(m))),receiver(xs,ys))) ==
   C.value(xs,Bool.pick(C.Reply,ok,R.add(p,a,Q.add(S.calculate(S.Minus{},False{},p,S.word(n),S.word(m)),ys)),C.Failed{})) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +v = S.calculate(S.Minus{},False{},p,S.word(n),S.word(m))
      +r = Q.add(v,ys)
      %Equal.sym(S.Value,pair(v,receiver(xs,ys)),C.value(xs,r),less(p,xs,ys,n,m)) :
        {plus(p,a,_) == C.value(xs,R.add(p,a,r)) : S.Value}
      added(p,xs,a,r)

def exchange(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+a: Nat,+r: C.Reply) ->
  {plus(p,a,minus(p,k,C.value(xs,r))) == C.value(xs,R.exchange(p,k,a,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+n,+ys}: swapped(p,xs,ys,Nat.is_lt(k,S.rows(ys)),a,n,S.cell(S.row_at(ys,k),7n))

def larger(+a: Nat,v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+n =>
    S.bind(S.choose(S.binary(S.SignedGt{},S.Exact{},n,S.word(a)),n,S.word(a)),+m => pair(m,r)))))

def maximum(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+yes: Bool,+a: Nat,+n: Nat) ->
  {S.bind(S.choose(S.bit(yes),S.word(n),S.word(a)),+m => pair(m,receiver(xs,ys))) ==
   C.value(xs,C.Width{Bool.pick(Nat,yes,n,a),ys}) : S.Value}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def largest(+xs: List<&2,List<&2,Nat>>,+a: Nat,+r: C.Reply) ->
  {larger(a,C.value(xs,r)) == C.value(xs,R.largest(a,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+n,ys}: maximum(xs,ys,Cmp.is_gt(Z.compare(n,a)),a,n)

def refers(+k: S.Value,e: S.Value) -> S.Value:
  either(eq(k,7n),both(eq(k,3n),ne(e,0n)))

def merged(+a: Bool,+b: Bool,+c: Bool) ->
  {either(S.bit(a),both(S.bit(b),S.bit(c))) == S.bit(Bool.or(a,Bool.and(b,c))) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} _: {==}

def referred(+ok: Bool,+k: Nat,+e: Nat) ->
  {refers(S.within(ok,S.word(k)),S.within(ok,S.word(e))) ==
   S.within(ok,S.bit(Bool.or(Nat.is_eq(k,7n),Bool.and(Nat.is_eq(k,3n),Nat.is_ne(e,0n))))) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}: merged(Nat.is_eq(k,7n),Nat.is_eq(k,3n),Nat.is_ne(e,0n))

def either_reply(+xs: List<&2,List<&2,Nat>>,+ok: Bool,+test: Bool,+yes: C.Reply,+no: C.Reply) ->
  {S.choose(S.within(ok,S.bit(test)),C.value(xs,yes),C.value(xs,no)) ==
   C.value(xs,Bool.pick(C.Reply,ok,Bool.pick(C.Reply,test,yes,no),C.Failed{})) : S.Value}:
  match ok test:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def item(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+a: Nat,+r: C.Reply) ->
  {S.choose(refers(column(receiver(xs,ys),5n,S.word(k),0n),column(receiver(xs,ys),5n,S.word(k),10n)),
     pair(S.calculate(S.Plus{},False{},p,S.word(a),S.word(8n)),receiver(xs,ys)),plus(p,a,C.value(xs,r))) ==
   C.value(xs,R.item(p,ys,k,a,r)) : S.Value}:
  +ok = Nat.is_lt(k,S.rows(ys))
  +row = S.row_at(ys,k)
  +x = S.cell(row,0n)
  +e = S.cell(row,10n)
  +two = pair(S.calculate(S.Plus{},False{},p,S.word(a),S.word(8n)),receiver(xs,ys))
  +want = C.value(xs,R.item(p,ys,k,a,r))
  %Equal.sym(S.Value,refers(S.within(ok,S.word(x)),S.within(ok,S.word(e))),S.within(ok,S.bit(R.pointer(row))),referred(ok,x,e)) :
    {S.choose(_,two,plus(p,a,C.value(xs,r))) == want : S.Value}
  %Equal.sym(S.Value,two,C.value(xs,R.plus(p,a,8n,ys)),sum(p,xs,ys,a,8n)) :
    {S.choose(S.within(ok,S.bit(R.pointer(row))),_,plus(p,a,C.value(xs,r))) == want : S.Value}
  %Equal.sym(S.Value,plus(p,a,C.value(xs,r)),C.value(xs,R.add(p,a,r)),added(p,xs,a,r)) :
    {S.choose(S.within(ok,S.bit(R.pointer(row))),C.value(xs,R.plus(p,a,8n,ys)),_) == want : S.Value}
  either_reply(xs,ok,R.pointer(row),R.plus(p,a,8n,ys),R.add(p,a,r))

def pick(+xs: List<&2,List<&2,Nat>>,+test: Bool,+yes: C.Reply,+no: C.Reply) ->
  {S.choose(S.bit(test),C.value(xs,yes),C.value(xs,no)) ==
   C.value(xs,Bool.pick(C.Reply,test,yes,no)) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

# The steps of one visit on whole values. The model and the source both
# unfold to them. They differ in the nested call and in the next visit,
# which the mode selects, and the source binds two results lazily.
def lazy(m: F.Mode) -> Bool:
  match m:
    case F.Model{}: True{}
    case F.Source{_,_,_}: False{}

def plain(r: S.Value,i: S.Value) -> S.Value:
  eq(S.binary(S.BitAnd{64n},S.Exact{},column(r,4n,i,1n),S.power(19n)),0n)

# Reload the successor from the returned record. Only the type table
# changes, so projection of its node table still gives xs.
def next(g: R.Group,r: S.Value,i: S.Value) -> S.Value:
  match g:
    case R.Items{}: S.widen32(column(r,4n,i,6n))
    case _: column(r,4n,i,6n)

def scope(+g: R.Group,step: S.Value,r: S.Value,j: S.Value,a: S.Value,env: G.Env) -> G.Env:
  G.Bind{BND.at(0n),r,G.Bind{F.size(g),a,G.Bind{F.cursor(g),j,G.Bind{F.state(g),step,env}}}}

def advance(+m: F.Mode,t: S.Schedule,+g: R.Group,env: G.Env,v: S.Value) -> S.Value:
  S.stage(lazy(m),v,+step => S.bind(S.second(step),+j => S.bind(S.first(S.first(step)),+a =>
    S.bind(S.second(S.first(step)),+r => go(m,t,g,scope(g,step,r,j,a,env),r,j,a)))))

def link(m: F.Mode,g: R.Group,i: S.Value,v: S.Value) -> S.Value:
  S.stage(lazy(m),v,+x => S.bind(S.second(x),+r => pair(x,next(g,r,i))))

def push(+m: F.Mode,t: S.Schedule,+g: R.Group,env: G.Env,i: S.Value,v: S.Value) -> S.Value:
  advance(m,t,g,env,link(m,g,i,v))

def sum_of(+p: S.Policy,a: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => pair(S.calculate(S.Plus{},False{},p,a,S.first(x)),r)))

def owner(+m: F.Mode,s: S.Schedule,+env: G.Env,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  +k = S.widen32(column(r,4n,i,10n))
  S.choose(plain(r,i),sum_of(F.policy(m),a,part(r,k,ask(m,s,G.Bind{BND.at(62n),k,G.Bind{BND.at(61n),r,env}},r,k))),pair(a,r))

# A record keeps its borrowed node and reads the field type a second time
# from the owner that the child returned.
def retake(+m: F.Mode,+v: S.Value,child: S.Value) -> S.Value:
  match m:
    case F.Model{}:
      S.chain(child,+x => S.bind(S.second(x),+r =>
        pair(S.calculate(S.Minus{},False{},F.policy(m),S.first(x),column(r,5n,S.widen32(column(r,4n,v,10n)),7n)),r)))
    case F.Source{_,_,_}:
      S.chain(child,+x => S.bind(S.second(x),+r => S.chain(pair(column(r,5n,S.widen32(column(r,4n,v,10n)),7n),r),
        +y => S.bind(S.second(y),+q => pair(S.calculate(S.Minus{},False{},F.policy(m),S.first(x),S.first(y)),q)))))

def record(+m: F.Mode,s: S.Schedule,env: G.Env,+r: S.Value,+v: S.Value,+a: S.Value) -> S.Value:
  S.choose(plain(r,v),sum_of(F.policy(m),a,retake(m,v,ask(m,s,G.Bind{BND.at(149n),v,env},r,S.widen32(column(r,4n,v,10n))))),pair(a,r))

def items(+m: F.Mode,s: S.Schedule,env: G.Env,+r: S.Value,+v: S.Value,+a: S.Value) -> S.Value:
  +k = S.widen32(v)
  S.choose(refers(column(r,5n,k,0n),column(r,5n,k,10n)),pair(S.calculate(S.Plus{},False{},F.policy(m),a,S.word(8n)),r),
    sum_of(F.policy(m),a,ask(m,s,G.Bind{BND.at(157n),v,env},r,k)))

def payloads(+a: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+n =>
    S.bind(S.choose(S.binary(S.SignedGt{},S.Exact{},n,a),n,a),+m => pair(m,r)))))

def turn(+m: F.Mode,s: S.Schedule,t: S.Schedule,g: R.Group,+env: G.Env,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  match g:
    case R.Owner{}:
      +i = S.widen32(j)
      push(m,t,R.Owner{},env,i,pass(owner(m,s,env,r,i,a)))
    case R.Record{}:
      advance(m,t,R.Record{},env,S.bind(S.bind(S.widen32(j),+at => S.second(pair(S.apply(~S.index,S.member(r,4n),at),at))),
        +v => link(m,R.Record{},v,pass(record(m,s,env,r,v,a)))))
    case R.Items{}:
      push(m,t,R.Items{},env,j,S.bind(column(r,4n,j,10n),+v => pass(items(m,s,env,r,v,a))))
    case R.Payloads{}:
      +i = S.widen32(j)
      push(m,t,R.Payloads{},env,i,payloads(a,ask(m,s,env,r,S.widen32(column(r,4n,i,10n)))))

def steps(+m: F.Mode,s: S.Schedule,t: S.Schedule,+g: R.Group,+env: G.Env,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  S.choose(test(g,j),turn(m,s,t,g,env,r,j,a),pair(a,r))

def source(+c: U.Mode,+n: Nat,+l: Nat,+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env) ->
  {G.execute(F.expand(c,n,l,S.Visit{s,t},g),env,U.policy(c)) ==
   steps(F.Source{c,n,l},s,t,g,env,G.lookup(env,BND.at(0n)),G.lookup(env,F.cursor(g)),G.lookup(env,F.size(g))) : S.Value}:
  match c g:
    case U.Checked{} R.Owner{}: {==}
    case U.Plain{S.Exact{}} R.Owner{}: {==}
    case U.Plain{S.Modulo{_}} R.Owner{}: {==}
    case U.Checked{} R.Record{}: {==}
    case U.Plain{S.Exact{}} R.Record{}: {==}
    case U.Plain{S.Modulo{_}} R.Record{}: {==}
    case U.Checked{} R.Items{}: {==}
    case U.Plain{S.Exact{}} R.Items{}: {==}
    case U.Plain{S.Modulo{_}} R.Items{}: {==}
    case U.Checked{} R.Payloads{}: {==}
    case U.Plain{S.Exact{}} R.Payloads{}: {==}
    case U.Plain{S.Modulo{_}} R.Payloads{}: {==}

def model(+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,+a: Nat) ->
  {BND.frame_query(S.Visit{s,t},tag(g),receiver(xs,ys),S.word(j),S.word(a)) ==
   steps(F.Model{},s,t,g,env,receiver(xs,ys),S.word(j),S.word(a)) : S.Value}:
  match g:
    case R.Owner{}: {==}
    case R.Record{}: {==}
    case R.Items{}: {==}
    case R.Payloads{}: {==}

# The same steps once the cursor is known to be a row of the node table.
def used(ok: Bool,row: List<&2,Nat>) -> S.Value:
  eq(S.binary(S.BitAnd{64n},S.Exact{},S.within(ok,S.word(S.cell(row,1n))),S.power(19n)),0n)

def key(ok: Bool,row: List<&2,Nat>) -> S.Value:
  S.widen32(S.within(ok,S.word(S.cell(row,10n))))

def owned_by(r: S.Value,k: S.Value,env: G.Env) -> G.Env:
  G.Bind{BND.at(62n),k,G.Bind{BND.at(61n),r,env}}

def borrow(+i: S.Value,ok: Bool,row: List<&2,Nat>) -> S.Value:
  S.bind(i,+at => S.second(pair(S.within(ok,S.Good{S.Row{row}}),at)))

def taken(+m: F.Mode,s: S.Schedule,env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+v: S.Value) -> S.Value:
  link(m,R.Record{},v,pass(record(m,s,env,receiver(xs,ys),v,S.word(a))))

def placed(+m: F.Mode,s: S.Schedule,t: S.Schedule,g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+a: Nat,+ok: Bool) -> S.Value:
  match g:
    case R.Owner{}:
      +r = receiver(xs,ys)
      +k = key(ok,S.row_at(xs,i))
      push(m,t,R.Owner{},env,S.word(i),pass(S.choose(used(ok,S.row_at(xs,i)),
        plus(F.policy(m),a,part(r,k,call(m,s,owned_by(r,k,env),xs,ys,k))),pair(S.word(a),r))))
    case R.Record{}:
      advance(m,t,R.Record{},env,S.bind(borrow(S.word(i),ok,S.row_at(xs,i)),+v => taken(m,s,env,xs,ys,a,v)))
    case R.Items{}:
      push(m,t,R.Items{},env,S.word(i),S.bind(S.within(ok,S.word(S.cell(S.row_at(xs,i),10n))),
        +v => pass(items(m,s,env,receiver(xs,ys),v,S.word(a)))))
    case R.Payloads{}:
      push(m,t,R.Payloads{},env,S.word(i),payloads(S.word(a),call(m,s,env,xs,ys,key(ok,S.row_at(xs,i)))))

def seated(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+a: Nat) ->
  {turn(m,s,t,g,env,receiver(xs,ys),S.word(j),S.word(a)) ==
   placed(m,s,t,g,env,xs,ys,index(g,j),a,Nat.is_lt(index(g,j),S.rows(xs))) : S.Value}:
  match g:
    case R.Owner{}: {==}
    case R.Record{}: {==}
    case R.Items{}: {==}
    case R.Payloads{}: {==}

def onward(+m: F.Mode,t: S.Schedule,g: R.Group,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: C.Reply) -> C.Reply:
  Q.onward(r,row,+ys => +j => +a => R.run(t,F.way(m),g,xs,ys,j,a))

# The rule's size after one visit, given the reply for the field's type.
def size(+p: S.Policy,+g: R.Group,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+a: Nat,r: C.Reply) -> C.Reply:
  Bool.pick(C.Reply,R.active(g,row),R.combine(p,g,ys,D.wide(row,10n),a,r),C.Width{a,ys})

def change(+m: F.Mode,+g: R.Group,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+a: Nat) -> C.Reply:
  +row = S.row_at(xs,i)
  onward(m,t,g,xs,row,size(F.policy(m),g,ys,row,a,answer(m,s,xs,ys,D.wide(row,10n))))

def successor(+g: R.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {next(g,receiver(xs,ys),S.word(i)) == S.word(follow(g,S.cell(S.row_at(xs,i),6n))) : S.Value}:
  match g:
    case R.Owner{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}
    case R.Record{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}
    case R.Items{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,i),6n)))) == S.widen32(S.word(S.cell(S.row_at(xs,i),6n))) : S.Value}
      {==}
    case R.Payloads{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.within(_,S.word(S.cell(S.row_at(xs,i),6n))) == S.word(S.cell(S.row_at(xs,i),6n)) : S.Value}
      {==}

def resume(+m: F.Mode,+g: R.Group,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +a: Nat,+env: G.Env,+step: S.Value,fit: Fit(m,xs,ys),more: Walk(m,t,xs)) ->
  {walk(m,t,g,scope(g,step,receiver(xs,ys),S.word(follow(g,S.cell(row,6n))),S.word(a),env),xs,ys,follow(g,S.cell(row,6n)),a) ==
   C.value(xs,onward(m,t,g,xs,row,C.Width{a,ys})) : S.Value}:
  match g:
    case R.Owner{}: more(R.Owner{},ys,S.cell(row,6n),a,scope(R.Owner{},step,receiver(xs,ys),S.word(S.cell(row,6n)),S.word(a),env),fit,{==},{==},{==})
    case R.Record{}: more(R.Record{},ys,S.cell(row,6n),a,scope(R.Record{},step,receiver(xs,ys),S.word(S.cell(row,6n)),S.word(a),env),fit,{==},{==},{==})
    case R.Items{}: more(R.Items{},ys,D.wide(row,6n),a,scope(R.Items{},step,receiver(xs,ys),S.word(D.wide(row,6n)),S.word(a),env),fit,{==},{==},{==})
    case R.Payloads{}: more(R.Payloads{},ys,S.cell(row,6n),a,scope(R.Payloads{},step,receiver(xs,ys),S.word(S.cell(row,6n)),S.word(a),env),fit,{==},{==},{==})

def linked(+m: F.Mode,+g: R.Group,+i: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat) ->
  {link(m,g,S.word(i),C.value(xs,C.Width{a,ys})) == pair(C.value(xs,C.Width{a,ys}),next(g,receiver(xs,ys),S.word(i))) : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{_,_,_}: {==}

def step(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,a: Nat,j: Nat) -> S.Value:
  pair(C.value(xs,C.Width{a,ys}),S.word(j))

def advanced(+m: F.Mode,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+j: Nat) ->
  {advance(m,t,g,env,step(xs,ys,a,j)) == walk(m,t,g,scope(g,step(xs,ys,a,j),receiver(xs,ys),S.word(j),S.word(a),env),xs,ys,j,a) : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{_,_,_}: {==}

def failed(+m: F.Mode,+t: S.Schedule,+g: R.Group,+env: G.Env,+i: S.Value) -> {push(m,t,g,env,i,S.Fault{}) == S.Fault{} : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{_,_,_}: {==}

def unmoved(+m: F.Mode,+t: S.Schedule,+g: R.Group,+env: G.Env) -> {advance(m,t,g,env,S.Fault{}) == S.Fault{} : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{_,_,_}: {==}

def forward(+m: F.Mode,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,
            inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},fit: Fit(m,xs,zs),held: H.Kept(S.rows(zs),r),more: Walk(m,t,xs)) ->
  {push(m,t,g,env,S.word(i),C.value(xs,r)) == C.value(xs,onward(m,t,g,xs,S.row_at(xs,i),r)) : S.Value}:
  match r:
    case C.Failed{}: failed(m,t,g,env,S.word(i))
    case C.Width{+a,+ys}:
      +row = S.row_at(xs,i)
      +j = follow(g,S.cell(row,6n))
      +v = C.value(xs,C.Width{a,ys})
      +want = C.value(xs,onward(m,t,g,xs,row,C.Width{a,ys}))
      %Equal.sym(S.Value,link(m,g,S.word(i),v),pair(v,next(g,receiver(xs,ys),S.word(i))),linked(m,g,i,xs,ys,a)) :
        {advance(m,t,g,env,_) == want : S.Value}
      %Equal.sym(S.Value,next(g,receiver(xs,ys),S.word(i)),S.word(j),successor(g,xs,ys,i,inside)) :
        {advance(m,t,g,env,pair(v,_)) == want : S.Value}
      %Equal.sym(S.Value,advance(m,t,g,env,step(xs,ys,a,j)),
          walk(m,t,g,scope(g,step(xs,ys,a,j),receiver(xs,ys),S.word(j),S.word(a),env),xs,ys,j,a),advanced(m,t,g,env,xs,ys,a,j)) :
        {_ == want : S.Value}
      resume(m,g,t,xs,ys,row,a,env,step(xs,ys,a,j),moved(m,xs,zs,ys,held,fit),more)

def owned(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+a: Nat,+r: C.Reply) ->
  {pass(S.choose(S.bit(D.active(row)),plus(p,a,part(receiver(xs,ys),S.word(D.wide(row,10n)),C.value(xs,r))),pair(S.word(a),receiver(xs,ys)))) ==
   C.value(xs,size(p,R.Owner{},ys,row,a,r)) : S.Value}:
  +k = D.wide(row,10n)
  +old : C.Reply = C.Width{a,ys}
  +new = R.component(ys,k,r)
  +out = size(p,R.Owner{},ys,row,a,r)
  +want = C.value(xs,out)
  %Equal.sym(S.Value,part(receiver(xs,ys),S.word(k),C.value(xs,r)),C.value(xs,new),component(xs,ys,k,r)) :
    {pass(S.choose(S.bit(D.active(row)),plus(p,a,_),C.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,plus(p,a,C.value(xs,new)),C.value(xs,R.add(p,a,new)),added(p,xs,a,new)) :
    {pass(S.choose(S.bit(D.active(row)),_,C.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(D.active(row)),C.value(xs,R.add(p,a,new)),C.value(xs,old)),want,
    pick(xs,D.active(row),R.add(p,a,new),old)) : {pass(_) == want : S.Value}
  passed(xs,out)

def doubled(+p: S.Policy,+n: Nat,+v: S.Value,+r: S.Atom) ->
  {S.chain(pair(v,S.Good{r}),+y => S.bind(S.second(y),+q => pair(S.calculate(S.Minus{},False{},p,S.word(n),S.first(y)),q))) ==
   pair(S.calculate(S.Minus{},False{},p,S.word(n),v),S.Good{r}) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: {==}

# A record's node is read again after the call, in either way of binding
# the pair of the two sizes.
def reread(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat) ->
  {retake(m,S.word(i),C.value(xs,C.Width{n,ys})) ==
   pair(S.calculate(S.Minus{},False{},F.policy(m),S.word(n),column(receiver(xs,ys),5n,S.widen32(column(receiver(xs,ys),4n,S.word(i),10n)),7n)),receiver(xs,ys)) : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{+c,_,_}:
      doubled(U.policy(c),n,column(receiver(xs,ys),5n,S.widen32(column(receiver(xs,ys),4n,S.word(i),10n)),7n),D.record(xs,ys))

def lost(+m: F.Mode,+v: S.Value) -> {retake(m,v,S.Fault{}) == S.Fault{} : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{_,_,_}: {==}

def retaken(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {retake(m,S.word(i),C.value(xs,r)) == minus(F.policy(m),D.wide(S.row_at(xs,i),10n),C.value(xs,r)) : S.Value}:
  match r:
    case C.Failed{}: lost(m,S.word(i))
    case C.Width{+n,+ys}:
      +row = S.row_at(xs,i)
      +o = receiver(xs,ys)
      +want = minus(F.policy(m),D.wide(row,10n),C.value(xs,C.Width{n,ys}))
      %Equal.sym(S.Value,retake(m,S.word(i),C.value(xs,C.Width{n,ys})),
          pair(S.calculate(S.Minus{},False{},F.policy(m),S.word(n),column(o,5n,S.widen32(column(o,4n,S.word(i),10n)),7n)),o),reread(m,xs,ys,n,i)) :
        {_ == want : S.Value}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {pair(S.calculate(S.Minus{},False{},F.policy(m),S.word(n),column(o,5n,S.widen32(S.within(_,S.word(S.cell(row,10n)))),7n)),o) == want : S.Value}
      {==}

def recorded(+m: F.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat,+r: C.Reply,
             inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {pass(S.choose(S.bit(D.active(S.row_at(xs,i))),plus(F.policy(m),a,retake(m,S.word(i),C.value(xs,r))),pair(S.word(a),receiver(xs,ys)))) ==
   C.value(xs,size(F.policy(m),R.Record{},ys,S.row_at(xs,i),a,r)) : S.Value}:
  +row = S.row_at(xs,i)
  +k = D.wide(row,10n)
  +v = C.value(xs,r)
  +old : C.Reply = C.Width{a,ys}
  +new = R.exchange(F.policy(m),k,a,r)
  +out = size(F.policy(m),R.Record{},ys,row,a,r)
  +want = C.value(xs,out)
  %Equal.sym(S.Value,retake(m,S.word(i),v),minus(F.policy(m),k,v),retaken(m,xs,i,r,inside)) :
    {pass(S.choose(S.bit(D.active(row)),plus(F.policy(m),a,_),C.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,plus(F.policy(m),a,minus(F.policy(m),k,v)),C.value(xs,new),exchange(F.policy(m),xs,k,a,r)) :
    {pass(S.choose(S.bit(D.active(row)),_,C.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(D.active(row)),C.value(xs,new),C.value(xs,old)),want,
    pick(xs,D.active(row),new,old)) : {pass(_) == want : S.Value}
  passed(xs,out)

def itemised(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+a: Nat,+r: C.Reply) ->
  {pass(S.choose(refers(column(receiver(xs,ys),5n,S.word(k),0n),column(receiver(xs,ys),5n,S.word(k),10n)),
     pair(S.calculate(S.Plus{},False{},p,S.word(a),S.word(8n)),receiver(xs,ys)),plus(p,a,C.value(xs,r)))) == C.value(xs,R.item(p,ys,k,a,r)) : S.Value}:
  +out = R.item(p,ys,k,a,r)
  %Equal.sym(S.Value,S.choose(refers(column(receiver(xs,ys),5n,S.word(k),0n),column(receiver(xs,ys),5n,S.word(k),10n)),
     pair(S.calculate(S.Plus{},False{},p,S.word(a),S.word(8n)),receiver(xs,ys)),plus(p,a,C.value(xs,r))),C.value(xs,out),item(p,xs,ys,k,a,r)) :
    {pass(_) == C.value(xs,out) : S.Value}
  passed(xs,out)

# The borrowed node is read once more after each call, so expose the test
# of its index before using the bound.
def opened(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat,+ok: Bool) -> S.Value:
  +row = S.row_at(xs,i)
  link(m,R.Record{},S.word(i),pass(S.choose(used(ok,row),
    plus(F.policy(m),a,retake(m,S.word(i),call(m,s,G.Bind{BND.at(149n),S.word(i),env},xs,ys,key(ok,row)))),pair(S.word(a),receiver(xs,ys)))))

def open(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat) ->
  {taken(m,s,env,xs,ys,a,S.word(i)) == opened(m,s,env,xs,ys,i,a,Nat.is_lt(i,S.rows(xs))) : S.Value}:
  {==}

def kept(+m: F.Mode,+g: R.Group,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+a: Nat) ->
  H.Kept(S.rows(ys),size(F.policy(m),g,ys,row,a,answer(m,s,xs,ys,D.wide(row,10n)))):
  H.field(F.policy(m),S.rows(ys),g,ys,row,a,answer(m,s,xs,ys,D.wide(row,10n)),{==},
    H.frame(s,F.way(m),R.Owner{},xs,ys,D.At{D.wide(row,10n)},0n))

def entered(+m: F.Mode,+g: R.Group,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: Nat,+inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},+fit: Fit(m,xs,ys),ih: Call(m,s,xs),more: Walk(m,t,xs)) ->
  {placed(m,s,t,g,env,xs,ys,i,a,True{}) == C.value(xs,change(m,g,s,t,xs,ys,i,a)) : S.Value}:
  match g:
    case R.Owner{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +o = receiver(xs,ys)
      +r = answer(m,s,xs,ys,k)
      +out = size(F.policy(m),R.Owner{},ys,row,a,r)
      +want = C.value(xs,change(m,R.Owner{},s,t,xs,ys,i,a))
      +scope = owned_by(o,S.word(k),env)
      %Equal.sym(S.Value,call(m,s,scope,xs,ys,S.word(k)),C.value(xs,r),ih(ys,k,scope,fit)) :
        {push(m,t,R.Owner{},env,S.word(i),pass(S.choose(S.bit(D.active(row)),plus(F.policy(m),a,part(o,S.word(k),_)),pair(S.word(a),o)))) == want : S.Value}
      %Equal.sym(S.Value,pass(S.choose(S.bit(D.active(row)),plus(F.policy(m),a,part(o,S.word(k),C.value(xs,r))),pair(S.word(a),o))),C.value(xs,out),owned(F.policy(m),xs,ys,row,a,r)) :
        {push(m,t,R.Owner{},env,S.word(i),_) == want : S.Value}
      forward(m,t,R.Owner{},env,xs,ys,i,out,inside,fit,kept(m,R.Owner{},s,xs,ys,row,a),more)
    case R.Record{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +o = receiver(xs,ys)
      +r = answer(m,s,xs,ys,k)
      +out = size(F.policy(m),R.Record{},ys,row,a,r)
      +want = C.value(xs,change(m,R.Record{},s,t,xs,ys,i,a))
      +scope : G.Env = G.Bind{BND.at(149n),S.word(i),env}
      %Equal.sym(S.Value,taken(m,s,env,xs,ys,a,S.word(i)),opened(m,s,env,xs,ys,i,a,Nat.is_lt(i,S.rows(xs))),open(m,s,env,xs,ys,i,a)) :
        {advance(m,t,R.Record{},env,_) == want : S.Value}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {advance(m,t,R.Record{},env,opened(m,s,env,xs,ys,i,a,_)) == want : S.Value}
      %Equal.sym(S.Value,call(m,s,scope,xs,ys,S.word(k)),C.value(xs,r),ih(ys,k,scope,fit)) :
        {push(m,t,R.Record{},env,S.word(i),pass(S.choose(S.bit(D.active(row)),plus(F.policy(m),a,retake(m,S.word(i),_)),pair(S.word(a),o)))) == want : S.Value}
      %Equal.sym(S.Value,pass(S.choose(S.bit(D.active(row)),plus(F.policy(m),a,retake(m,S.word(i),C.value(xs,r))),pair(S.word(a),o))),C.value(xs,out),recorded(m,xs,ys,i,a,r,inside)) :
        {push(m,t,R.Record{},env,S.word(i),_) == want : S.Value}
      forward(m,t,R.Record{},env,xs,ys,i,out,inside,fit,kept(m,R.Record{},s,xs,ys,row,a),more)
    case R.Items{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +o = receiver(xs,ys)
      +r = answer(m,s,xs,ys,k)
      +out = R.item(F.policy(m),ys,k,a,r)
      +want = C.value(xs,change(m,R.Items{},s,t,xs,ys,i,a))
      +scope : G.Env = G.Bind{BND.at(157n),S.word(S.cell(row,10n)),env}
      +two = pair(S.calculate(S.Plus{},False{},F.policy(m),S.word(a),S.word(8n)),o)
      +test = refers(column(o,5n,S.word(k),0n),column(o,5n,S.word(k),10n))
      %Equal.sym(S.Value,call(m,s,scope,xs,ys,S.word(k)),C.value(xs,r),ih(ys,k,scope,fit)) :
        {push(m,t,R.Items{},env,S.word(i),pass(S.choose(test,two,plus(F.policy(m),a,_)))) == want : S.Value}
      %Equal.sym(S.Value,pass(S.choose(test,two,plus(F.policy(m),a,C.value(xs,r)))),C.value(xs,out),itemised(F.policy(m),xs,ys,k,a,r)) :
        {push(m,t,R.Items{},env,S.word(i),_) == want : S.Value}
      forward(m,t,R.Items{},env,xs,ys,i,out,inside,fit,kept(m,R.Items{},s,xs,ys,row,a),more)
    case R.Payloads{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +r = answer(m,s,xs,ys,k)
      +out = R.largest(a,r)
      +want = C.value(xs,change(m,R.Payloads{},s,t,xs,ys,i,a))
      %Equal.sym(S.Value,call(m,s,env,xs,ys,S.word(k)),C.value(xs,r),ih(ys,k,env,fit)) :
        {push(m,t,R.Payloads{},env,S.word(i),payloads(S.word(a),_)) == want : S.Value}
      %Equal.sym(S.Value,payloads(S.word(a),C.value(xs,r)),C.value(xs,out),largest(xs,a,r)) :
        {push(m,t,R.Payloads{},env,S.word(i),_) == want : S.Value}
      forward(m,t,R.Payloads{},env,xs,ys,i,out,inside,fit,kept(m,R.Payloads{},s,xs,ys,row,a),more)

# A call without a type does not happen.
def unasked(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {L.valid(s,True{}) == True{} : Bool}) ->
  {BND.frame_query(s,0n,receiver(xs,ys),S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match s:
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
    case S.Query{S.Visit{a,b}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Query{S.Query{f}}: {==}
    case S.Visit{a,b}: L.absurd({BND.frame_query(S.Visit{a,b},0n,receiver(xs,ys),S.Fault{},S.Fault{}) == S.Fault{} : S.Value},L.impossible(ok))

def invalid(+m: F.Mode,+s: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {L.valid(s,True{}) == True{} : Bool}) ->
  {call(m,s,env,xs,ys,S.Fault{}) == S.Fault{} : S.Value}:
  match m:
    case F.Model{}: unasked(s,xs,ys,ok)
    case F.Source{_,_,_}: {==}

def outside(+m: F.Mode,+g: R.Group,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: Nat,valid: {L.valid(s,True{}) == True{} : Bool}) ->
  {placed(m,s,t,g,env,xs,ys,i,a,False{}) == S.Fault{} : S.Value}:
  match g:
    case R.Owner{}: failed(m,t,R.Owner{},env,S.word(i))
    case R.Record{}: unmoved(m,t,R.Record{},env)
    case R.Items{}: failed(m,t,R.Items{},env,S.word(i))
    case R.Payloads{}:
      %Equal.sym(S.Value,call(m,s,env,xs,ys,S.Fault{}),S.Fault{},invalid(m,s,env,xs,ys,valid)) :
        {push(m,t,R.Payloads{},env,S.word(i),payloads(S.word(a),_)) == S.Fault{} : S.Value}
      failed(m,t,R.Payloads{},env,S.word(i))

def checked(+m: F.Mode,+g: R.Group,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: Nat,+ok: Bool,inside: {Nat.is_lt(i,S.rows(xs)) == ok : Bool},
            valid: {L.valid(s,True{}) == True{} : Bool},fit: Fit(m,xs,ys),ih: Call(m,s,xs),more: Walk(m,t,xs)) ->
  {placed(m,s,t,g,env,xs,ys,i,a,ok) == C.value(xs,Bool.pick(C.Reply,ok,change(m,g,s,t,xs,ys,i,a),C.Failed{})) : S.Value}:
  match ok:
    case True{}: entered(m,g,s,t,env,xs,ys,i,a,inside,fit,ih,more)
    case False{}: outside(m,g,s,t,env,xs,ys,i,a,valid)

def agreed(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+a: Nat,valid: {L.valid(s,True{}) == True{} : Bool},fit: Fit(m,xs,ys),ih: Call(m,s,xs),more: Walk(m,t,xs)) ->
  {steps(m,s,t,g,env,receiver(xs,ys),S.word(j),S.word(a)) == C.value(xs,reply(m,S.Visit{s,t},g,xs,ys,j,a)) : S.Value}:
  +i = index(g,j)
  +ok = Nat.is_lt(i,S.rows(xs))
  +old : C.Reply = C.Width{a,ys}
  +new = Bool.pick(C.Reply,ok,change(m,g,s,t,xs,ys,i,a),C.Failed{})
  +v = turn(m,s,t,g,env,receiver(xs,ys),S.word(j),S.word(a))
  +w = placed(m,s,t,g,env,xs,ys,i,a,ok)
  +want = C.value(xs,reply(m,S.Visit{s,t},g,xs,ys,j,a))
  %Equal.sym(S.Value,test(g,S.word(j)),S.bit(D.nonnegative(i)),gate(g,j)) :
    {S.choose(_,v,C.value(xs,old)) == want : S.Value}
  %Equal.sym(S.Value,v,w,seated(m,s,t,g,env,xs,ys,j,a)) : {S.choose(S.bit(D.nonnegative(i)),_,C.value(xs,old)) == want : S.Value}
  %Equal.sym(S.Value,w,C.value(xs,new),checked(m,g,s,t,env,xs,ys,i,a,ok,{==},valid,fit,ih,more)) :
    {S.choose(S.bit(D.nonnegative(i)),_,C.value(xs,old)) == want : S.Value}
  pick(xs,D.nonnegative(i),new,old)

# The source reads its three locals from the environment.
def unfold(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+g: R.Group,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+a: Nat,
           r: {G.lookup(env,BND.at(0n)) == receiver(xs,ys) : S.Value},c: {G.lookup(env,F.cursor(g)) == S.word(j) : S.Value},
           n: {G.lookup(env,F.size(g)) == S.word(a) : S.Value}) ->
  {walk(m,S.Visit{s,t},g,env,xs,ys,j,a) == steps(m,s,t,g,env,receiver(xs,ys),S.word(j),S.word(a)) : S.Value}:
  match m:
    case F.Model{}: model(s,t,g,env,xs,ys,j,a)
    case F.Source{+q,+y,+l}:
      +from = G.execute(F.expand(q,y,l,S.Visit{s,t},g),env,U.policy(q))
      +mode : F.Mode = F.Source{q,y,l}
      %r : {from == steps(mode,s,t,g,env,_,S.word(j),S.word(a)) : S.Value}
      %c : {from == steps(mode,s,t,g,env,G.lookup(env,BND.at(0n)),_,S.word(a)) : S.Value}
      %n : {from == steps(mode,s,t,g,env,G.lookup(env,BND.at(0n)),G.lookup(env,F.cursor(g)),_) : S.Value}
      source(q,y,l,s,t,g,env)

def simulate(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,
             valid: {L.valid(s,True{}) == True{} : Bool},ih: Call(m,s,xs),more: Walk(m,t,xs)) ->
  Walk(m,S.Visit{s,t},xs):
  +g => +ys => +j => +a => +env => fit => +r => +c => +n =>
    Equal.trans(S.Value,walk(m,S.Visit{s,t},g,env,xs,ys,j,a),steps(m,s,t,g,env,receiver(xs,ys),S.word(j),S.word(a)),
      C.value(xs,reply(m,S.Visit{s,t},g,xs,ys,j,a)),unfold(m,s,t,g,env,xs,ys,j,a,r,c,n),
      agreed(m,s,t,g,env,xs,ys,j,a,valid,fit,ih,more))
