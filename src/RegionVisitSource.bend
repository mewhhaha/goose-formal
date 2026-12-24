import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./LinkedGuard.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as H
import ./RegionGraphRows.bend as L
import ./RegionRows.bend as F
import ./RegionRule.bend as R
import ./RegionVisit.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as P
import ./SizeTotal.bend as U

def input(r: S.Value,key: S.Value,env: G.Env) -> G.Env:
  G.Bind{N.region_slot(1n),key,G.Bind{N.region_slot(0n),r,env}}

def cursor(g: V.Group) -> Nat:
  match g:
    case V.Structs{}: N.region_slot(43n)
    case V.Tuples{}: N.region_slot(46n)
    case V.Enums{}: N.region_slot(49n)

def loop(g: V.Group,n: Nat,links: Nat,sub: G.Expr) -> G.Expr:
  match g:
    case V.Structs{}: G.fold(n,N.region_slot(0n),N.region_slot(43n),N.region_slot(2n),N.region_slot(44n),N.region_structs_gate(),G.plug(N.region_structs_step(),links,sub))
    case V.Tuples{}: G.fold(n,N.region_slot(0n),N.region_slot(46n),N.region_slot(2n),N.region_slot(47n),N.region_tuples_gate(),G.plug(N.region_tuples_step(),links,sub))
    case V.Enums{}: G.fold(n,N.region_slot(0n),N.region_slot(49n),N.region_slot(2n),N.region_slot(50n),N.region_enums_gate(),G.plug(N.region_enums_step(),links,sub))

def Need(check: Bool,s: S.Schedule,m: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {Bool.pick(Bool,check,H.valid(s,m,xs,ys,at),True{}) == True{} : Bool}

def Call(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env ->
  @count: {S.rows(ys) == total : Nat} -> @ok: Need(check,s,1n,xs,ys,D.At{i}) ->
  {G.execute(code,input(V.receiver(xs,ys),S.word(i),env),p) ==
   C.value(xs,R.run(s,p,1n,xs,ys,D.At{i},0n)) : S.Value}

def Walk(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+a: Nat -> @+env: G.Env ->
  @r: {G.lookup(env,N.region_slot(0n)) == V.receiver(xs,ys) : S.Value} ->
  @i: {G.lookup(env,cursor(g)) == S.word(j) : S.Value} -> @v: {G.lookup(env,N.region_slot(2n)) == S.word(a) : S.Value} ->
  @count: {S.rows(ys) == total : Nat} -> @ok: Need(check,s,V.tag(g),xs,ys,D.At{V.index(g,j)}) ->
  {G.execute(code,env,p) == C.value(xs,R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},a)) : S.Value}

def advance(+g: V.Group,+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{N.region_slot(0n),S.second(S.first(t)),G.Bind{N.region_slot(2n),S.first(S.first(t)),
    G.Bind{cursor(g),S.second(t),G.Bind{1n+cursor(g),t,env}}}}

def back(g: V.Group,p: S.Policy,rest: G.Expr,env: G.Env,+t: S.Value) -> S.Value:
  S.seq(t,S.seq(S.second(t),S.seq(S.first(S.first(t)),
    S.seq(S.second(S.first(t)),G.execute(rest,advance(g,t,env),p)))))

def next(g: V.Group,r: S.Value,i: S.Value) -> S.Value:
  match g:
    case V.Tuples{}: S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(6n))))
    case _: S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(6n)))

def push(+g: V.Group,p: S.Policy,rest: G.Expr,env: G.Env,i: S.Value,v: S.Value) -> S.Value:
  state = S.bind(v,+t => S.bind(S.second(t),+r => S.apply(~S.pair,t,next(g,r,i))))
  back(g,p,rest,env,state)

def combined(g: V.Group,p: S.Policy,+a: S.Value,+v: S.Value) -> S.Value:
  match g:
    case V.Enums{}:
      +w = S.first(v)
      +r = S.second(v)
      S.seq(v,S.seq(r,S.seq(w,S.apply(~S.pair,S.choose(S.binary(S.SignedGt{},S.Exact{},w,a),w,a),r))))
    case _:
      +w = S.first(v)
      +r = S.second(v)
      S.seq(v,S.seq(r,S.apply(~S.pair,S.calculate(S.Plus{},False{},p,a,w),r)))

def select(g: V.Group,flags: S.Value,yes: S.Value,no: S.Value) -> S.Value:
  match g:
    case V.Structs{}:
      S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n)),yes,no)
    case _: yes

def narrow(g: V.Group,j: S.Value) -> S.Value:
  match g:
    case V.Tuples{}: j
    case _: S.widen32(j)

def test(g: V.Group,j: S.Value) -> S.Value:
  match g:
    case V.Tuples{}: S.binary(S.SignedGe{},S.Exact{},j,S.word(0n))
    case _: S.binary(S.SignedGe32{},S.Exact{},j,S.word(0n))

def turn(+g: V.Group,+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,
         +r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  +i = narrow(g,j)
  +table = S.member(r,4n)
  +key = S.widen32(S.apply(~S.column,table,S.apply(~S.pair,i,S.word(10n))))
  flags = S.apply(~S.column,table,S.apply(~S.pair,i,S.word(1n)))
  answer = S.seq(r,S.seq(key,G.execute(child,input(r,key,env),p)))
  +old = S.apply(~S.pair,a,r)
  change = select(g,flags,combined(g,p,a,answer),old)
  S.choose(test(g,j),push(g,p,rest,env,i,change),old)

def gate(g: V.Group) -> G.Expr:
  match g:
    case V.Structs{}: N.region_structs_gate()
    case V.Tuples{}: N.region_tuples_gate()
    case V.Enums{}: N.region_enums_gate()

def step(g: V.Group,child: G.Expr) -> G.Expr:
  match g:
    case V.Structs{}: G.plug(N.region_structs_step(),0n,child)
    case V.Tuples{}: G.plug(N.region_tuples_step(),0n,child)
    case V.Enums{}: G.plug(N.region_enums_step(),0n,child)

def visit(+g: V.Group,child: G.Expr,rest: G.Expr) -> G.Expr:
  +tmp : Nat = 1n+cursor(g)
  G.If{gate(g),G.Let{tmp,step(g,child),G.Let{cursor(g),G.Second{G.Name{tmp}},
    G.Let{N.region_slot(2n),G.First{G.First{G.Name{tmp}}},G.Let{N.region_slot(0n),G.Second{G.First{G.Name{tmp}}},rest}}}},
    G.Pair{G.Name{N.region_slot(2n)},G.Name{N.region_slot(0n)}}}

def split(+g: V.Group,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env) ->
  {G.execute(visit(g,child,rest),env,p) ==
    turn(g,p,child,rest,env,G.lookup(env,N.region_slot(0n)),G.lookup(env,cursor(g)),G.lookup(env,N.region_slot(2n))) : S.Value}:
  match g p:
    case V.Structs{} S.Exact{}: {==}
    case V.Structs{} S.Modulo{m}: {==}
    case V.Tuples{} S.Exact{}: {==}
    case V.Tuples{} S.Modulo{m}: {==}
    case V.Enums{} S.Exact{}: {==}
    case V.Enums{} S.Modulo{m}: {==}

def adjusted(+g: V.Group,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+a: Nat,+r: C.Reply) ->
  {combined(g,p,S.word(a),C.value(xs,r)) == C.value(xs,R.combine(p,V.tag(g),a,r)) : S.Value}:
  match g p r:
    case _ _ C.Failed{}: {==}
    case V.Structs{} S.Exact{} C.Width{+w,ys}: V.sum(xs,ys,S.safe(S.Plus{},63n,a,w),S.sum(64n,a,w))
    case V.Tuples{} S.Exact{} C.Width{+w,ys}: V.sum(xs,ys,S.safe(S.Plus{},63n,a,w),S.sum(64n,a,w))
    case V.Enums{} _ C.Width{+w,ys}: V.maximum(xs,ys,Cmp.is_gt(Z.compare(w,a)),a,w)
    case V.Structs{} S.Modulo{_} C.Width{_,_}: {==}
    case V.Tuples{} S.Modulo{_} C.Width{_,_}: {==}

def Next(+check: Bool,+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+total: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Unit
    case C.Width{_,+ys}: {S.rows(ys) == total : Nat} & Need(check,s,m,xs,ys,j)

def summed(+check: Bool,+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+total: Nat,
           +ys: List<&2,List<&2,Nat>>,+p: S.Policy,+test: Bool,+w: Nat,ok: {S.rows(ys) == total : Nat} & Need(check,s,m,xs,ys,j)) ->
  Next(check,s,m,xs,j,total,R.add(S.decide(False{},p,test,w),ys)):
  match p test:
    case S.Exact{} False{}: Unit{}
    case S.Exact{} True{}: ok
    case S.Modulo{_} _: ok

def plus(+p: S.Policy,+a: Nat,r: C.Reply,large: Bool) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+w,+ys}:
      Bool.pick(C.Reply,large,C.Width{R.maximum(a,w),ys},R.add(S.calculate(S.Plus{},False{},p,S.word(a),S.word(w)),ys))

def added(+check: Bool,+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+total: Nat,
          +p: S.Policy,+a: Nat,+r: C.Reply,+large: Bool,ok: Next(check,s,m,xs,j,total,r)) ->
  Next(check,s,m,xs,j,total,plus(p,a,r,large)):
  match r large:
    case C.Failed{} _: Unit{}
    case C.Width{_,_} True{}: ok
    case C.Width{+w,ys} False{}: summed(check,s,m,xs,j,total,ys,p,S.safe(S.Plus{},63n,a,w),S.sum(64n,a,w),ok)

def onward(t: S.Schedule,p: S.Policy,g: V.Group,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: C.Reply) -> C.Reply:
  R.onward(r,row,+ys => +j => +a => R.run(t,p,V.tag(g),xs,ys,j,a))

def resume(+check: Bool,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat,
           +rest: G.Expr,+env: G.Env,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+a: Nat,
           ok: Next(check,t,V.tag(g),xs,H.rest(row),total,C.Width{a,ys}),ih: Walk(check,t,rest,p,g,xs,total)) ->
  {back(g,p,rest,env,S.apply(~S.pair,C.value(xs,C.Width{a,ys}),S.word(V.follow(g,S.cell(row,6n))))) ==
   C.value(xs,onward(t,p,g,xs,row,C.Width{a,ys})) : S.Value}:
  match g:
    case V.Structs{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,C.value(xs,C.Width{a,ys}),S.word(S.cell(row,6n)))
      ih(ys,S.cell(row,6n),a,advance(V.Structs{},state,env),{==},{==},{==},count,safe)
    case V.Tuples{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,C.value(xs,C.Width{a,ys}),S.word(D.wide(row,6n)))
      ih(ys,D.wide(row,6n),a,advance(V.Tuples{},state,env),{==},{==},{==},count,safe)
    case V.Enums{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,C.value(xs,C.Width{a,ys}),S.word(S.cell(row,6n)))
      ih(ys,S.cell(row,6n),a,advance(V.Enums{},state,env),{==},{==},{==},count,safe)

def successor(+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {next(g,V.receiver(xs,ys),S.word(i)) == S.word(V.follow(g,S.cell(S.row_at(xs,i),6n))) : S.Value}:
  match g:
    case V.Structs{}: V.successor(V.Structs{},xs,ys,i,inside)
    case V.Tuples{}: V.successor(V.Tuples{},xs,ys,i,inside)
    case V.Enums{}: V.successor(V.Enums{},xs,ys,i,inside)

def forward(+check: Bool,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat,
            +rest: G.Expr,+env: G.Env,+i: Nat,+r: C.Reply,
            inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
            ok: Next(check,t,V.tag(g),xs,H.rest(S.row_at(xs,i)),total,r),ih: Walk(check,t,rest,p,g,xs,total)) ->
  {push(g,p,rest,env,S.word(i),C.value(xs,r)) == C.value(xs,onward(t,p,g,xs,S.row_at(xs,i),r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+a,+ys}:
      +row = S.row_at(xs,i)
      +j = V.follow(g,S.cell(row,6n))
      %Equal.sym(S.Value,next(g,V.receiver(xs,ys),S.word(i)),S.word(j),successor(g,xs,ys,i,inside)) :
        {back(g,p,rest,env,S.apply(~S.pair,C.value(xs,C.Width{a,ys}),_)) == C.value(xs,onward(t,p,g,xs,row,C.Width{a,ys})) : S.Value}
      resume(check,t,p,g,xs,total,rest,env,ys,row,a,ok,ih)

def selected(+g: V.Group,+row: List<&2,Nat>,+yes: S.Value,+no: S.Value) ->
  {V.step(g,row,True{},yes,no) == S.choose(S.bit(R.active(V.tag(g),row)),yes,no) : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def use_child(+g: V.Group,+p: S.Policy,rest: G.Expr,env: G.Env,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
              +i: Nat,+a: Nat,ok: Bool,v: S.Value) -> S.Value:
  push(g,p,rest,env,S.word(i),V.step(g,S.row_at(xs,i),ok,combined(g,p,S.word(a),v),C.value(xs,C.Width{a,ys})))

def submitted(child: G.Expr,p: S.Policy,env: G.Env,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+key: S.Value) -> S.Value:
  S.seq(key,G.execute(child,input(V.receiver(xs,ys),key,env),p))

def run(g: V.Group,+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,a: Nat,+ok: Bool) -> S.Value:
  k = S.widen32(S.within(ok,S.word(S.cell(S.row_at(xs,i),10n))))
  use_child(g,p,rest,env,xs,ys,i,a,ok,submitted(child,p,env,xs,ys,k))

def gate_ok(+g: V.Group,+j: Nat) ->
  {test(g,S.word(j)) == S.bit(D.nonnegative(V.index(g,j))) : S.Value}:
  match g:
    case V.Structs{}: V.gate(V.Structs{},S.Fault{},j,0n)
    case V.Tuples{}: {==}
    case V.Enums{}: V.gate(V.Enums{},S.Fault{},j,0n)

def aligned(+g: V.Group,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+j: Nat,+a: Nat) ->
  {turn(g,p,child,rest,env,V.receiver(xs,ys),S.word(j),S.word(a)) ==
   S.choose(test(g,S.word(j)),run(g,p,child,rest,env,xs,ys,V.index(g,j),a,Nat.is_lt(V.index(g,j),S.rows(xs))),
     C.value(xs,C.Width{a,ys})) : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def child(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  R.run(s,p,1n,xs,ys,H.child(S.row_at(xs,i)),0n)

def updated(+s: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+a: Nat,take: Bool) -> C.Reply:
  Bool.pick(C.Reply,take,R.combine(p,V.tag(g),a,child(s,p,xs,ys,i)),C.Width{a,ys})

def changed(+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat) -> C.Reply:
  onward(t,p,g,xs,S.row_at(xs,i),updated(s,p,g,xs,ys,i,a,R.active(V.tag(g),S.row_at(xs,i))))

def guarded(+check: Bool,+s: S.Schedule,+t: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+take: Bool,positive: {D.nonnegative(i) == True{} : Bool},
            ok: Need(check,S.Visit{s,t},m,xs,ys,D.At{i}),active: {R.active(m,S.row_at(xs,i)) == take : Bool}) ->
  Need(check,t,m,xs,ys,H.rest(S.row_at(xs,i))) &
  {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,1n,xs,ys,H.child(S.row_at(xs,i))),True{}),True{}) == True{} : Bool}:
  match check:
    case False{}:
      match take:
        case True{}: ({==},{==})
        case False{}: ({==},{==})
    case True{}:
      +row = S.row_at(xs,i)
      +l = Bool.pick(Bool,take,H.valid(s,1n,xs,ys,H.child(row)),True{})
      +r = H.valid(t,m,xs,ys,H.rest(row))
      +both = H.linked(s,t,m,xs,ys,i,positive,ok)
      %active : Need(True{},t,m,xs,ys,H.rest(row)) &
        {Bool.pick(Bool,_,H.valid(s,1n,xs,ys,H.child(row)),True{}) == True{} : Bool}
      +yes = R.active(m,row)
      +a = Bool.pick(Bool,yes,H.valid(s,1n,xs,ys,H.child(row)),True{})
      +b = U.right(Nat.is_lt(i,S.rows(xs)),Bool.and(a,r),both)
      (U.right(a,r,b),U.left(a,r,b))

def transfer(+check: Bool,+s: S.Schedule,+t: S.Schedule,+m: Nat,+p: S.Policy,
             +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+j: D.Cursor,+k: Nat,+r: C.Reply,
             count: {S.rows(ys) == total : Nat},ok: Need(check,t,m,xs,ys,j),
             done: {R.run(s,p,1n,xs,ys,D.At{k},0n) == r : C.Reply},held: F.Held(P.Count{},S.rows(ys),r)) ->
  Next(check,t,m,xs,j,total,r):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}:
      %count : Next(check,t,m,xs,j,_,C.Width{w,zs})
      %Equal.sym(Bool,H.valid(t,m,xs,zs,j),H.valid(t,m,xs,ys,j),L.same(t,m,xs,ys,zs,j,w,p,s,k,done)) :
        {S.rows(zs) == S.rows(ys) : Nat} & {Bool.pick(Bool,check,_,True{}) == True{} : Bool}
      (held,ok)

def maintained(+check: Bool,+s: S.Schedule,+t: S.Schedule,+m: Nat,+p: S.Policy,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+j: D.Cursor,+k: Nat,+a: Nat,
               +r: C.Reply,count: {S.rows(ys) == total : Nat},ok: Need(check,t,m,xs,ys,j),
               +done: {R.run(s,p,1n,xs,ys,D.At{k},0n) == r : C.Reply}) ->
  Next(check,t,m,xs,j,total,R.combine(p,m,a,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}:
      +v : C.Reply = C.Width{w,zs}
      held : F.Held(P.Count{},S.rows(ys),v) =
        %done : F.Held(P.Count{},S.rows(ys),_)
        F.frame(s,P.Count{},p,1n,xs,ys,D.At{k},0n,{==})
      added(check,t,m,xs,j,total,p,a,v,Nat.is_eq(m,2n),transfer(check,s,t,m,p,xs,ys,total,j,k,v,count,ok,done,held))

def change(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+total: Nat,+code: G.Expr,+rest: G.Expr,+env: G.Env,
           +i: Nat,+a: Nat,+take: Bool,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},+count: {S.rows(ys) == total : Nat},guard: Need(check,t,V.tag(g),xs,ys,H.rest(S.row_at(xs,i))) &
             {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,1n,xs,ys,H.child(S.row_at(xs,i))),True{}),True{}) == True{} : Bool},
           ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  {push(g,p,rest,env,S.word(i),S.choose(S.bit(take),combined(g,p,S.word(a),
     G.execute(code,input(V.receiver(xs,ys),S.word(D.wide(S.row_at(xs,i),10n)),env),p)),C.value(xs,C.Width{a,ys}))) ==
    C.value(xs,onward(t,p,g,xs,S.row_at(xs,i),updated(s,p,g,xs,ys,i,a,take))) : S.Value}:
  match take:
    case False{}:
      (later,ignored) = guard
      forward(check,t,p,g,xs,total,rest,env,i,C.Width{a,ys},inside,(count,later),more)
    case True{}:
      (later,sub) = guard
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +r = child(s,p,xs,ys,i)
      +v = C.value(xs,r)
      +new = R.combine(p,V.tag(g),a,r)
      +goal = C.value(xs,onward(t,p,g,xs,row,new))
      %Equal.sym(S.Value,G.execute(code,input(V.receiver(xs,ys),S.word(k),env),p),v,ih(ys,k,env,count,sub)) :
        {push(g,p,rest,env,S.word(i),combined(g,p,S.word(a),_)) == goal : S.Value}
      %Equal.sym(S.Value,combined(g,p,S.word(a),v),C.value(xs,new),adjusted(g,p,xs,a,r)) :
        {push(g,p,rest,env,S.word(i),_) == goal : S.Value}
      forward(check,t,p,g,xs,total,rest,env,i,new,inside,
        maintained(check,s,t,V.tag(g),p,xs,ys,total,H.rest(row),k,a,r,count,later,{==}),more)

def failed(+g: V.Group,+p: S.Policy,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+a: Nat) ->
  {use_child(g,p,rest,env,xs,ys,i,a,False{},S.Fault{}) == S.Fault{} : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def checked(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+total: Nat,+code: G.Expr,+rest: G.Expr,+env: G.Env,
            +i: Nat,+a: Nat,+positive: Bool,+inside: Bool,
            sign: {D.nonnegative(i) == positive : Bool},bound: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
            count: {S.rows(ys) == total : Nat},ok: Need(check,S.Visit{s,t},V.tag(g),xs,ys,D.At{i}),
            ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  {S.choose(S.bit(positive),run(g,p,code,rest,env,xs,ys,i,a,inside),C.value(xs,C.Width{a,ys})) ==
   C.value(xs,Bool.pick(C.Reply,positive,Bool.pick(C.Reply,inside,changed(s,t,p,g,xs,ys,i,a),C.Failed{}),C.Width{a,ys})) : S.Value}:
  match positive inside:
    case False{} _: {==}
    case True{} False{}: failed(g,p,rest,env,xs,ys,i,a)
    case True{} True{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +v = G.execute(code,input(V.receiver(xs,ys),S.word(k),env),p)
      +new = combined(g,p,S.word(a),v)
      +old = C.value(xs,C.Width{a,ys})
      +take = R.active(V.tag(g),row)
      %Equal.sym(S.Value,V.step(g,row,True{},new,old),S.choose(S.bit(take),new,old),selected(g,row,new,old)) :
        {push(g,p,rest,env,S.word(i),_) == C.value(xs,changed(s,t,p,g,xs,ys,i,a)) : S.Value}
      change(check,s,t,p,g,xs,ys,total,code,rest,env,i,a,take,bound,count,
        guarded(check,s,t,V.tag(g),xs,ys,i,take,sign,ok,{==}),ih,more)

def simulate(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
             +total: Nat,+code: G.Expr,+rest: G.Expr,ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  Walk(check,S.Visit{s,t},visit(g,code,rest),p,g,xs,total):
  +ys => +j => +a => +env => r => c => v => count => ok =>
    +i = V.index(g,j)
    +owner = V.receiver(xs,ys)
    +old = C.value(xs,C.Width{a,ys})
    +body = run(g,p,code,rest,env,xs,ys,i,a,Nat.is_lt(i,S.rows(xs)))
    +goal = C.value(xs,R.run(S.Visit{s,t},p,V.tag(g),xs,ys,D.At{i},a))
    %Equal.sym(S.Value,G.execute(visit(g,code,rest),env,p),
      turn(g,p,code,rest,env,G.lookup(env,N.region_slot(0n)),G.lookup(env,cursor(g)),G.lookup(env,N.region_slot(2n))),split(g,p,code,rest,env)) :
      {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,N.region_slot(0n)),owner,r) :
      {turn(g,p,code,rest,env,_,G.lookup(env,cursor(g)),G.lookup(env,N.region_slot(2n))) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,cursor(g)),S.word(j),c) :
      {turn(g,p,code,rest,env,owner,_,G.lookup(env,N.region_slot(2n))) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,N.region_slot(2n)),S.word(a),v) :
      {turn(g,p,code,rest,env,owner,S.word(j),_) == goal : S.Value}
    %Equal.sym(S.Value,turn(g,p,code,rest,env,owner,S.word(j),S.word(a)),S.choose(test(g,S.word(j)),body,old),
      aligned(g,p,code,rest,env,xs,ys,j,a)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,test(g,S.word(j)),S.bit(D.nonnegative(i)),gate_ok(g,j)) :
      {S.choose(_,body,old) == goal : S.Value}
    checked(check,s,t,p,g,xs,ys,total,code,rest,env,i,a,D.nonnegative(i),Nat.is_lt(i,S.rows(xs)),{==},{==},count,ok,ih,more)
