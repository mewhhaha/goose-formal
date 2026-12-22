import Base
import ./Capture.bend as T
import ./CloneDepth.bend as N
import ./CloneGraph.bend as H
import ./CloneModelBranch.bend as A
import ./CloneModelVisit.bend as V
import ./ClonePreserve.bend as L
import ./CloneRule.bend as R
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as P
import ./SizeTotal.bend as U

def input(r: S.Value,key: S.Value,d: S.Value,env: G.Env) -> G.Env:
  G.Bind{2n,d,G.Bind{1n,key,G.Bind{0n,r,env}}}

def cursor(g: V.Group) -> Nat:
  match g:
    case V.Structs{}: 48n
    case V.Enums{}: 50n
    case V.Tuples{}: 52n

def loop(g: V.Group,n: Nat,links: Nat,sub: G.Expr) -> G.Expr:
  match g:
    case V.Structs{}: G.short_fold(n,0n,48n,44n,49n,T.gate0a(),G.plug(T.step0a(),links,sub))
    case V.Enums{}: G.short_fold(n,0n,50n,44n,51n,T.gate0b(),G.plug(T.step0b(),links,sub))
    case V.Tuples{}: G.short_fold(n,0n,52n,44n,53n,T.gate0c(),G.plug(T.step0c(),links,sub))

def Call(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat -> @+env: G.Env ->
  @count: {S.rows(ys) == total : Nat} -> @ok: H.Need(check,s,1n,xs,ys,D.At{i},d) ->
  {G.execute(code,input(A.receiver(xs,ys),S.word(i),S.word(d),env),p) ==
   X.value(xs,R.run(s,p,1n,xs,ys,D.At{i},d)) : S.Value}

def Walk(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+d: Nat -> @+env: G.Env ->
  @r: {G.lookup(env,0n) == A.receiver(xs,ys) : S.Value} ->
  @i: {G.lookup(env,cursor(g)) == S.word(j) : S.Value} -> @v: {G.lookup(env,2n) == S.word(d) : S.Value} ->
  @clear: {G.lookup(env,44n) == S.bit(False{}) : S.Value} ->
  @count: {S.rows(ys) == total : Nat} -> @ok: H.Need(check,s,V.tag(g),xs,ys,D.At{V.index(g,j)},d) ->
  {G.execute(code,env,p) == X.value(xs,R.run(s,p,V.tag(g),xs,ys,D.At{V.index(g,j)},d)) : S.Value}

def advance(+g: V.Group,+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,S.second(S.first(t)),G.Bind{44n,S.first(S.first(t)),
    G.Bind{cursor(g),S.second(t),G.Bind{1n+cursor(g),t,env}}}}

def back(g: V.Group,p: S.Policy,rest: G.Expr,env: G.Env,+t: S.Value) -> S.Value:
  +a = S.first(S.first(t))
  +r = S.second(S.first(t))
  S.seq(t,S.seq(S.second(t),S.seq(a,S.seq(r,S.choose(a,S.apply(~S.pair,a,r),G.execute(rest,advance(g,t,env),p))))))

def next(g: V.Group,r: S.Value,i: S.Value) -> S.Value:
  match g:
    case V.Tuples{}: S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(6n))))
    case _: S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(6n)))

def push(+g: V.Group,p: S.Policy,rest: G.Expr,env: G.Env,j: S.Value,i: S.Value,v: S.Value) -> S.Value:
  state = S.bind(v,+t => S.bind(S.second(t),+r => S.apply(~S.pair,t,S.choose(S.first(t),j,next(g,r,i)))))
  back(g,p,rest,env,state)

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

def submit(child: G.Expr,p: S.Policy,env: G.Env,+r: S.Value,+key: S.Value,+inc: S.Value) -> S.Value:
  S.seq(r,S.seq(key,S.seq(inc,G.execute(child,input(r,key,inc,env),p))))

def turn(+g: V.Group,+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,
         +r: S.Value,+j: S.Value,+d: S.Value,+a: S.Value) -> S.Value:
  +i = narrow(g,j)
  +table = S.member(r,4n)
  +key = S.widen32(S.apply(~S.column,table,S.apply(~S.pair,i,S.word(10n))))
  flags = S.apply(~S.column,table,S.apply(~S.pair,i,S.word(1n)))
  answer = submit(child,p,env,r,key,S.calculate(S.Plus{},False{},p,d,S.word(1n)))
  +old = S.apply(~S.pair,a,r)
  change = select(g,flags,answer,S.apply(~S.pair,S.bit(False{}),r))
  S.choose(test(g,j),push(g,p,rest,env,j,i,change),old)

def gate(g: V.Group) -> G.Expr:
  match g:
    case V.Structs{}: T.gate0a()
    case V.Enums{}: T.gate0b()
    case V.Tuples{}: T.gate0c()

def step(g: V.Group,child: G.Expr) -> G.Expr:
  match g:
    case V.Structs{}: G.plug(T.step0a(),0n,child)
    case V.Enums{}: G.plug(T.step0b(),0n,child)
    case V.Tuples{}: G.plug(T.step0c(),0n,child)

def visit(+g: V.Group,child: G.Expr,rest: G.Expr) -> G.Expr:
  +tmp : Nat = 1n+cursor(g)
  +out : G.Expr = G.Pair{G.Name{44n},G.Name{0n}}
  G.If{gate(g),G.Let{tmp,step(g,child),G.Let{cursor(g),G.Second{G.Name{tmp}},
    G.Let{44n,G.First{G.First{G.Name{tmp}}},G.Let{0n,G.Second{G.First{G.Name{tmp}}},G.If{G.Name{44n},out,rest}}}}},out}

def split(+g: V.Group,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env) ->
  {G.execute(visit(g,child,rest),env,p) ==
    turn(g,p,child,rest,env,G.lookup(env,0n),G.lookup(env,cursor(g)),G.lookup(env,2n),G.lookup(env,44n)) : S.Value}:
  match g p:
    case V.Structs{} S.Exact{}: {==}
    case V.Structs{} S.Modulo{m}: {==}
    case V.Tuples{} S.Exact{}: {==}
    case V.Tuples{} S.Modulo{m}: {==}
    case V.Enums{} S.Exact{}: {==}
    case V.Enums{} S.Modulo{m}: {==}

def add(+p: S.Policy,+d: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},p,S.word(d),S.word(1n))

def exact(+child: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+safe: Bool,+r: X.Reply,
          ok: {G.execute(child,input(A.receiver(xs,ys),S.word(i),S.word(N.next(d)),env),S.Exact{}) == X.value(xs,r) : S.Value}) ->
  {submit(child,S.Exact{},env,A.receiver(xs,ys),S.word(i),S.checked(safe,N.next(d))) ==
   X.value(xs,Bool.pick(X.Reply,safe,r,X.Failed{})) : S.Value}:
  match safe:
    case False{}: {==}
    case True{}: ok

def increment(+child: G.Expr,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+d: Nat,+r: X.Reply,
              ok: {G.execute(child,input(A.receiver(xs,ys),S.word(i),S.word(N.next(d)),env),p) == X.value(xs,r) : S.Value}) ->
  {submit(child,p,env,A.receiver(xs,ys),S.word(i),add(p,d)) == X.value(xs,R.increment(p,d,r)) : S.Value}:
  match p:
    case S.Exact{}: exact(child,env,xs,ys,i,d,N.safe(d),r,ok)
    case S.Modulo{m}: ok

def Next(+check: Bool,+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+d: Nat,+total: Nat,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{True{},_}: Unit
    case X.Flagged{False{},+ys}: {S.rows(ys) == total : Nat} & H.Need(check,s,m,xs,ys,j,d)

def onward(t: S.Schedule,p: S.Policy,g: V.Group,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,d: Nat,r: X.Reply) -> X.Reply:
  R.onward(r,row,+zs => +j => R.run(t,p,V.tag(g),xs,zs,j,d))

def resume(+check: Bool,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat,
           +rest: G.Expr,+env: G.Env,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+d: Nat,
           depth: {G.lookup(env,2n) == S.word(d) : S.Value},
           ok: Next(check,t,V.tag(g),xs,D.At{D.wide(row,6n)},d,total,X.Flagged{False{},ys}),
           ih: Walk(check,t,rest,p,g,xs,total)) ->
  {back(g,p,rest,env,S.apply(~S.pair,X.value(xs,X.Flagged{False{},ys}),S.word(V.follow(g,S.cell(row,6n))))) ==
   X.value(xs,onward(t,p,g,xs,row,d,X.Flagged{False{},ys})) : S.Value}:
  match g:
    case V.Structs{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,X.value(xs,X.Flagged{False{},ys}),S.word(S.cell(row,6n)))
      ih(ys,S.cell(row,6n),d,advance(V.Structs{},state,env),{==},{==},depth,{==},count,safe)
    case V.Enums{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,X.value(xs,X.Flagged{False{},ys}),S.word(S.cell(row,6n)))
      ih(ys,S.cell(row,6n),d,advance(V.Enums{},state,env),{==},{==},depth,{==},count,safe)
    case V.Tuples{}:
      (count,safe) = ok
      +state = S.apply(~S.pair,X.value(xs,X.Flagged{False{},ys}),S.word(D.wide(row,6n)))
      ih(ys,D.wide(row,6n),d,advance(V.Tuples{},state,env),{==},{==},depth,{==},count,safe)

def successor(+g: V.Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {next(g,A.receiver(xs,ys),S.word(i)) == S.word(V.follow(g,S.cell(S.row_at(xs,i),6n))) : S.Value}:
  match g:
    case V.Structs{}: V.successor(V.Structs{},xs,ys,i,inside)
    case V.Tuples{}: V.successor(V.Tuples{},xs,ys,i,inside)
    case V.Enums{}: V.successor(V.Enums{},xs,ys,i,inside)

def forward(+check: Bool,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,+total: Nat,
            +rest: G.Expr,+env: G.Env,+j: Nat,+i: Nat,+d: Nat,+r: X.Reply,
            depth: {G.lookup(env,2n) == S.word(d) : S.Value},inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
            ok: Next(check,t,V.tag(g),xs,D.At{D.wide(S.row_at(xs,i),6n)},d,total,r),
            ih: Walk(check,t,rest,p,g,xs,total)) ->
  {push(g,p,rest,env,S.word(j),S.word(i),X.value(xs,r)) == X.value(xs,onward(t,p,g,xs,S.row_at(xs,i),d,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      +row = S.row_at(xs,i)
      +k = V.follow(g,S.cell(row,6n))
      +r : X.Reply = X.Flagged{False{},ys}
      %Equal.sym(S.Value,next(g,A.receiver(xs,ys),S.word(i)),S.word(k),successor(g,xs,ys,i,inside)) :
        {back(g,p,rest,env,S.apply(~S.pair,X.value(xs,r),_)) == X.value(xs,onward(t,p,g,xs,row,d,r)) : S.Value}
      resume(check,t,p,g,xs,total,rest,env,ys,row,d,depth,ok,ih)

def selected(+g: V.Group,+row: List<&2,Nat>,+yes: S.Value,+no: S.Value) ->
  {V.step(g,row,True{},yes,no) == S.choose(S.bit(R.active(V.tag(g),row)),yes,no) : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def use_child(+g: V.Group,p: S.Policy,rest: G.Expr,env: G.Env,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
              +j: Nat,+i: Nat,ok: Bool,v: S.Value) -> S.Value:
  push(g,p,rest,env,S.word(j),S.word(i),V.step(g,S.row_at(xs,i),ok,v,X.value(xs,X.Flagged{False{},ys})))

def run(g: V.Group,+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +j: Nat,+i: Nat,d: Nat,+ok: Bool) -> S.Value:
  k = S.widen32(S.within(ok,S.word(S.cell(S.row_at(xs,i),10n))))
  use_child(g,p,rest,env,xs,ys,j,i,ok,submit(child,p,env,A.receiver(xs,ys),k,add(p,d)))

def gate_ok(+g: V.Group,+j: Nat) ->
  {test(g,S.word(j)) == S.bit(D.nonnegative(V.index(g,j))) : S.Value}:
  match g:
    case V.Structs{}: V.gate(V.Structs{},S.Fault{},j,0n)
    case V.Tuples{}: {==}
    case V.Enums{}: V.gate(V.Enums{},S.Fault{},j,0n)

def aligned(+g: V.Group,+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+j: Nat,+d: Nat) ->
  {turn(g,p,child,rest,env,A.receiver(xs,ys),S.word(j),S.word(d),S.bit(False{})) ==
   S.choose(test(g,S.word(j)),run(g,p,child,rest,env,xs,ys,j,V.index(g,j),d,Nat.is_lt(V.index(g,j),S.rows(xs))),
     X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def child(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) -> X.Reply:
  R.run(s,p,1n,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)},N.next(d))

def updated(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,take: Bool) -> X.Reply:
  Bool.pick(X.Reply,take,R.increment(p,d,child(s,p,xs,ys,i,d)),X.Flagged{False{},ys})

def changed(+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) -> X.Reply:
  onward(t,p,g,xs,S.row_at(xs,i),d,updated(s,p,xs,ys,i,d,R.active(V.tag(g),S.row_at(xs,i))))

def guarded(+check: Bool,+s: S.Schedule,+t: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+take: Bool,positive: {D.nonnegative(i) == True{} : Bool},
            ok: H.Need(check,S.Visit{s,t},m,xs,ys,D.At{i},d),active: {R.active(m,S.row_at(xs,i)) == take : Bool}) ->
  H.Need(check,t,m,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)},d) &
  {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,1n,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)},N.next(d)),True{}),True{}) == True{} : Bool}:
  match check:
    case False{}:
      match take:
        case True{}: ({==},{==})
        case False{}: ({==},{==})
    case True{}:
      +row = S.row_at(xs,i)
      +key = H.valid(s,1n,xs,ys,D.At{D.wide(row,10n)},N.next(d))
      +r = H.valid(t,m,xs,ys,D.At{D.wide(row,6n)},d)
      +both = H.links(s,t,m,xs,ys,i,d,positive,ok)
      %active : H.Need(True{},t,m,xs,ys,D.At{D.wide(row,6n)},d) &
        {Bool.pick(Bool,_,key,True{}) == True{} : Bool}
      +a = Bool.pick(Bool,R.active(m,row),key,True{})
      +b = U.right(Nat.is_lt(i,S.rows(xs)),Bool.and(a,r),both)
      (U.right(a,r,b),U.left(a,r,b))

# The predicate on the remainder is invariant under the child's memo edits.
def transfer(+check: Bool,+s: S.Schedule,+t: S.Schedule,+m: Nat,+p: S.Policy,
             +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+j: D.Cursor,+k: Nat,+d: Nat,+r: X.Reply,
             count: {S.rows(ys) == total : Nat},ok: H.Need(check,t,m,xs,ys,j,d),
             +done: {R.run(s,p,1n,xs,ys,D.At{k},N.next(d)) == r : X.Reply}) ->
  Next(check,t,m,xs,j,d,total,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},_}: Unit{}
    case X.Flagged{False{},+zs}:
      +op : L.Change = L.Run{s,p,1n,D.At{k},N.next(d)}
      %count : Next(check,t,m,xs,j,d,_,X.Flagged{False{},zs})
      %Equal.sym(Bool,H.valid(t,m,xs,zs,j,d),H.valid(t,m,xs,ys,j,d),L.valid(t,m,xs,ys,zs,j,d,op,False{},done)) :
        {S.rows(zs) == S.rows(ys) : Nat} & {Bool.pick(Bool,check,_,True{}) == True{} : Bool}
      (L.read(xs,ys,zs,op,P.Count{},False{},done,{==}),ok)

def maintained(+check: Bool,+t: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+d: Nat,+total: Nat,
               +r: X.Reply,+ok: Bool,guard: Next(check,t,m,xs,j,d,total,r)) ->
  Next(check,t,m,xs,j,d,total,Bool.pick(X.Reply,ok,r,X.Failed{})):
  match ok:
    case True{}: guard
    case False{}: Unit{}

def raised(+check: Bool,+t: S.Schedule,+m: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+j: D.Cursor,+d: Nat,+total: Nat,
           +r: X.Reply,guard: Next(check,t,m,xs,j,d,total,r)) ->
  Next(check,t,m,xs,j,d,total,R.increment(p,d,r)):
  match p:
    case S.Exact{}: maintained(check,t,m,xs,j,d,total,r,N.safe(d),guard)
    case S.Modulo{_}: guard

def change(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+total: Nat,+code: G.Expr,+rest: G.Expr,+env: G.Env,
           +j: Nat,+i: Nat,+d: Nat,+take: Bool,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
           depth: {G.lookup(env,2n) == S.word(d) : S.Value},+count: {S.rows(ys) == total : Nat},
           guard: H.Need(check,t,V.tag(g),xs,ys,D.At{D.wide(S.row_at(xs,i),6n)},d) &
             {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,1n,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)},N.next(d)),True{}),True{}) == True{} : Bool},
           ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  {push(g,p,rest,env,S.word(j),S.word(i),S.choose(S.bit(take),
     submit(code,p,env,A.receiver(xs,ys),S.word(D.wide(S.row_at(xs,i),10n)),add(p,d)),X.value(xs,X.Flagged{False{},ys}))) ==
    X.value(xs,onward(t,p,g,xs,S.row_at(xs,i),d,updated(s,p,xs,ys,i,d,take))) : S.Value}:
  match take:
    case False{}:
      (later,ignored) = guard
      forward(check,t,p,g,xs,total,rest,env,j,i,d,X.Flagged{False{},ys},depth,inside,(count,later),more)
    case True{}:
      (later,sub) = guard
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +r = child(s,p,xs,ys,i,d)
      +new = R.increment(p,d,r)
      +goal = X.value(xs,onward(t,p,g,xs,row,d,new))
      +at : D.Cursor = D.At{D.wide(row,6n)}
      %Equal.sym(S.Value,submit(code,p,env,A.receiver(xs,ys),S.word(k),add(p,d)),X.value(xs,new),
        increment(code,p,env,xs,ys,k,d,r,ih(ys,k,N.next(d),env,count,sub))) :
        {push(g,p,rest,env,S.word(j),S.word(i),_) == goal : S.Value}
      forward(check,t,p,g,xs,total,rest,env,j,i,d,new,depth,inside,
        raised(check,t,V.tag(g),p,xs,at,d,total,r,
          transfer(check,s,t,V.tag(g),p,xs,ys,total,at,k,d,r,count,later,{==})),more)

def failed(+g: V.Group,+p: S.Policy,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+j: Nat,+i: Nat) ->
  {use_child(g,p,rest,env,xs,ys,j,i,False{},S.Fault{}) == S.Fault{} : S.Value}:
  match g:
    case V.Structs{}: {==}
    case V.Tuples{}: {==}
    case V.Enums{}: {==}

def checked(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+total: Nat,+code: G.Expr,+rest: G.Expr,+env: G.Env,
            +j: Nat,+i: Nat,+d: Nat,+positive: Bool,+inside: Bool,
            sign: {D.nonnegative(i) == positive : Bool},bound: {Nat.is_lt(i,S.rows(xs)) == inside : Bool},
            depth: {G.lookup(env,2n) == S.word(d) : S.Value},
            count: {S.rows(ys) == total : Nat},ok: H.Need(check,S.Visit{s,t},V.tag(g),xs,ys,D.At{i},d),
            ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  {S.choose(S.bit(positive),run(g,p,code,rest,env,xs,ys,j,i,d,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,positive,Bool.pick(X.Reply,inside,changed(s,t,p,g,xs,ys,i,d),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match positive inside:
    case False{} _: {==}
    case True{} False{}: failed(g,p,rest,env,xs,ys,j,i)
    case True{} True{}:
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +new = submit(code,p,env,A.receiver(xs,ys),S.word(k),add(p,d))
      +old = X.value(xs,X.Flagged{False{},ys})
      +take = R.active(V.tag(g),row)
      %Equal.sym(S.Value,V.step(g,row,True{},new,old),S.choose(S.bit(take),new,old),selected(g,row,new,old)) :
        {push(g,p,rest,env,S.word(j),S.word(i),_) == X.value(xs,changed(s,t,p,g,xs,ys,i,d)) : S.Value}
      change(check,s,t,p,g,xs,ys,total,code,rest,env,j,i,d,take,bound,depth,count,
        guarded(check,s,t,V.tag(g),xs,ys,i,d,take,sign,ok,{==}),ih,more)

def simulate(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+g: V.Group,+xs: List<&2,List<&2,Nat>>,
             +total: Nat,+code: G.Expr,+rest: G.Expr,ih: Call(check,s,code,p,xs,total),more: Walk(check,t,rest,p,g,xs,total)) ->
  Walk(check,S.Visit{s,t},visit(g,code,rest),p,g,xs,total):
  +ys => +j => +d => +env => r => c => v => clear => count => ok =>
    +v = v
    +i = V.index(g,j)
    +owner = A.receiver(xs,ys)
    +old = X.value(xs,X.Flagged{False{},ys})
    +body = run(g,p,code,rest,env,xs,ys,j,i,d,Nat.is_lt(i,S.rows(xs)))
    +goal = X.value(xs,R.run(S.Visit{s,t},p,V.tag(g),xs,ys,D.At{i},d))
    %Equal.sym(S.Value,G.execute(visit(g,code,rest),env,p),
      turn(g,p,code,rest,env,G.lookup(env,0n),G.lookup(env,cursor(g)),G.lookup(env,2n),G.lookup(env,44n)),split(g,p,code,rest,env)) :
      {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,0n),owner,r) :
      {turn(g,p,code,rest,env,_,G.lookup(env,cursor(g)),G.lookup(env,2n),G.lookup(env,44n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,cursor(g)),S.word(j),c) :
      {turn(g,p,code,rest,env,owner,_,G.lookup(env,2n),G.lookup(env,44n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,2n),S.word(d),v) :
      {turn(g,p,code,rest,env,owner,S.word(j),_,G.lookup(env,44n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,44n),S.bit(False{}),clear) :
      {turn(g,p,code,rest,env,owner,S.word(j),S.word(d),_) == goal : S.Value}
    %Equal.sym(S.Value,turn(g,p,code,rest,env,owner,S.word(j),S.word(d),S.bit(False{})),S.choose(test(g,S.word(j)),body,old),
      aligned(g,p,code,rest,env,xs,ys,j,d)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,test(g,S.word(j)),S.bit(D.nonnegative(i)),gate_ok(g,j)) :
      {S.choose(_,body,old) == goal : S.Value}
    checked(check,s,t,p,g,xs,ys,total,code,rest,env,j,i,d,D.nonnegative(i),Nat.is_lt(i,S.rows(xs)),{==},{==},v,count,ok,ih,more)
