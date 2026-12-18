import Base
import ./BINDINGS.bend as N
import ./FieldAgreement.bend as F
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./Goose.bend as G
import ./Semantics.bend as S

def push(+state: S.Value,next: G.Expr,env: G.Env,p: S.Policy) -> S.Value:
  S.seq(state,S.seq(S.second(state),S.seq(S.first(S.first(state)),
    S.seq(S.second(S.first(state)),G.execute(next,F.advance(state,env),p)))))

def turn(sub: G.Expr,rest: G.Expr,+p: S.Policy,+env: G.Env,
         +r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  +row = N.read(r,i,a)
  +key = N.key(r,i,a,row)
  child = S.seq(r,S.seq(key,G.execute(sub,G.Bind{N.size_id(),key,G.Bind{N.size_owner(),r,G.Bind{N.size_row(),row,env}}},p)))
  S.choose(N.test(r,i,a),push(N.adjust(r,i,a,child),rest,env,p),S.apply(~S.pair,a,r))

def split(+sub: G.Expr,+rest: G.Expr,+p: S.Policy,+env: G.Env) ->
  {G.execute(P.visit(sub,rest),env,p) ==
    turn(sub,rest,p,env,G.lookup(env,N.size_owner()),G.lookup(env,N.size_cursor()),G.lookup(env,N.size_class())) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def combined(+child: S.Value,+a: D.Class) -> S.Value:
  +k = S.first(child)
  +old = S.word(D.size(a))
  S.seq(child,S.seq(S.second(child),S.seq(k,S.apply(~S.pair,
    S.choose(S.binary(S.SignedGt{},S.Exact{},k,old),k,old),S.second(child)))))

def maximum(+xs: List<&2,List<&2,Nat>>, +reply: D.Reply, +a: D.Class) ->
  {combined(D.value(xs,reply),a) == D.value(xs,D.join(a,reply)) : S.Value}:
  match reply:
    case D.Failed{}: {==}
    case D.Sized{c,ys}:
      match c a:
        case D.Class0{} D.Class0{}: {==}
        case D.Class0{} D.Class1{}: {==}
        case D.Class0{} D.Class2{}: {==}
        case D.Class1{} D.Class0{}: {==}
        case D.Class1{} D.Class1{}: {==}
        case D.Class1{} D.Class2{}: {==}
        case D.Class2{} D.Class0{}: {==}
        case D.Class2{} D.Class1{}: {==}
        case D.Class2{} D.Class2{}: {==}

def tail(+checks: Bool,+region: G.Expr,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
         +env: G.Env,+row: List<&2,Nat>,change: S.Value) -> S.Value:
  push(S.apply(~S.pair,change,S.word(D.wide(row,6n))),P.expand(checks,region,s),env,p)

def forward(+checks: Bool,+region: G.Expr,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
            +env: G.Env,+row: List<&2,Nat>,+change: D.Reply,ih: P.Walk(checks,P.expand(checks,region,s),s,p,xs)) ->
  {tail(checks,region,s,p,xs,env,row,D.value(xs,change)) ==
    D.value(xs,D.onward(change,row,+ys => +j => +a => D.traverse(checks,s,p,xs,ys,j,a))) : S.Value}:
  match change:
    case D.Failed{}: {==}
    case D.Sized{+c,+ys}:
      +v = D.value(xs,D.Sized{c,ys})
      +k = D.wide(row,6n)
      +next = F.advance(S.apply(~S.pair,v,S.word(k)),env)
      ih(ys,D.At{k},c,next,{==},{==},{==})

# Isolate the checked row lookup before resolving the three field reads.
def work(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>, +a: D.Class,+row: S.Value) -> S.Value:
  +r = P.input(xs,ys)
  +tab = S.table(xs)
  +k = S.widen32(S.apply(~S.column,tab,S.apply(~S.pair,row,S.word(10n))))
  +flags = S.apply(~S.column,tab,S.apply(~S.pair,row,S.word(1n)))
  +j = S.widen32(S.apply(~S.column,tab,S.apply(~S.pair,row,S.word(6n))))
  +active = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n))
  child = S.seq(k,G.execute(P.assertion(checks,P.expand(checks,region,sub)),G.Bind{N.size_id(),k,G.Bind{N.size_owner(),r,G.Bind{N.size_row(),row,env}}},p))
  change = S.choose(active,combined(child,a),D.value(xs,D.Sized{a,ys}))
  push(S.seq(row,S.apply(~S.pair,change,j)),P.expand(checks,region,rest),env,p)

def aligned(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat) ->
  {turn(P.assertion(checks,P.expand(checks,region,sub)),P.expand(checks,region,rest),p,env,P.input(xs,ys),S.word(i),S.word(D.size(a))) ==
    S.choose(S.bit(D.nonnegative(i)),work(checks,region,sub,rest,p,env,xs,ys,a,
      N.read(P.input(xs,ys),S.word(i),S.word(D.size(a)))),D.value(xs,D.Sized{a,ys})) : S.Value}:
  {==}

def loaded(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat,+ok: Bool) -> S.Value:
  +row = S.row_at(xs,i)
  +r = P.input(xs,ys)
  +k = S.widen32(S.within(ok,S.word(S.cell(row,10n))))
  +flags = S.within(ok,S.word(S.cell(row,1n)))
  +j = S.widen32(S.within(ok,S.word(S.cell(row,6n))))
  +active = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n))
  child = S.seq(k,G.execute(P.assertion(checks,P.expand(checks,region,sub)),G.Bind{N.size_id(),k,G.Bind{N.size_owner(),r,G.Bind{N.size_row(),S.word(i),env}}},p))
  change = S.choose(active,combined(child,a),D.value(xs,D.Sized{a,ys}))
  push(S.apply(~S.pair,change,j),P.expand(checks,region,rest),env,p)

def load(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat,+ok: Bool,
         +inside: {Nat.is_lt(i,S.rows(xs)) == ok : Bool}) ->
  {work(checks,region,sub,rest,p,env,xs,ys,a,N.read(P.input(xs,ys),S.word(i),S.word(D.size(a)))) ==
    S.within(ok,loaded(checks,region,sub,rest,p,env,xs,ys,a,i,ok)) : S.Value}:
  match ok:
    case True{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        {work(checks,region,sub,rest,p,env,xs,ys,a,
          S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{S.row_at(xs,i)}}),S.word(i)))) ==
          loaded(checks,region,sub,rest,p,env,xs,ys,a,i,True{}) : S.Value}
      %inside : {work(checks,region,sub,rest,p,env,xs,ys,a,S.word(i)) == loaded(checks,region,sub,rest,p,env,xs,ys,a,i,_) : S.Value}
      {==}
    case False{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),False{},inside) :
        {work(checks,region,sub,rest,p,env,xs,ys,a,
          S.second(S.apply(~S.pair,S.within(_,S.Good{S.Row{S.row_at(xs,i)}}),S.word(i)))) == S.Fault{} : S.Value}
      {==}

def select(+xs: List<&2,List<&2,Nat>>,+active: Bool,+yes: D.Reply,+no: D.Reply) ->
  {S.choose(S.bit(active),D.value(xs,yes),D.value(xs,no)) ==
    D.value(xs,Bool.pick(D.Reply,active,yes,no)) : S.Value}:
  match active:
    case True{}: {==}
    case False{}: {==}

def permit(+xs: List<&2,List<&2,Nat>>,+ok: Bool,+r: D.Reply) ->
  {S.choose(S.bit(ok),D.value(xs,r),S.Fault{}) == D.value(xs,Bool.pick(D.Reply,ok,r,D.Failed{})) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def call(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+k: Nat,ih: P.Call(checks,region,sub,p,xs)) ->
  {G.execute(P.assertion(checks,P.expand(checks,region,sub)),P.environment(xs,ys,k,env),p) ==
    D.value(xs,D.check(checks,xs,ys,k,D.traverse(checks,sub,p,xs,ys,D.At{k},D.Class0{}))) : S.Value}:
  match checks:
    case False{}: ih(ys,k,env)
    case True{}:
      +r = D.traverse(True{},sub,p,xs,ys,D.At{k},D.Class0{})
      +guard = D.permitted(xs,ys,k)
      %Equal.sym(S.Value,G.execute(P.expand(True{},region,sub),P.environment(xs,ys,k,env),p),D.value(xs,r),ih(ys,k,env)) :
        {S.choose(S.bit(guard),_,S.Fault{}) == D.value(xs,Bool.pick(D.Reply,guard,r,D.Failed{})) : S.Value}
      permit(xs,guard,r)

def actual(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat) -> S.Value:
  row = S.row_at(xs,i)
  G.execute(P.assertion(checks,P.expand(checks,region,sub)),P.environment(xs,ys,D.wide(row,10n),G.Bind{N.size_row(),S.word(i),env}),p)

def advance(+checks: Bool,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>, +a: D.Class,+row: List<&2,Nat>) -> D.Reply:
  +child = D.check(checks,xs,ys,D.wide(row,10n),D.traverse(checks,sub,p,xs,ys,D.At{D.wide(row,10n)},D.Class0{}))
  +change = Bool.pick(D.Reply,D.active(row),D.join(a,child),D.Sized{a,ys})
  D.onward(change,row,+out => +j => +c => D.traverse(checks,rest,p,xs,out,j,c))

def applied(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat,ih: P.Call(checks,region,sub,p,xs),more: P.Walk(checks,P.expand(checks,region,rest),rest,p,xs)) ->
  {loaded(checks,region,sub,rest,p,env,xs,ys,a,i,True{}) ==
    D.value(xs,advance(checks,sub,rest,p,xs,ys,a,S.row_at(xs,i))) : S.Value}:
  +row = S.row_at(xs,i)
  +k = D.wide(row,10n)
  +child = D.check(checks,xs,ys,k,D.traverse(checks,sub,p,xs,ys,D.At{k},D.Class0{}))
  +test = D.active(row)
  +old : D.Reply = D.Sized{a,ys}
  +want = D.value(xs,advance(checks,sub,rest,p,xs,ys,a,row))
  %Equal.sym(S.Value,actual(checks,region,sub,rest,p,env,xs,ys,a,i),D.value(xs,child),
    call(checks,region,sub,p,G.Bind{N.size_row(),S.word(i),env},xs,ys,k,ih)) :
    {tail(checks,region,rest,p,xs,env,row,S.choose(S.bit(test),combined(_,a),D.value(xs,old))) == want : S.Value}
  %Equal.sym(S.Value,combined(D.value(xs,child),a),D.value(xs,D.join(a,child)),maximum(xs,child,a)) :
    {tail(checks,region,rest,p,xs,env,row,S.choose(S.bit(test),_,D.value(xs,old))) == want : S.Value}
  +change = Bool.pick(D.Reply,test,D.join(a,child),old)
  %Equal.sym(S.Value,S.choose(S.bit(test),D.value(xs,D.join(a,child)),D.value(xs,old)),
    D.value(xs,change),select(xs,test,D.join(a,child),old)) :
    {tail(checks,region,rest,p,xs,env,row,_) == want : S.Value}
  forward(checks,region,rest,p,xs,env,row,change,more)

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>, +a: D.Class,
            +open: Bool,+inside: Bool,+reply: D.Reply,+actual: S.Value,
            ok: {S.within(inside,actual) == S.within(inside,D.value(xs,reply)) : S.Value}) ->
  {S.choose(S.bit(open),S.within(inside,actual),D.value(xs,D.Sized{a,ys})) ==
    D.value(xs,Bool.pick(D.Reply,open,Bool.pick(D.Reply,inside,reply,D.Failed{}),D.Sized{a,ys})) : S.Value}:
  match open inside:
    case True{} True{}: ok
    case True{} False{}: {==}
    case False{} _: {==}

def inside(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>, +a: D.Class,+i: Nat,+ok: Bool,
           ih: P.Call(checks,region,sub,p,xs),more: P.Walk(checks,P.expand(checks,region,rest),rest,p,xs)) ->
  {S.within(ok,loaded(checks,region,sub,rest,p,env,xs,ys,a,i,ok)) ==
    S.within(ok,D.value(xs,advance(checks,sub,rest,p,xs,ys,a,S.row_at(xs,i)))) : S.Value}:
  match ok:
    case True{}: applied(checks,region,sub,rest,p,env,xs,ys,a,i,ih,more)
    case False{}: {==}

def run(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
        +ys: List<&2,List<&2,Nat>>, +at: D.Cursor,+a: D.Class,
        ih: P.Call(checks,region,sub,p,xs),more: P.Walk(checks,P.expand(checks,region,rest),rest,p,xs)) ->
  {turn(P.assertion(checks,P.expand(checks,region,sub)),P.expand(checks,region,rest),p,env,P.input(xs,ys),D.index(at),S.word(D.size(a))) ==
    D.value(xs,D.traverse(checks,S.Visit{sub,rest},p,xs,ys,at,a)) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+i}:
      +open = D.nonnegative(i)
      +ok = Nat.is_lt(i,S.rows(xs))
      +v = D.value(xs,D.traverse(checks,S.Visit{sub,rest},p,xs,ys,D.At{i},a))
      +k = S.word(D.size(a))
      +orig = P.input(xs,ys)
      +first = N.read(orig,S.word(i),k)
      +old = D.value(xs,D.Sized{a,ys})
      +code = turn(P.assertion(checks,P.expand(checks,region,sub)),P.expand(checks,region,rest),p,env,orig,S.word(i),k)
      +x = work(checks,region,sub,rest,p,env,xs,ys,a,first)
      +y = loaded(checks,region,sub,rest,p,env,xs,ys,a,i,ok)
      %Equal.sym(S.Value,code,S.choose(S.bit(open),x,old),aligned(checks,region,sub,rest,p,env,xs,ys,a,i)) :
        {_ == v : S.Value}
      %Equal.sym(S.Value,x,S.within(ok,y),load(checks,region,sub,rest,p,env,xs,ys,a,i,ok,{==})) :
        {S.choose(S.bit(open),_,old) == v : S.Value}
      checked(xs,ys,a,open,ok,advance(checks,sub,rest,p,xs,ys,a,S.row_at(xs,i)),y,
        inside(checks,region,sub,rest,p,env,xs,ys,a,i,ok,ih,more))

def simulate(+checks: Bool,+region: G.Expr,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             ih: P.Call(checks,region,sub,p,xs),more: P.Walk(checks,P.expand(checks,region,rest),rest,p,xs)) ->
  P.Walk(checks,P.expand(checks,region,S.Visit{sub,rest}),S.Visit{sub,rest},p,xs):
  +ys => +at => +a => +env => r => i => v =>
    +q = P.assertion(checks,P.expand(checks,region,sub))
    +next = P.expand(checks,region,rest)
    +want = D.value(xs,D.traverse(checks,S.Visit{sub,rest},p,xs,ys,at,a))
    +x = G.lookup(env,N.size_owner())
    +j = G.lookup(env,N.size_cursor())
    +k = G.lookup(env,N.size_class())
    %Equal.sym(S.Value,G.execute(P.visit(q,next),env,p),turn(q,next,p,env,x,j,k),split(q,next,p,env)) :
      {_ == want : S.Value}
    %Equal.sym(S.Value,x,P.input(xs,ys),r) : {turn(q,next,p,env,_,j,k) == want : S.Value}
    %Equal.sym(S.Value,j,D.index(at),i) : {turn(q,next,p,env,P.input(xs,ys),_,k) == want : S.Value}
    %Equal.sym(S.Value,k,S.word(D.size(a)),v) :
      {turn(q,next,p,env,P.input(xs,ys),D.index(at),_) == want : S.Value}
    run(checks,region,sub,rest,p,env,xs,ys,at,a,ih,more)
