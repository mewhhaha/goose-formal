import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailAgree.bend as A
import ./TailCount.bend as K
import ./TailCalls.bend as R
import ./TailFrames.bend as B
import ./TailParts.bend as T
import ./TailQueries.bend as P
import ./TailRule.bend as U
import ./TailScan.bend as Z
import ./TailValue.bend as V

# The source loop over the prefix fields, with both nested calls opaque.
def visit(+one: G.Expr,+two: G.Expr) -> G.Expr:
  G.Let{N.tail54(), G.Let{N.tail54(), G.Widen32{G.Name{N.tail53()}}, G.Second{G.Pair{G.Index{G.Member{N.tail0(), 4n}, G.Name{N.tail54()}}, G.Name{N.tail54()}}}}, G.Let{N.tail107(), G.Share{G.If{G.Binary{S.Eq{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Name{N.tail54()}, G.Integer{1n}}}, G.NamedPower{N.tail_mark11(), 19n}}, G.Integer{0n}}, G.Let{N.tail73(), G.Share{G.Let{N.tail72(), G.Share{one}, G.Let{N.tail0(), G.Second{G.Name{N.tail72()}}, G.Pair{G.Not{G.First{G.Name{N.tail72()}}}, G.Name{N.tail0()}}}}}, G.Let{N.tail0(), G.Second{G.Name{N.tail73()}}, G.If{G.First{G.Name{N.tail73()}}, G.Pair{G.Boolean{True{}}, G.Name{N.tail0()}}, G.Let{N.tail106(), G.Share{two}, G.Let{N.tail0(), G.Second{G.Name{N.tail106()}}, G.Pair{G.Binary{S.Ne{}, G.First{G.Name{N.tail106()}}, G.Integer{0n}}, G.Name{N.tail0()}}}}}}}, G.Pair{G.Boolean{False{}}, G.Name{N.tail0()}}}}, G.Let{N.tail0(), G.Second{G.Name{N.tail107()}}, G.Let{N.tail108(), G.First{G.Name{N.tail107()}}, G.Pair{G.Pair{G.Name{N.tail108()}, G.Name{N.tail0()}}, G.If{G.Name{N.tail108()}, G.Name{N.tail53()}, G.Column{G.Member{N.tail0(), 4n}, G.Pair{G.Name{N.tail54()}, G.Integer{6n}}}}}}}}}

def loop(n: Nat,+one: G.Expr,+two: G.Expr) -> G.Expr:
  G.short_fold(n,N.tail0(),N.tail53(),N.tail108(),N.tail109(),N.tail_gate(),visit(one,two))

def loop_text(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,N.tail_loop()) == loop(n,T.part(check,d,n,child,T.fixed()),T.part(check,d,n,child,T.width())) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def Then() -> Type:
  @+v: S.Value -> S.Value

def Same(-f: Then(),-g: Then()) -> Type:
  @+a: S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}

def linked(+v: S.Value,-f: Then(),-g: Then(),same: Same(f,g)) -> {S.chain(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: same(a)

def bound(+v: S.Value,-f: Then(),-g: Then(),same: Same(f,g)) -> {S.bind(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: same(a)

# The source takes each pair apart and puts it together again.
def moved(+q: S.Value,+j: S.Value,+at: S.Value) -> S.Value:
  S.bind(S.second(q),+w => S.bind(S.first(q),+b => V.both(V.both(b,w),S.choose(b,j,V.node(w,at,6n)))))

def move(+j: S.Value,+at: S.Value,+a: S.Atom) -> {moved(S.Good{a},j,at) == Z.step(S.Good{a},j,at) : S.Value}:
  match a:
    case S.Pair{_,_}: {==}
    case S.Bit{_}: {==}
    case S.Word{_}: {==}
    case S.Limit{_,_}: {==}
    case S.Power{_}: {==}
    case S.Flags{_}: {==}
    case S.Int{_,_}: {==}
    case S.Float{_,_}: {==}
    case S.View{_,_,_}: {==}
    case S.Buffer{_,_}: {==}
    case S.Table{_}: {==}
    case S.Row{_}: {==}
    case S.PendingRow{_}: {==}
    case S.EmptyRecord{}: {==}
    case S.Field{_,_,_}: {==}

def passed(+env: G.Env,+v: S.Value,+w: S.Value,+j: S.Value) -> G.Env:
  G.Bind{N.tail0(),w,G.Bind{N.tail108(),S.first(S.first(v)),G.Bind{N.tail53(),j,G.Bind{N.tail109(),v,env}}}}

def next(+p: S.Policy,+rest: G.Expr,+env: G.Env) -> Z.Later():
  +v => +w => +j => G.execute(rest,passed(env,v,w,j),p)

def follow(+p: S.Policy,+rest: G.Expr,+env: G.Env,+v: S.Value) -> S.Value:
  S.bind(S.second(v),+j => S.bind(S.first(S.first(v)),+b => S.bind(S.second(S.first(v)),+w =>
    S.choose(b,V.both(b,w),G.execute(rest,G.Bind{N.tail0(),w,G.Bind{N.tail108(),b,G.Bind{N.tail53(),j,G.Bind{N.tail109(),v,env}}}},p)))))

def followed(+p: S.Policy,+rest: G.Expr,+env: G.Env,+a: S.Atom) -> {follow(p,rest,env,S.Good{a}) == Z.onward(next(p,rest,env))(S.Good{a}) : S.Value}:
  match a:
    case S.Pair{S.Pair{_,_},_}: {==}
    case S.Pair{S.Bit{_},_}: {==}
    case S.Pair{S.Word{_},_}: {==}
    case S.Pair{S.Limit{_,_},_}: {==}
    case S.Pair{S.Power{_},_}: {==}
    case S.Pair{S.Flags{_},_}: {==}
    case S.Pair{S.Int{_,_},_}: {==}
    case S.Pair{S.Float{_,_},_}: {==}
    case S.Pair{S.View{_,_,_},_}: {==}
    case S.Pair{S.Buffer{_,_},_}: {==}
    case S.Pair{S.Table{_},_}: {==}
    case S.Pair{S.Row{_},_}: {==}
    case S.Pair{S.PendingRow{_},_}: {==}
    case S.Pair{S.EmptyRecord{},_}: {==}
    case S.Pair{S.Field{_,_,_},_}: {==}
    case S.Bit{_}: {==}
    case S.Word{_}: {==}
    case S.Limit{_,_}: {==}
    case S.Power{_}: {==}
    case S.Flags{_}: {==}
    case S.Int{_,_}: {==}
    case S.Float{_,_}: {==}
    case S.View{_,_,_}: {==}
    case S.Buffer{_,_}: {==}
    case S.Table{_}: {==}
    case S.Row{_}: {==}
    case S.PendingRow{_}: {==}
    case S.EmptyRecord{}: {==}
    case S.Field{_,_,_}: {==}

def seen(+p: S.Policy,+one: G.Expr,+env: G.Env) -> Z.Query():
  +_ => +at => G.execute(one,G.Bind{N.tail54(),at,env},p)

def after(+p: S.Policy,+two: G.Expr,+env: G.Env) -> Z.Later():
  +q => +w => +at => G.execute(two,G.Bind{N.tail0(),w,G.Bind{N.tail73(),q,G.Bind{N.tail54(),at,env}}},p)

def key(+r: S.Value,+j: S.Value) -> S.Value:
  S.bind(S.widen32(j),+at => S.second(V.both(S.apply(~S.index,S.member(r,4n),at),at)))

def turn(+p: S.Policy,+one: G.Expr,+two: G.Expr,+rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  S.choose(Z.test(r,j,i),S.bind(S.bind(key(r,j),+at => S.chain(Z.hit(seen(p,one,env),after(p,two,env),r,at),+q => moved(q,j,at))),
    +v => follow(p,rest,env,v)),V.both(a,r))

def unfold(+p: S.Policy,+one: G.Expr,+two: G.Expr,+m: Nat,+env: G.Env) ->
  {G.execute(loop(1n+m,one,two),env,p) ==
   turn(p,one,two,loop(m,one,two),env,G.lookup(env,N.tail0()),G.lookup(env,N.tail53()),G.lookup(env,N.tail7()),G.lookup(env,N.tail108())) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{h}: {==}

def inner(+v: S.Value,-f: Then(),-g: Then(),same: Same(f,g)) -> {S.bind(v,f) == S.bind(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: same(a)

def shaped(+p: S.Policy,+one: G.Expr,+two: G.Expr,+rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+i: S.Value,+a: S.Value) ->
  {turn(p,one,two,rest,env,r,j,i,a) ==
   S.choose(Z.test(r,j,i),Z.body(Z.hit(seen(p,one,env),after(p,two,env)),next(p,rest,env),r,j),V.both(a,r)) : S.Value}:
  +old = S.bind(key(r,j),+at => S.chain(Z.hit(seen(p,one,env),after(p,two,env),r,at),+q => moved(q,j,at)))
  +new = S.bind(key(r,j),+at => S.chain(Z.hit(seen(p,one,env),after(p,two,env),r,at),+q => Z.step(q,j,at)))
  %inner(key(r,j),+at => S.chain(Z.hit(seen(p,one,env),after(p,two,env),r,at),+q => moved(q,j,at)),
     +at => S.chain(Z.hit(seen(p,one,env),after(p,two,env),r,at),+q => Z.step(q,j,at)),
     +b => linked(Z.hit(seen(p,one,env),after(p,two,env),r,S.Good{b}),+q => moved(q,j,S.Good{b}),+q => Z.step(q,j,S.Good{b}),
       +c => move(j,S.Good{b},c))) :
    {S.choose(Z.test(r,j,i),S.bind(old,+v => follow(p,rest,env,v)),V.both(a,r)) ==
     S.choose(Z.test(r,j,i),S.chain(_,Z.onward(next(p,rest,env))),V.both(a,r)) : S.Value}
  %bound(old,+v => follow(p,rest,env,v),Z.onward(next(p,rest,env)),+b => followed(p,rest,env,b)) :
    {S.choose(Z.test(r,j,i),S.bind(old,+v => follow(p,rest,env,v)),V.both(a,r)) == S.choose(Z.test(r,j,i),_,V.both(a,r)) : S.Value}
  {==}

# Both nested calls in any environment that holds the current rows.
def One(+m: Nat,+check: U.Mode,+xs: U.Rows(),+one: G.Expr) -> Type:
  @+env: G.Env -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> @+here: {G.lookup(env,N.tail0()) == Y.input(xs,zs) : S.Value} ->
  @+k: Nat -> @+live: {Nat.is_lt(k,S.rows(xs)) == True{} : Bool} -> Z.Fixed(check,xs,zs,k,D.wide(S.row_at(xs,k),10n),seen(U.policy(check),one,env))

def Two(+m: Nat,+check: U.Mode,+xs: U.Rows(),+two: G.Expr) -> Type:
  @+env: G.Env -> @+k: Nat -> @+live: {Nat.is_lt(k,S.rows(xs)) == True{} : Bool} ->
  Z.Width(m,check,xs,k,D.wide(S.row_at(xs,k),10n),after(U.policy(check),two,env))

def Loop(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+code: G.Expr,+n: Nat) -> Type:
  @+env: G.Env -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> @+j: Nat ->
  @+rows: {G.lookup(env,N.tail0()) == Y.input(xs,zs) : S.Value} -> @+at: {G.lookup(env,N.tail53()) == S.word(j) : S.Value} ->
  @+key: {G.lookup(env,N.tail7()) == S.word(i) : S.Value} -> @+hit: {G.lookup(env,N.tail108()) == S.bit(False{}) : S.Value} ->
  {G.execute(code,env,U.policy(check)) == X.value(xs,U.flip(U.scan(n,check,i,xs,zs,S.link(True{},j)))) : S.Value}

def turned(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+n: Nat,+one: G.Expr,+two: G.Expr,+rest: G.Expr,
           first: One(m,check,xs,one),second: Two(m,check,xs,two),again: Loop(m,check,xs,i,rest,n),
           +env: G.Env,+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+j: Nat,
           +rows: {G.lookup(env,N.tail0()) == Y.input(xs,zs) : S.Value},+key: {G.lookup(env,N.tail7()) == S.word(i) : S.Value}) ->
  {S.choose(Z.test(Y.input(xs,zs),S.word(j),S.word(i)),Z.body(Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),Y.input(xs,zs),S.word(j)),
     A.reply(xs,False{},zs)) == X.value(xs,U.flip(U.scan(1n+n,check,i,xs,zs,S.link(True{},j)))) : S.Value}:
  +k = S.link(True{},j)
  +row = S.row_at(xs,k)
  +sign = D.nonnegative(k)
  +live = Nat.is_lt(i,S.rows(zs))
  +other = Nat.is_ne(k,S.cell(S.row_at(zs,i),16n))
  %Equal.sym(S.Value,Z.test(Y.input(xs,zs),S.word(j),S.word(i)),Z.more(sign,live,other),Z.guard(xs,zs,i,j)) :
    {S.choose(_,Z.body(Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),Y.input(xs,zs),S.word(j)),A.reply(xs,False{},zs)) ==
     X.value(xs,U.flip(U.scan(1n+n,check,i,xs,zs,k))) : S.Value}
  Z.turn(xs,zs,sign,live,other,Nat.is_lt(k,S.rows(xs)),
    Z.body(Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),Y.input(xs,zs),S.word(j)),A.reply(xs,False{},zs),
    U.also(Z.here(check,xs,zs,k),+ws => U.scan(n,check,i,xs,ws,D.wide(row,6n)),U.keep(False{})),{==},
    +in => Z.entered(m,xs,zs,j,Z.here(check,xs,zs,k),Z.held(m,check,xs,zs,k,ok),Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),
      +ws => U.scan(n,check,i,xs,ws,D.wide(row,6n)),in,
      Z.visited(m,check,xs,zs,ok,k,seen(U.policy(check),one,env),after(U.policy(check),two,env),in,first(env,zs,ok,rows,k,in),second(env,k,in)),
      +ws => +ok => again(passed(env,V.both(A.reply(xs,False{},ws),S.word(S.cell(row,6n))),Y.input(xs,ws),S.word(S.cell(row,6n))),
        ws,ok,S.cell(row,6n),{==},{==},key,{==})),
    +no => Z.missing(xs,zs,j,Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),no))

# Both calls bind their record and read the type of the field.
def wide(+r: S.Value,+at: S.Value) -> S.Value:
  S.widen32(V.node(r,at,10n))

def typed(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+live: {Nat.is_lt(k,S.rows(xs)) == True{} : Bool}) ->
  {wide(Y.input(xs,zs),S.word(k)) == S.word(D.wide(S.row_at(xs,k),10n)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(xs)),True{},live) :
    {S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,k),10n)))) == S.word(D.wide(S.row_at(xs,k),10n)) : S.Value}
  {==}

def entry(+p: S.Policy,+a: Nat,+b: Nat,+code: G.Expr,+env: G.Env,+r: S.Value,+v: S.Value) -> S.Value:
  S.bind(r,+w => S.bind(v,+k => G.execute(code,G.Bind{b,k,G.Bind{a,w,env}},p)))

def one(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) -> G.Expr:
  T.part(U.strict(check),1n+m,1n+S.rows(xs),child,T.fixed())

def two(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) -> G.Expr:
  T.part(U.strict(check),1n+m,1n+S.rows(xs),child,T.width())

def storage_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call8(),G.Let{N.tail55(),G.Name{N.tail0()},G.Let{N.tail56(),G.Widen32{G.Column{G.Member{N.tail0(),4n},G.Pair{G.Name{N.tail54()},G.Integer{10n}}}},tree}}}

def storage_tree(+check: Bool,+d: Nat,+n: Nat) -> G.Expr:
  P.asked(check,P.condition(N.tail55(),N.tail56()),G.descend(d,n,B.body(check,N.tail_storage())))

def storage_entry(+p: S.Policy,+tree: G.Expr,+env: G.Env,+at: S.Value) ->
  {G.execute(storage_text(tree),G.Bind{N.tail54(),at,env},p) ==
   entry(p,N.tail55(),N.tail56(),tree,G.Bind{N.tail54(),at,env},G.lookup(env,N.tail0()),wide(G.lookup(env,N.tail0()),at)) : S.Value}:
  {==}

def ones(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) -> One(m,check,xs,one(m,check,xs,child)):
  +env => +zs => +ok => +here => +k => +live =>
    +at = S.word(k)
    +j = D.wide(S.row_at(xs,k),10n)
    +n : Nat = 1n+S.rows(xs)
    +goal = X.value(xs,U.fixed(check,xs,zs,j))
    +tree = storage_tree(U.strict(check),1n+m,n)
    %Equal.sym(G.Expr,one(m,check,xs,child),storage_text(tree),P.storage_call(U.strict(check),1n+m,n,child)) :
      {G.execute(_,G.Bind{N.tail54(),at,env},U.policy(check)) == goal : S.Value}
    %Equal.sym(S.Value,G.execute(storage_text(tree),G.Bind{N.tail54(),at,env},U.policy(check)),
      entry(U.policy(check),N.tail55(),N.tail56(),tree,G.Bind{N.tail54(),at,env},G.lookup(env,N.tail0()),wide(G.lookup(env,N.tail0()),at)),storage_entry(U.policy(check),tree,env,at)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,N.tail0()),Y.input(xs,zs),here) :
      {entry(U.policy(check),N.tail55(),N.tail56(),tree,G.Bind{N.tail54(),at,env},_,wide(_,at)) == goal : S.Value}
    %Equal.sym(S.Value,wide(Y.input(xs,zs),at),S.word(j),typed(xs,zs,k,live)) :
      {entry(U.policy(check),N.tail55(),N.tail56(),tree,G.Bind{N.tail54(),at,env},Y.input(xs,zs),_) == goal : S.Value}
    %ok : {G.execute(storage_tree(U.strict(check),1n+_,n),P.fixed_env(xs,zs,j,G.Bind{N.tail54(),at,env}),U.policy(check)) == goal : S.Value}
    P.storage(check,xs,zs,j,G.Bind{N.tail54(),at,env})

def region_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call10(),G.Let{N.tail74(),G.Name{N.tail0()},G.Let{N.tail75(),G.Widen32{G.Column{G.Member{N.tail0(),4n},G.Pair{G.Name{N.tail54()},G.Integer{10n}}}},tree}}}

def region_entry(+p: S.Policy,+tree: G.Expr,+env: G.Env,+q: S.Value,+r: S.Value,+at: S.Value) ->
  {G.execute(region_text(tree),G.Bind{N.tail0(),r,G.Bind{N.tail73(),q,G.Bind{N.tail54(),at,env}}},p) ==
   entry(p,N.tail74(),N.tail75(),tree,G.Bind{N.tail0(),r,G.Bind{N.tail73(),q,G.Bind{N.tail54(),at,env}}},r,wide(r,at)) : S.Value}:
  {==}

def twos(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) -> Two(m,check,xs,two(m,check,xs,child)):
  +env => +k => +live => +q => +zs => +ok =>
    +at = S.word(k)
    +j = D.wide(S.row_at(xs,k),10n)
    +n : Nat = 1n+S.rows(xs)
    +goal = X.value(xs,U.flip(U.width(check,xs,zs,j)))
    +tree = R.region(U.strict(check),1n+m,n)
    +old : G.Env = G.Bind{N.tail0(),Y.input(xs,zs),G.Bind{N.tail73(),q,G.Bind{N.tail54(),at,env}}}
    %Equal.sym(G.Expr,two(m,check,xs,child),region_text(tree),R.width_call(U.strict(check),1n+m,n,child)) :
      {R.some(G.execute(_,old,U.policy(check))) == goal : S.Value}
    %Equal.sym(S.Value,G.execute(region_text(tree),old,U.policy(check)),entry(U.policy(check),N.tail74(),N.tail75(),tree,old,Y.input(xs,zs),wide(Y.input(xs,zs),at)),
      region_entry(U.policy(check),tree,env,q,Y.input(xs,zs),at)) : {R.some(_) == goal : S.Value}
    %Equal.sym(S.Value,wide(Y.input(xs,zs),at),S.word(j),typed(xs,zs,k,live)) :
      {R.some(entry(U.policy(check),N.tail74(),N.tail75(),tree,old,Y.input(xs,zs),_)) == goal : S.Value}
    %ok : {R.some(G.execute(R.region(U.strict(check),1n+_,n),G.Bind{N.tail75(),S.word(j),G.Bind{N.tail74(),Y.input(xs,zs),old}},U.policy(check))) == goal : S.Value}
    R.width(check,xs,zs,j,old)

def scan(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+child: G.Expr) ->
  Loop(m,check,xs,i,loop(n,one(m,check,xs,child),two(m,check,xs,child)),n):
  match n:
    case 0n: +env => +zs => +ok => +j => +rows => +at => +key => +hit => {==}
    case 1n+ +d: +env => +zs => +ok => +j => +rows => +at => +key => +hit =>
      +one = one(m,check,xs,child)
      +two = two(m,check,xs,child)
      +rest = loop(d,one,two)
      +goal = X.value(xs,U.flip(U.scan(1n+d,check,i,xs,zs,S.link(True{},j))))
      %Equal.sym(S.Value,G.execute(loop(1n+d,one,two),env,U.policy(check)),
        turn(U.policy(check),one,two,rest,env,G.lookup(env,N.tail0()),G.lookup(env,N.tail53()),G.lookup(env,N.tail7()),G.lookup(env,N.tail108())),unfold(U.policy(check),one,two,d,env)) : {_ == goal : S.Value}
      %Equal.sym(S.Value,G.lookup(env,N.tail0()),Y.input(xs,zs),rows) :
        {turn(U.policy(check),one,two,rest,env,_,G.lookup(env,N.tail53()),G.lookup(env,N.tail7()),G.lookup(env,N.tail108())) == goal : S.Value}
      %Equal.sym(S.Value,G.lookup(env,N.tail53()),S.word(j),at) :
        {turn(U.policy(check),one,two,rest,env,Y.input(xs,zs),_,G.lookup(env,N.tail7()),G.lookup(env,N.tail108())) == goal : S.Value}
      %Equal.sym(S.Value,G.lookup(env,N.tail7()),S.word(i),key) :
        {turn(U.policy(check),one,two,rest,env,Y.input(xs,zs),S.word(j),_,G.lookup(env,N.tail108())) == goal : S.Value}
      %Equal.sym(S.Value,G.lookup(env,N.tail108()),S.bit(False{}),hit) :
        {turn(U.policy(check),one,two,rest,env,Y.input(xs,zs),S.word(j),S.word(i),_) == goal : S.Value}
      Equal.trans(S.Value,turn(U.policy(check),one,two,rest,env,Y.input(xs,zs),S.word(j),S.word(i),S.bit(False{})),
        S.choose(Z.test(Y.input(xs,zs),S.word(j),S.word(i)),Z.body(Z.hit(seen(U.policy(check),one,env),after(U.policy(check),two,env)),next(U.policy(check),rest,env),Y.input(xs,zs),S.word(j)),
          A.reply(xs,False{},zs)),goal,
        shaped(U.policy(check),one,two,rest,env,Y.input(xs,zs),S.word(j),S.word(i),S.bit(False{})),
        turned(m,check,xs,i,d,one,two,rest,ones(m,check,xs,child),twos(m,check,xs,child),scan(d,m,check,xs,i,child),env,zs,ok,j,rows,key))
