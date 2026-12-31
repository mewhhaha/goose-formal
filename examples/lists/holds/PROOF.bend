import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Contracts.bend as Checks
import ./Countdown.bend as Count
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./Decimal.bend as Narrow
import ./PagedEntry.bend as PE
import ./PagedLaws.bend as Q
import ./PathBound.bend as PB
import ./Requires.bend as Requires
import ./Residue.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as Tk
import ./Visits.bend as V
import ./WorkList.bend as L
import ./WorkSearch.bend as K

def scan_entry(rules: Checks.Rules) -> G.Expr:
  match rules:
    case Checks.CheckCall{_,x,_}: x
    case _: G.Abort{}

def next_checks(rules: Checks.Rules) -> Checks.Rules:
  match rules:
    case Checks.CheckCall{_,_,tail}: tail
    case _: Checks.NoChecks{}

def outer_guard() -> G.Expr:
  scan_entry(Requires.rules())

def inner_rules() -> Checks.Rules:
  next_checks(Requires.rules())

def enclosing(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{2n,S.apply(~S.index,S.member(r,5n),w),G.Bind{1n,w,G.Bind{0n,r,G.EmptyEnv{}}}}

def walk_inputs(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{4n,w,G.Bind{3n,r,enclosing(r,w)}}

def record(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank())))

def col(+xs: List<&2,List<&2,Nat>>, i: S.Value, c: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(c)))

def allowed_kind(+xs: List<&2,List<&2,Nat>>, +i: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},col(xs,i,0n),S.word(n))

# The condition on the fields of one type, from one node on.
def follow(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
        S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
          S.bind(S.widen32(col(ps,j,6n)),+j => follow(n,ps,ts,hs,j))),
        S.bit(True{}))

# The condition on one type.
def type_fits(+ts: List<&2,List<&2,Nat>>, +i: S.Value, fields: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},col(ts,i,0n),S.word(5n)),
      S.binary(S.SignedLt{},S.Exact{},col(ts,i,1n),S.length(S.table(ts)))),
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},allowed_kind(ts,i,8n),allowed_kind(ts,i,9n)),allowed_kind(ts,i,13n)),
      S.seq(col(ts,i,4n),fields),S.bit(True{})))

def fit(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: S.Value) -> S.Value:
  type_fits(ts,i,follow(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n)))

def rounds(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),
        S.choose(fit(ps,ts,hs,i),S.bind(S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n)),+i => rounds(n,ps,ts,hs,i)),S.bit(False{})),
        S.bit(True{}))

def env(+r: S.Value, +ty: S.Value, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{5n,i,G.Bind{4n,ty,G.Bind{3n,r,e}}}

def allowed_test() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{6n}, G.Integer{0n}}

def stop() -> G.Expr:
  G.Not{G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{3n, 4n}, G.Pair{G.Name{6n}, G.Integer{10n}}}}, G.Length{G.Member{3n, 5n}}}}

def step() -> G.Expr:
  G.Widen32{G.Column{G.Member{3n, 4n}, G.Pair{G.Name{6n}, G.Integer{6n}}}}

def nodes(k: Nat) -> G.Expr:
  G.walk(k,6n,allowed_test(),stop(),G.Boolean{False{}},step(),G.Boolean{True{}})

def strip(e: G.Expr) -> G.Expr:
  match e:
    case G.Expanded{x}: x
    case _: G.Abort{}

def table_test(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.LimitedRows{_,_,x}}}}}: x
    case _: G.Abort{}

def body(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.unfold(12n,False{},table_test(outer_guard()),env(record(ps,ts,hs),S.word(0n),S.word(0n),G.EmptyEnv{}))

def raw_nodes(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value, +m: G.Env, +child: G.Expr,
              +same: {G.lookup(m,3n) == record(ps,ts,hs) : S.Value}) ->
  {G.execute(G.plug(nodes(k),0n,child),G.Bind{6n,j,m},S.Exact{}) == follow(k,ps,ts,hs,j) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +x = S.widen32(col(ps,j,6n))
      %raw_nodes(n,ps,ts,hs,x,G.Bind{6n,j,m},child,same) :
        {G.execute(G.plug(nodes(1n+n),0n,child),G.Bind{6n,j,m},S.Exact{}) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),S.seq(x,_)),
           S.bit(True{})) : S.Value}
      %Equal.sym(S.Value,G.lookup(m,3n),record(ps,ts,hs),same) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(10n)))),S.length(S.member(_,5n)))),S.bit(False{}),
             S.seq(S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),
               G.execute(G.plug(nodes(n),0n,child),G.Bind{6n,S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),G.Bind{6n,j,m}},S.Exact{}))),
           S.bit(True{})) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
             S.seq(x,G.execute(G.plug(nodes(n),0n,child),G.Bind{6n,x,G.Bind{6n,j,m}},S.Exact{}))),
           S.bit(True{})) : S.Value}
      {==}

def raw_rounds(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,body(ps,ts,hs)),env(record(ps,ts,hs),S.Good{ty},i,e),S.Exact{}) == rounds(k,ps,ts,hs,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +m = env(record(ps,ts,hs),S.Good{ty},i,e)
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      %raw_rounds(n,ps,ts,hs,ty,next,m) :
        {G.execute(G.descend(1n+n,0n,body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(fit(ps,ts,hs,i),S.seq(next,_),S.bit(False{})),S.bit(True{})) : S.Value}
      %raw_nodes(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n),m,G.descend(n,0n,body(ps,ts,hs)),{==}) :
        {G.execute(G.descend(1n+n,0n,body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(type_fits(ts,i,_),
            S.seq(next,G.execute(G.descend(n,0n,body(ps,ts,hs)),env(record(ps,ts,hs),S.Good{ty},next,m),S.Exact{})),S.bit(False{})),S.bit(True{})) : S.Value}
      {==}

def allowed_whole(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {G.eval(outer_guard(),G.Bind{4n,S.word(ty),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) ==
   S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(ty),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(ty),S.length(S.table(ts)))),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))) : S.Value}:
  %raw_rounds(1n+S.rows(ts),ps,ts,hs,S.Word{ty},S.word(0n),G.Bind{4n,S.word(ty),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}}) :
  {G.eval(outer_guard(),G.Bind{4n,S.word(ty),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) ==
   S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(ty),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(ty),S.length(S.table(ts)))),_) : S.Value}
  {==}

def wide(x: Nat) -> Nat:
  B.extend(31n,32n,x)

def below(+x: Nat, +n: Nat, +one: K.Clear(x), +two: K.Clear(n), low: V.Yes(Cmp.is_lt(Z.compare(x,n)))) -> V.Yes(Nat.is_lt(x,n)):
  %K.signed(x,n,one,two) : V.Yes(Cmp.is_lt(_))
  low

# Both loops over the list are the same search.
def first_look(k: Nat, +r: S.Value, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value, +b: S.Value, +i: S.Value) ->
  {M.loop2_1(k,r,ty,S.table(xs),at,t,b,i) == K.look(k,xs,S.member(t,1n),b,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      +v = S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(0n)))
      %first_look(n,r,ty,xs,at,t,S.bit(True{}),next) :
        {M.loop2_1(1n+n,r,ty,S.table(xs),at,t,b,i) == S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(S.table(xs))),S.seq(v,
          S.choose(S.binary(S.Eq{},S.Exact{},v,S.member(t,1n)),_,K.look(n,xs,S.member(t,1n),b,next))),b) : S.Value}
      %first_look(n,r,ty,xs,at,t,b,next) :
        {M.loop2_1(1n+n,r,ty,S.table(xs),at,t,b,i) == S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(S.table(xs))),S.seq(v,
          S.choose(S.binary(S.Eq{},S.Exact{},v,S.member(t,1n)),M.loop2_1(n,r,ty,S.table(xs),at,t,S.bit(True{}),next),_)),b) : S.Value}
      {==}

def second_look(k: Nat, +r: S.Value, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value, +j: S.Value, +f: S.Value,
                +b: S.Value, +i: S.Value) ->
  {M.loop2_3(k,r,ty,S.table(xs),at,t,j,f,b,i) == K.look(k,xs,S.widen32(f),b,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      +v = S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(0n)))
      %second_look(n,r,ty,xs,at,t,j,f,S.bit(True{}),next) :
        {M.loop2_3(1n+n,r,ty,S.table(xs),at,t,j,f,b,i) == S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(S.table(xs))),S.seq(v,
          S.choose(S.binary(S.Eq{},S.Exact{},v,S.widen32(f)),_,K.look(n,xs,S.widen32(f),b,next))),b) : S.Value}
      %second_look(n,r,ty,xs,at,t,j,f,b,next) :
        {M.loop2_3(1n+n,r,ty,S.table(xs),at,t,j,f,b,i) == S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(S.table(xs))),S.seq(v,
          S.choose(S.binary(S.Eq{},S.Exact{},v,S.widen32(f)),M.loop2_3(n,r,ty,S.table(xs),at,t,j,f,S.bit(True{}),next),_)),b) : S.Value}
      {==}

# The list that a loop leaves behind keeps the invariant.
def Listed(+v: S.Value, +n: Nat) -> Type:
  &ys: List<&2,List<&2,Nat>> -> &j: Nat ->
    {v == S.Good{S.Pair{S.Table{ys},S.Word{j}}} : S.Value} & (V.Yes(L.inside(n,ys)) & L.Counted(n,ys))

def fields_push(+xs: List<&2,List<&2,Nat>>, +x: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(xs,[S.Scalar{x}])

# What the search decides about one field, with its answer as a parameter.
def keep(s: S.Value, +stay: S.Value, +more: S.Value) -> S.Value:
  S.bind(s,+v => S.bind(v,+v => S.choose(S.invert(v),more,stay)))

# One field: its type, its next field and the rest of the loop.
def fields_field(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value,
          +j: S.Value, c: S.Value, +d: S.Value) -> S.Value:
  +r = record(ps,ts,hs)
  S.bind(c,+f => S.bind(S.binary(S.SignedLt32{},S.Exact{},f,S.word(0n)),+u =>
    keep(M.loop2_3(1n+S.rows(ts),r,ty,S.table(xs),at,t,j,f,u,S.word(0n)),
      S.bind(S.widen32(d),+j => M.loop2_2(m,r,ty,S.table(xs),at,t,j)),
      S.bind(S.apply(~S.push_row,S.table(xs),S.apply(~S.row_cell,S.widen32(f),S.Good{S.PendingRow{Nil{}}})),+w =>
        S.bind(S.widen32(d),+j => M.loop2_2(m,r,ty,w,at,t,j))))))

def fields_shape(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value, +j: S.Value) ->
  {M.loop2_2(1n+m,record(ps,ts,hs),ty,S.table(xs),at,t,j) ==
   S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),fields_field(m,ps,ts,hs,ty,xs,at,t,j,col(ps,j,10n),col(ps,j,6n)),S.apply(~S.pair,S.table(xs),j)) : S.Value}:
  {==}

def either(b: Bool, c: Bool, no: {Bool.or(b,c) == False{} : Bool}) -> {b == False{} : Bool} & {c == False{} : Bool}:
  match b c:
    case False{} False{}: ({==},{==})
    case True{} _: Empty.absurd({True{} == False{} : Bool} & {c == False{} : Bool},V.never(Equal.sym(Bool,True{},False{},no)))
    case False{} True{}: Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool},V.never(Equal.sym(Bool,True{},False{},no)))

# A type that is not negative and below the length is a row.
def row(+x: Nat, +n: Nat, +small: K.Clear(n), plus: {Cmp.is_lt(Z.compare32(x,0n)) == False{} : Bool}, low: V.Yes(Cmp.is_lt(Z.compare(wide(x),n)))) ->
  V.Yes(Nat.is_lt(wide(x),n)):
  below(wide(x),n,
    Equal.trans(Bool,Z.high(63n,wide(x)),Z.high(31n,x),False{},A.extension_sign(31n,32n,x),
      %PE.compared(x) : {_ == False{} : Bool}
      plus),small,low)

def absent(+xs: List<&2,List<&2,Nat>>, +x: Nat, no: {S.seen(L.names(K.skip(xs,0n)),x) == False{} : Bool}) -> V.Yes(Bool.not(S.seen(L.names(xs),x))):
  %K.all(xs) : V.Yes(Bool.not(S.seen(L.names(_),x)))
  %Equal.sym(Bool,S.seen(L.names(K.skip(xs,0n)),x),False{},no) : V.Yes(Bool.not(_))
  {==}

def pushed(+n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +all: V.Yes(L.inside(n,xs)), +count: L.Counted(n,xs), +row_x: V.Yes(Nat.is_lt(x,n)),
           free: {S.seen(L.names(K.skip(xs,0n)),x) == False{} : Bool}) -> V.Yes(L.inside(n,fields_push(xs,x))) & L.Counted(n,fields_push(xs,x)):
  (L.added(xs,n,x,row_x,all),L.counted(n,xs,x,row_x,absent(xs,x,free),count))

# The rest of the loop for the two answers of the search.
def fields_answer(found: Bool, +n: Nat, +stay: S.Value, +more: S.Value, one: Listed(stay,n), two: {found == False{} : Bool} -> Listed(more,n)) ->
  Listed(S.choose(S.invert(S.bit(found)),more,stay),n):
  match found:
    case True{}: one
    case False{}: two({==})

def fields_kept(+found: Bool, +n: Nat, +s: S.Value, +stay: S.Value, +more: S.Value, same: {s == S.bit(found) : S.Value}, one: Listed(stay,n),
         two: {found == False{} : Bool} -> Listed(more,n)) -> Listed(keep(s,stay,more),n):
  %Equal.sym(S.Value,s,S.bit(found),same) : Listed(keep(_,stay,more),n)
  fields_answer(found,n,stay,more,one,two)

def fields_started(go: Bool, +n: Nat, +v: S.Value, +h: S.Value, +xs: List<&2,List<&2,Nat>>, +j: Nat, +all: V.Yes(L.inside(n,xs)), +count: L.Counted(n,xs),
            ok: {S.choose(S.bit(go),h,S.bit(True{})) == S.bit(True{}) : S.Value}, more: {h == S.bit(True{}) : S.Value} -> Listed(v,n)) ->
  Listed(S.choose(S.bit(go),v,S.Good{S.Pair{S.Table{xs},S.Word{j}}}),n):
  match go:
    case True{}: more(ok)
    case False{}: (xs,(j,({==},(all,count))))

def fields_tested(w: Bool, +h: S.Value, ok: {S.choose(S.bit(Bool.not(w)),S.bit(False{}),h) == S.bit(True{}) : S.Value}) -> V.Yes(w) & {h == S.bit(True{}) : S.Value}:
  match w:
    case True{}: ({==},ok)
    case False{}: Empty.absurd(V.Yes(False{}) & {h == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),ok))

def loop(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value, +j: Nat) -> S.Value:
  M.loop2_2(m,record(ps,ts,hs),ty,S.table(xs),at,t,S.word(j))

def Good(+n: Nat, +xs: List<&2,List<&2,Nat>>) -> Type:
  V.Yes(L.inside(n,xs)) & L.Counted(n,xs)

def fresh(+n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +small: K.Clear(n), +all: V.Yes(L.inside(n,xs)), +count: L.Counted(n,xs),
          +low: V.Yes(Cmp.is_lt(Z.compare(wide(x),n))),
          both: {Cmp.is_lt(Z.compare32(x,0n)) == False{} : Bool} & {S.seen(L.names(K.skip(xs,0n)),wide(x)) == False{} : Bool}) -> Good(n,fields_push(xs,wide(x))):
  (plus,free) = both
  pushed(n,xs,wide(x),all,count,row(x,n,small,plus,low),free)

def fields_chosen(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value,
           +j: Nat, +x: Nat, +y: Nat, +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs),
           both: V.Yes(Cmp.is_lt(Z.compare(wide(x),S.rows(ts)))) & {follow(m,ps,ts,hs,S.word(wide(y))) == S.bit(True{}) : S.Value},
           stay: {follow(m,ps,ts,hs,S.word(wide(y))) == S.bit(True{}) : S.Value} -> Listed(loop(m,ps,ts,hs,ty,xs,at,t,wide(y)),S.rows(ts)),
           more: {follow(m,ps,ts,hs,S.word(wide(y))) == S.bit(True{}) : S.Value} -> Good(S.rows(ts),fields_push(xs,wide(x))) ->
             Listed(loop(m,ps,ts,hs,ty,fields_push(xs,wide(x)),at,t,wide(y)),S.rows(ts))) ->
  Listed(fields_field(m,ps,ts,hs,ty,xs,at,t,S.word(j),S.word(x),S.word(y)),S.rows(ts)):
  (+low,+rest) = both
  +n = S.rows(ts)
  +neg = Cmp.is_lt(Z.compare32(x,0n))
  +r = record(ps,ts,hs)
  fields_kept(K.found(neg,xs,0n,wide(x)),n,M.loop2_3(1n+n,r,ty,S.table(xs),at,t,S.word(j),S.word(x),S.bit(neg),S.word(0n)),
    loop(m,ps,ts,hs,ty,xs,at,t,wide(y)),loop(m,ps,ts,hs,ty,fields_push(xs,wide(x)),at,t,wide(y)),
    Equal.trans(S.Value,M.loop2_3(1n+n,r,ty,S.table(xs),at,t,S.word(j),S.word(x),S.bit(neg),S.word(0n)),
      K.look(1n+n,xs,S.word(wide(x)),S.bit(neg),S.word(0n)),S.bit(K.found(neg,xs,0n,wide(x))),
      second_look(1n+n,r,ty,xs,at,t,S.word(j),S.word(x),S.bit(neg),S.word(0n)),K.looks(n,xs,wide(x),neg,0n,n,small,count,{==})),
    stay(rest),+no => more(rest,fresh(n,xs,x,small,all,count,low,either(neg,S.seen(L.names(K.skip(xs,0n)),wide(x)),no))))

def Holds(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, inside: Bool, +x: Nat, +y: Nat) -> Type:
  +inside = inside
  {S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.within(inside,S.word(x))),S.length(S.table(ts)))),S.bit(False{}),
    S.bind(S.widen32(S.within(inside,S.word(y))),+j => follow(m,ps,ts,hs,j))) == S.bit(True{}) : S.Value}

def loaded(inside: Bool, +m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value,
           +j: Nat, +x: Nat, +y: Nat, +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs),
           ok: Holds(m,ps,ts,hs,inside,x,y),
           stay: {follow(m,ps,ts,hs,S.word(wide(y))) == S.bit(True{}) : S.Value} -> Listed(loop(m,ps,ts,hs,ty,xs,at,t,wide(y)),S.rows(ts)),
           more: {follow(m,ps,ts,hs,S.word(wide(y))) == S.bit(True{}) : S.Value} -> Good(S.rows(ts),fields_push(xs,wide(x))) ->
             Listed(loop(m,ps,ts,hs,ty,fields_push(xs,wide(x)),at,t,wide(y)),S.rows(ts))) ->
  Listed(fields_field(m,ps,ts,hs,ty,xs,at,t,S.word(j),S.within(inside,S.word(x)),S.within(inside,S.word(y))),S.rows(ts)):
  match inside:
    case False{}: Empty.absurd(Listed(S.Fault{},S.rows(ts)),Tk.yes(S.Fault{},ok))
    case True{}: fields_chosen(m,ps,ts,hs,ty,xs,at,t,j,x,y,small,all,count,
      fields_tested(Cmp.is_lt(Z.compare(wide(x),S.rows(ts))),follow(m,ps,ts,hs,S.word(wide(y))),ok),stay,more)

def fields_opened(+n: Nat, +xs: List<&2,List<&2,Nat>>, +v: S.Value, good: Good(n,xs), go: @+all: V.Yes(L.inside(n,xs)) -> @+count: L.Counted(n,xs) -> Listed(v,n)) -> Listed(v,n):
  (+all,+count) = good
  go(all,count)

# The loop over the fields of one type.
def fields(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value, +j: Nat,
           +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs),
           ok: {follow(k,ps,ts,hs,S.word(j)) == S.bit(True{}) : S.Value}) -> Listed(loop(k,ps,ts,hs,ty,xs,at,t,j),S.rows(ts)):
  match k:
    case 0n: Empty.absurd(Listed(S.Fault{},S.rows(ts)),Tk.yes(S.Fault{},ok))
    case 1n+ +m:
      +n = S.rows(ts)
      +inside = Nat.is_lt(j,S.rows(ps))
      +x = S.cell(S.row_at(ps,j),10n)
      +y = S.cell(S.row_at(ps,j),6n)
      +w = fields_push(xs,wide(x))
      +h = S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.within(inside,S.word(x))),S.length(S.table(ts)))),S.bit(False{}),
        S.bind(S.widen32(S.within(inside,S.word(y))),+j => follow(m,ps,ts,hs,j)))
      fields_started(Cmp.is_ge(Z.compare(j,0n)),n,fields_field(m,ps,ts,hs,ty,xs,at,t,S.word(j),S.within(inside,S.word(x)),S.within(inside,S.word(y))),h,xs,j,all,count,ok,
        +yes => loaded(inside,m,ps,ts,hs,ty,xs,at,t,j,x,y,small,all,count,yes,
          +go => fields(m,ps,ts,hs,ty,xs,at,t,wide(y),small,all,count,go),
          +go => good => fields_opened(n,w,loop(m,ps,ts,hs,ty,w,at,t,wide(y)),good,
            +a => +c => fields(m,ps,ts,hs,ty,w,at,t,wide(y),small,a,c,go))))

def Both(+v: S.Value, +h: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value} & {h == S.bit(True{}) : S.Value}

def broken(+v: S.Value, +h: S.Value, bad: Empty) -> Both(v,h):
  Empty.absurd(Both(v,h),bad)

# Both parts of a condition hold.
def split(v: S.Value, +h: S.Value, ok: {S.choose(v,h,S.bit(False{})) == S.bit(True{}) : S.Value}) -> Both(v,h):
  match v:
    case S.Good{S.Bit{True{}}}: ({==},ok)
    case S.Good{S.Bit{False{}}}: broken(S.bit(False{}),h,Tk.yes(S.bit(False{}),ok))
    case S.Fault{}: broken(S.Fault{},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Word{+a}}: broken(S.Good{S.Word{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Limit{+a,+b}}: broken(S.Good{S.Limit{a,b}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Power{+a}}: broken(S.Good{S.Power{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Flags{+a}}: broken(S.Good{S.Flags{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Int{+a,+b}}: broken(S.Good{S.Int{a,b}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Float{+a,+b}}: broken(S.Good{S.Float{a,b}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.View{+a,+b,+c}}: broken(S.Good{S.View{a,b,c}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Pair{+a,+b}}: broken(S.Good{S.Pair{a,b}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Buffer{+a,+b}}: broken(S.Good{S.Buffer{a,b}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Table{+a}}: broken(S.Good{S.Table{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Row{+a}}: broken(S.Good{S.Row{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.PendingRow{+a}}: broken(S.Good{S.PendingRow{a}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.EmptyRecord{}}: broken(S.Good{S.EmptyRecord{}},h,Tk.yes(S.Fault{},ok))
    case S.Good{S.Field{+a,+b,+c}}: broken(S.Good{S.Field{a,b,c}},h,Tk.yes(S.Fault{},ok))

def list_left(+v: S.Value, +h: S.Value, ok: Both(v,h)) -> {v == S.bit(True{}) : S.Value}:
  (a,b) = ok
  a

def list_right(+v: S.Value, +h: S.Value, ok: Both(v,h)) -> {h == S.bit(True{}) : S.Value}:
  (a,b) = ok
  b

# Every number up to a small one is small.
def part(+a: Nat, +b: Nat, +n: Nat, small: K.Clear(n), sum: {Nat.add(a,b) == n : Nat}) -> K.Clear(a):
  Q.clear(63n,a,A.first_addend(a,b,Z.weight(63n),Count.bounded(Nat.add(a,b),
    %Equal.sym(Nat,Nat.add(a,b),n,sum) : K.Clear(_)
    small)))

def Fits(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: Nat) -> Data:
  {fit(ps,ts,hs,S.word(i)) == S.bit(True{}) : S.Value}

def list_low(+i: Nat, +n: Nat, +small: K.Clear(n), sum: K.Clear(i), below: V.Yes(Nat.is_lt(i,n))) -> {Cmp.is_lt(Z.compare(i,n)) == True{} : Bool}:
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),K.signed(i,n,sum,small)) : {Cmp.is_lt(_) == True{} : Bool}
  below

def fewer(+i: Nat, +d: Nat, +n: Nat, below: V.Yes(Nat.is_lt(Nat.add(i,d),n))) -> V.Yes(Nat.is_lt(i,n)):
  match i d n:
    case 0n _ 0n: Empty.absurd(V.Yes(False{}),V.never(K.nothing(Nat.add(0n,d),below)))
    case 0n _ 1n+_: {==}
    case 1n+ +j _ 0n: Empty.absurd(V.Yes(False{}),V.never(below))
    case 1n+ +j _ 1n+ +m: fewer(j,d,m,below)

def list_started(c: Bool, +v: S.Value, +h: S.Value, on: V.Yes(c), ok: {S.choose(S.bit(c),S.choose(v,h,S.bit(False{})),S.bit(True{})) == S.bit(True{}) : S.Value}) -> Both(v,h):
  match c:
    case True{}: split(v,h,ok)
    case False{}: broken(v,h,V.never(on))

def list_onward(+r: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: Nat, same: {K.next(i) == S.word(Nat.add(i,1n)) : S.Value},
           ok: {S.bind(K.next(i),+i => rounds(r,ps,ts,hs,i)) == S.bit(True{}) : S.Value}) -> {rounds(r,ps,ts,hs,S.word(Nat.add(i,1n))) == S.bit(True{}) : S.Value}:
  %same : {S.bind(_,+i => rounds(r,ps,ts,hs,i)) == S.bit(True{}) : S.Value}
  ok

def Next(+i: Nat, +r: Nat, +n: Nat) -> Type:
  K.Ahead(r,i,n)

def exact(+i: Nat, +r: Nat, +n: Nat, a: K.Ahead(r,i,n)) -> {K.next(i) == S.word(Nat.add(i,1n)) : S.Value}:
  (p,q) = a
  q

def sums(+i: Nat, +r: Nat, +n: Nat, a: K.Ahead(r,i,n)) -> {Nat.add(Nat.add(i,1n),r) == n : Nat}:
  (p,q) = a
  p

# The condition on all types gives the condition on each one.
def fact(rest: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: Nat, d: Nat, +small: K.Clear(S.rows(ts)), +sum: {Nat.add(i,rest) == S.rows(ts) : Nat},
         +ok: {rounds(1n+rest,ps,ts,hs,S.word(i)) == S.bit(True{}) : S.Value}, +below: V.Yes(Nat.is_lt(Nat.add(i,d),S.rows(ts)))) -> Fits(ps,ts,hs,Nat.add(i,d)):
  match rest d:
    case 0n +e: Empty.absurd(Fits(ps,ts,hs,Nat.add(i,e)),K.stuck(i,S.rows(ts),N.below(i,S.rows(ts),L.truth(Nat.is_lt(i,S.rows(ts)),fewer(i,e,S.rows(ts),below))),sum))
    case 1n+ +r 0n:
      +n = S.rows(ts)
      +h = S.bind(K.next(i),+i => rounds(1n+r,ps,ts,hs,i))
      %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : Fits(ps,ts,hs,_)
      list_left(fit(ps,ts,hs,S.word(i)),h,list_started(Cmp.is_lt(Z.compare(i,n)),fit(ps,ts,hs,S.word(i)),h,list_low(i,n,small,part(i,1n+r,n,small,sum),fewer(i,0n,n,below)),ok))
    case 1n+ +r 1n+ +e:
      +n = S.rows(ts)
      +h = S.bind(K.next(i),+i => rounds(1n+r,ps,ts,hs,i))
      %Count.shift(i,e) : Fits(ps,ts,hs,_)
      fact(r,ps,ts,hs,Nat.add(i,1n),e,small,sums(i,r,n,K.ahead(r,i,n,small,sum)),
        list_onward(1n+r,ps,ts,hs,i,exact(i,r,n,K.ahead(r,i,n,small,sum)),
          list_right(fit(ps,ts,hs,S.word(i)),h,list_started(Cmp.is_lt(Z.compare(i,n)),fit(ps,ts,hs,S.word(i)),h,list_low(i,n,small,part(i,1n+r,n,small,sum),fewer(i,1n+e,n,below)),ok))),
        %Equal.sym(Nat,Nat.add(Nat.add(i,1n),e),Nat.add(i,1n+e),Count.shift(i,e)) : V.Yes(Nat.is_lt(_,n))
        below)

# What the condition on a type says once its row is known.
def Rules(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>) -> Type:
  +k = S.cell(t,0n)
  (V.Yes(Nat.is_eq(k,5n)) -> V.Yes(Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts))))) &
  (V.Yes(Bool.or(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),Nat.is_eq(k,13n))) -> {follow(1n+S.rows(ps),ps,ts,hs,S.word(S.cell(t,4n))) == S.bit(True{}) : S.Value})

def list_typed(inside: Bool, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>) -> S.Value:
  +inside = inside
  +kind = S.within(inside,S.word(S.cell(t,0n)))
  +link = S.within(inside,S.word(S.cell(t,4n)))
  S.binary(S.And{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},kind,S.word(5n)),
      S.binary(S.SignedLt{},S.Exact{},S.within(inside,S.word(S.cell(t,1n))),S.length(S.table(ts)))),
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(8n)),S.binary(S.Eq{},S.Exact{},kind,S.word(9n))),
        S.binary(S.Eq{},S.Exact{},kind,S.word(13n))),
      S.seq(link,follow(1n+S.rows(ps),ps,ts,hs,link)),S.bit(True{})))

def known(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat, +in: V.Yes(Nat.is_lt(x,S.rows(ts))), ok: Fits(ps,ts,hs,x)) ->
  {list_typed(True{},ps,ts,hs,S.row_at(ts,x)) == S.bit(True{}) : S.Value}:
  %in : {list_typed(_,ps,ts,hs,S.row_at(ts,x)) == S.bit(True{}) : S.Value}
  ok

def halves(x: Bool, lt: Bool, +y: S.Value,
           ok: {S.binary(S.And{},S.Exact{},S.choose(S.bit(Bool.not(x)),S.bit(True{}),S.bit(lt)),y) == S.bit(True{}) : S.Value}) ->
  V.Yes(Bool.or(Bool.not(x),lt)) & {S.choose(S.bit(True{}),y,S.bit(False{})) == S.bit(True{}) : S.Value}:
  match x lt:
    case False{} _: ({==},ok)
    case True{} True{}: ({==},ok)
    case True{} False{}: Empty.absurd(V.Yes(False{}) & {S.choose(S.bit(True{}),y,S.bit(False{})) == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),ok))

def implied(x: Bool, lt: Bool, some: V.Yes(Bool.or(Bool.not(x),lt)), on: V.Yes(x)) -> V.Yes(lt):
  match x lt:
    case _ True{}: {==}
    case True{} False{}: some
    case False{} False{}: on

def list_tested(x: Bool, lt: Bool, +y: S.Value, ok: V.Yes(Bool.or(Bool.not(x),lt)) & {y == S.bit(True{}) : S.Value}, on: V.Yes(x)) -> V.Yes(lt):
  (a,b) = ok
  implied(x,lt,a,on)

def list_chosen(a: Bool, b: Bool, d: Bool, +h: S.Value,
           ok: {S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(d)),h,S.bit(True{})) == S.bit(True{}) : S.Value},
           on: V.Yes(Bool.or(Bool.or(a,b),d))) -> {h == S.bit(True{}) : S.Value}:
  match a b d:
    case True{} _ _: ok
    case False{} True{} _: ok
    case False{} False{} True{}: ok
    case False{} False{} False{}: Empty.absurd({h == S.bit(True{}) : S.Value},V.never(on))

def list_second(+x: Bool, +y: S.Value, ok: V.Yes(x) & {y == S.bit(True{}) : S.Value}) -> {y == S.bit(True{}) : S.Value}:
  (a,b) = ok
  b

def links(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.bit(Nat.is_eq(S.cell(t,0n),8n)),S.bit(True{}),S.bit(Nat.is_eq(S.cell(t,0n),9n))),S.bit(Nat.is_eq(S.cell(t,0n),13n))),
    follow(1n+S.rows(ps),ps,ts,hs,S.word(S.cell(t,4n))),S.bit(True{}))

def list_parts(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, ok: {list_typed(True{},ps,ts,hs,t) == S.bit(True{}) : S.Value}) ->
  V.Yes(Bool.or(Bool.not(Nat.is_eq(S.cell(t,0n),5n)),Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts))))) & {links(ps,ts,hs,t) == S.bit(True{}) : S.Value}:
  halves(Nat.is_eq(S.cell(t,0n),5n),Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts))),links(ps,ts,hs,t),ok)

# An array's element is a row, and the fields of a record lead to rows.
def list_element(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, ok: {list_typed(True{},ps,ts,hs,t) == S.bit(True{}) : S.Value},
            on: V.Yes(Nat.is_eq(S.cell(t,0n),5n))) -> V.Yes(Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts)))):
  list_tested(Nat.is_eq(S.cell(t,0n),5n),Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts))),links(ps,ts,hs,t),list_parts(ps,ts,hs,t,ok),on)

def members(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, ok: {list_typed(True{},ps,ts,hs,t) == S.bit(True{}) : S.Value},
            on: V.Yes(Bool.or(Bool.or(Nat.is_eq(S.cell(t,0n),8n),Nat.is_eq(S.cell(t,0n),9n)),Nat.is_eq(S.cell(t,0n),13n)))) ->
  {follow(1n+S.rows(ps),ps,ts,hs,S.word(S.cell(t,4n))) == S.bit(True{}) : S.Value}:
  list_chosen(Nat.is_eq(S.cell(t,0n),8n),Nat.is_eq(S.cell(t,0n),9n),Nat.is_eq(S.cell(t,0n),13n),follow(1n+S.rows(ps),ps,ts,hs,S.word(S.cell(t,4n))),
    list_second(Bool.or(Bool.not(Nat.is_eq(S.cell(t,0n),5n)),Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts)))),links(ps,ts,hs,t),list_parts(ps,ts,hs,t,ok)),on)

def Answer(+v: S.Value) -> Type:
  &b: Bool -> {v == S.bit(b) : S.Value}

def list_rest(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value) -> S.Value:
  M.loop2_0(m,record(ps,ts,hs),ty,S.table(xs),at)

def list_array(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value) -> S.Value:
  keep(M.loop2_1(1n+S.rows(ts),record(ps,ts,hs),ty,S.table(xs),at,t,S.bit(False{}),S.word(0n)),list_rest(m,ps,ts,hs,ty,xs,at),
    S.bind(S.apply(~S.push_row,S.table(xs),S.apply(~S.row_cell,S.member(t,1n),S.Good{S.PendingRow{Nil{}}})),+w => M.loop2_0(m,record(ps,ts,hs),ty,w,at)))

def after(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +at: S.Value, v: S.Value) -> S.Value:
  S.bind(v,+v => S.bind(S.first(v),+w => S.bind(S.second(v),+u => M.loop2_0(m,record(ps,ts,hs),ty,w,at))))

def list_product(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value) -> S.Value:
  S.bind(S.member(t,4n),+l => after(m,ps,ts,hs,ty,at,M.loop2_2(1n+S.rows(ps),record(ps,ts,hs),ty,S.table(xs),at,t,l)))

def list_kind(+t: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(n))

def list_visit(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: S.Value, +t: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},list_kind(t,6n),S.binary(S.And{},S.Exact{},list_kind(t,7n),S.binary(S.SignedLt{},S.Exact{},S.member(t,11n),S.word(0n)))),S.bit(True{}),
    S.choose(S.binary(S.And{},S.Exact{},list_kind(t,5n),S.binary(S.SignedGe{},S.Exact{},S.member(t,1n),S.word(0n))),list_array(m,ps,ts,hs,ty,xs,at,t),
      S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},list_kind(t,8n),list_kind(t,9n)),list_kind(t,13n)),list_product(m,ps,ts,hs,ty,xs,at,t),list_rest(m,ps,ts,hs,ty,xs,at))))

def list_turn(c: Bool, inside: Bool, +m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +x: Nat, at: S.Value) -> S.Value:
  S.choose(S.bit(c),S.bind(S.apply(~S.index,S.table(ts),S.within(inside,S.word(x))),+t => S.bind(at,+at => list_visit(m,ps,ts,hs,ty,xs,at,t))),S.bit(False{}))

def list_shape(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: Nat) ->
  {M.loop2_0(1n+m,record(ps,ts,hs),ty,S.table(xs),S.word(at)) ==
   list_turn(Cmp.is_lt(Z.compare(at,S.rows(xs))),Nat.is_lt(at,S.rows(xs)),m,ps,ts,hs,ty,xs,S.cell(S.row_at(xs,at),0n),K.next(at)) : S.Value}:
  {==}

def yes() -> Answer(S.bit(True{})):
  (True{},{==})

def finish(+v: S.Value, +w: S.Value, same: {v == w : S.Value}, a: Answer(w)) -> Answer(v):
  %Equal.sym(S.Value,v,w,same) : Answer(_)
  a

# The three tests on the type decide which part answers.
def list_slices(a: Bool, b: Bool, c: Bool, +v: S.Value, no: Answer(v)) -> Answer(S.choose(S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(c),S.bit(False{}))),S.bit(True{}),v)):
  match a b c:
    case True{} _ _: yes()
    case False{} True{} True{}: yes()
    case False{} True{} False{}: no
    case False{} False{} _: no

def list_arrays(a: Bool, b: Bool, +v: S.Value, +w: S.Value, one: V.Yes(a) -> V.Yes(b) -> Answer(v), no: Answer(w)) ->
  Answer(S.choose(S.choose(S.bit(a),S.bit(b),S.bit(False{})),v,w)):
  match a b:
    case True{} True{}: one({==},{==})
    case True{} False{}: no
    case False{} _: no

def list_products(a: Bool, b: Bool, c: Bool, +v: S.Value, +w: S.Value, one: V.Yes(Bool.or(Bool.or(a,b),c)) -> Answer(v), no: Answer(w)) ->
  Answer(S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(c)),v,w)):
  match a b c:
    case True{} _ _: one({==})
    case False{} True{} _: one({==})
    case False{} False{} True{}: one({==})
    case False{} False{} False{}: no

def picked(found: Bool, +stay: S.Value, +more: S.Value, one: Answer(stay), two: {found == False{} : Bool} -> Answer(more)) ->
  Answer(S.choose(S.invert(S.bit(found)),more,stay)):
  match found:
    case True{}: one
    case False{}: two({==})

def list_kept(+found: Bool, +s: S.Value, +stay: S.Value, +more: S.Value, same: {s == S.bit(found) : S.Value}, one: Answer(stay),
         two: {found == False{} : Bool} -> Answer(more)) -> Answer(keep(s,stay,more)):
  %Equal.sym(S.Value,s,S.bit(found),same) : Answer(keep(_,stay,more))
  picked(found,stay,more,one,two)

def leaves(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +at: S.Atom, +v: S.Value, listed: Listed(v,S.rows(ts)),
           go: @+ys: List<&2,List<&2,Nat>> -> Good(S.rows(ts),ys) -> Answer(list_rest(m,ps,ts,hs,ty,ys,S.Good{at}))) -> Answer(after(m,ps,ts,hs,ty,S.Good{at},v)):
  (+ys,tail) = listed
  (+j,both) = tail
  (same,good) = both
  %Equal.sym(S.Value,v,S.Good{S.Pair{S.Table{ys},S.Word{j}}},same) : Answer(after(m,ps,ts,hs,ty,S.Good{at},_))
  go(ys,good)

def Rest(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  Answer(list_rest(m,ps,ts,hs,ty,xs,S.word(i)))

def nested(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +i: Nat, +t: List<&2,Nat>,
           +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs), low: V.Yes(Cmp.is_lt(Z.compare(S.cell(t,1n),S.rows(ts)))),
           plus: V.Yes(Cmp.is_ge(Z.compare(S.cell(t,1n),0n))), stay: Rest(m,ps,ts,hs,ty,xs,i), more: Good(S.rows(ts),fields_push(xs,S.cell(t,1n))) -> Rest(m,ps,ts,hs,ty,fields_push(xs,S.cell(t,1n)),i)) ->
  Answer(list_array(m,ps,ts,hs,ty,xs,S.word(i),S.Good{S.Row{t}})):
  +n = S.rows(ts)
  +x = S.cell(t,1n)
  +r = record(ps,ts,hs)
  +s = M.loop2_1(1n+n,r,ty,S.table(xs),S.word(i),S.Good{S.Row{t}},S.bit(False{}),S.word(0n))
  list_kept(K.found(False{},xs,0n,x),s,list_rest(m,ps,ts,hs,ty,xs,S.word(i)),list_rest(m,ps,ts,hs,ty,fields_push(xs,x),S.word(i)),
    Equal.trans(S.Value,s,K.look(1n+n,xs,S.word(x),S.bit(False{}),S.word(0n)),S.bit(K.found(False{},xs,0n,x)),
      first_look(1n+n,r,ty,xs,S.word(i),S.Good{S.Row{t}},S.bit(False{}),S.word(0n)),K.looks(n,xs,x,False{},0n,n,small,count,{==})),
    stay,+no => more(pushed(n,xs,x,all,count,below(x,n,Count.sign(x,plus),small,low),no)))

def visited(+m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +i: Nat, +t: List<&2,Nat>,
            +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs), +ok: {list_typed(True{},ps,ts,hs,t) == S.bit(True{}) : S.Value},
            one: Rest(m,ps,ts,hs,ty,xs,i), two: Good(S.rows(ts),fields_push(xs,S.cell(t,1n))) -> Rest(m,ps,ts,hs,ty,fields_push(xs,S.cell(t,1n)),i),
            three: @+ys: List<&2,List<&2,Nat>> -> Good(S.rows(ts),ys) -> Rest(m,ps,ts,hs,ty,ys,i), four: Rest(m,ps,ts,hs,ty,xs,i)) ->
  Answer(list_visit(m,ps,ts,hs,ty,xs,S.word(i),S.Good{S.Row{t}})):
  +k = S.cell(t,0n)
  +row : S.Value = S.Good{S.Row{t}}
  +last = list_rest(m,ps,ts,hs,ty,xs,S.word(i))
  +w = S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},list_kind(row,8n),list_kind(row,9n)),list_kind(row,13n)),list_product(m,ps,ts,hs,ty,xs,S.word(i),row),last)
  list_slices(Nat.is_eq(k,6n),Nat.is_eq(k,7n),Cmp.is_lt(Z.compare(S.cell(t,11n),0n)),
    S.choose(S.binary(S.And{},S.Exact{},list_kind(row,5n),S.binary(S.SignedGe{},S.Exact{},S.member(row,1n),S.word(0n))),list_array(m,ps,ts,hs,ty,xs,S.word(i),row),w),
    list_arrays(Nat.is_eq(k,5n),Cmp.is_ge(Z.compare(S.cell(t,1n),0n)),list_array(m,ps,ts,hs,ty,xs,S.word(i),row),w,
      +is5 => +plus => nested(m,ps,ts,hs,ty,xs,i,t,small,all,count,list_element(ps,ts,hs,t,ok,is5),plus,one,two),
      list_products(Nat.is_eq(k,8n),Nat.is_eq(k,9n),Nat.is_eq(k,13n),list_product(m,ps,ts,hs,ty,xs,S.word(i),row),last,
        +on => leaves(m,ps,ts,hs,ty,S.Word{i},loop(1n+S.rows(ps),ps,ts,hs,ty,xs,S.word(i),row,S.cell(t,4n)),
          fields(1n+S.rows(ps),ps,ts,hs,ty,xs,S.word(i),row,S.cell(t,4n),small,all,count,members(ps,ts,hs,t,ok,on)),three),four)))

# The entry of the list is a row, and the next position is exact.
def reads(inside: Bool, here: Bool, +m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, +at: S.Value,
          +low: V.Yes(Nat.is_lt(x,S.rows(ts))), on: V.Yes(inside), same: {at == S.word(i) : S.Value}, a: Answer(list_visit(m,ps,ts,hs,ty,xs,S.word(i),S.Good{S.Row{S.row_at(ts,x)}}))) ->
  Answer(list_turn(True{},inside,m,ps,ts,hs,ty,xs,x,at)):
  match inside:
    case True{}:
      %Equal.sym(S.Value,at,S.word(i),same) : Answer(list_turn(True{},True{},m,ps,ts,hs,ty,xs,x,_))
      %Equal.sym(Bool,Nat.is_lt(x,S.rows(ts)),True{},low) :
        Answer(S.bind(S.within(_,S.Good{S.Row{S.row_at(ts,x)}}),+t => list_visit(m,ps,ts,hs,ty,xs,S.word(i),t)))
      a
    case False{}: Empty.absurd(Answer(list_turn(True{},False{},m,ps,ts,hs,ty,xs,x,at)),V.never(on))

def stepped(c: Bool, +inside: Bool, +m: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +x: Nat, +at: S.Value,
            go: V.Yes(c) -> Answer(list_turn(True{},inside,m,ps,ts,hs,ty,xs,x,at))) -> Answer(list_turn(c,inside,m,ps,ts,hs,ty,xs,x,at)):
  match c:
    case True{}: go({==})
    case False{}: (False{},{==})

# The position is below the length in both comparisons.
def listed(+at: Nat, +xs: List<&2,List<&2,Nat>>, +n: Nat, +one: K.Clear(at), +two: K.Clear(S.rows(xs)), on: V.Yes(Cmp.is_lt(Z.compare(at,S.rows(xs))))) ->
  V.Yes(Nat.is_lt(at,S.rows(xs))):
  below(at,S.rows(xs),one,two,on)

def again(+n: Nat, +xs: List<&2,List<&2,Nat>>, +v: S.Value, good: Good(n,xs), go: @+all: V.Yes(L.inside(n,xs)) -> @+count: L.Counted(n,xs) -> Answer(v)) -> Answer(v):
  (+all,+count) = good
  go(all,count)

# The loop over the list always gives an answer.
def answers(todo: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Value, +xs: List<&2,List<&2,Nat>>, +at: Nat,
            +small: K.Clear(S.rows(ts)), +all: V.Yes(L.inside(S.rows(ts),xs)), +count: L.Counted(S.rows(ts),xs), +sum: {Nat.add(at,todo) == S.rows(ts) : Nat},
            +ok: {rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)) == S.bit(True{}) : S.Value}) -> Answer(list_rest(1n+todo,ps,ts,hs,ty,xs,S.word(at))):
  match todo:
    case 0n:
      +n = S.rows(ts)
      +c = Cmp.is_lt(Z.compare(at,S.rows(xs)))
      +inside = Nat.is_lt(at,S.rows(xs))
      +x = S.cell(S.row_at(xs,at),0n)
      +a = part(at,0n,n,small,sum)
      +z = part(S.rows(xs),PB.available(n,L.names(xs)),n,small,count)
      stepped(c,inside,0n,ps,ts,hs,ty,xs,x,K.next(at),+on =>
        Empty.absurd(Answer(list_turn(True{},inside,0n,ps,ts,hs,ty,xs,x,K.next(at))),K.stuck(at,n,K.reach(n,xs,at,listed(at,xs,n,a,z,on),count),sum)))
    case 1n+ +r:
      +n = S.rows(ts)
      +c = Cmp.is_lt(Z.compare(at,S.rows(xs)))
      +inside = Nat.is_lt(at,S.rows(xs))
      +x = S.cell(S.row_at(xs,at),0n)
      +a = part(at,1n+r,n,small,sum)
      +z = part(S.rows(xs),PB.available(n,L.names(xs)),n,small,count)
      +i = Nat.add(at,1n)
      +t = S.row_at(ts,x)
      +w = fields_push(xs,S.cell(t,1n))
      +h = sums(at,r,n,K.ahead(r,at,n,small,sum))
      stepped(c,inside,1n+r,ps,ts,hs,ty,xs,x,K.next(at),+on =>
        +here = listed(at,xs,n,a,z,on)
        +low = L.entry(xs,n,at,here,all)
        reads(inside,True{},1n+r,ps,ts,hs,ty,xs,x,i,K.next(at),low,here,exact(at,r,n,K.ahead(r,at,n,small,sum)),
          visited(1n+r,ps,ts,hs,ty,xs,i,t,small,all,count,known(ps,ts,hs,x,low,fact(n,ps,ts,hs,0n,x,small,{==},ok,low)),
            answers(r,ps,ts,hs,ty,xs,i,small,all,count,h,ok),
            good => again(n,w,list_rest(1n+r,ps,ts,hs,ty,w,S.word(i)),good,+p => +q => answers(r,ps,ts,hs,ty,w,i,small,p,q,h,ok)),
            +ys => good => again(n,ys,list_rest(1n+r,ps,ts,hs,ty,ys,S.word(i)),good,+p => +q => answers(r,ps,ts,hs,ty,ys,i,small,p,q,h,ok)),
            answers(r,ps,ts,hs,ty,xs,i,small,all,count,h,ok))))

def ranged(a: Bool, b: Bool, +y: S.Value, ok: {S.binary(S.And{},S.Exact{},S.choose(S.bit(a),S.bit(b),S.bit(False{})),y) == S.bit(True{}) : S.Value}) ->
  V.Yes(a) & (V.Yes(b) & {y == S.bit(True{}) : S.Value}):
  match a b:
    case True{} True{}: ({==},({==},list_right(S.bit(True{}),y,split(S.bit(True{}),y,ok))))
    case True{} False{}: Empty.absurd(V.Yes(True{}) & (V.Yes(False{}) & {y == S.bit(True{}) : S.Value}),Tk.yes(S.bit(False{}),ok))
    case False{} +b: Empty.absurd(V.Yes(False{}) & (V.Yes(b) & {y == S.bit(True{}) : S.Value}),Tk.yes(S.bit(False{}),ok))

# A length above a number without a sign bit has none itself.
def upper(+x: Nat, +n: Nat, sign: Bool, +top: {Z.high(63n,n) == sign : Bool}, +one: K.Clear(x), on: V.Yes(Cmp.is_lt(Z.compare(x,n)))) -> {sign == False{} : Bool}:
  match sign:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},V.never(
        %top : V.Yes(Cmp.is_lt(Z.order(False{},_,x,n)))
        %one : V.Yes(Cmp.is_lt(Z.order(_,Z.high(63n,n),x,n)))
        on))

def begin(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat, +small: K.Clear(S.rows(ts)), +low: V.Yes(Nat.is_lt(x,S.rows(ts))),
          +ok: {rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)) == S.bit(True{}) : S.Value}) -> Answer(list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))):
  answers(S.rows(ts),ps,ts,hs,S.word(x),[[x]],0n,small,L.both(Nat.is_lt(x,S.rows(ts)),True{},low,{==}),L.one(S.rows(ts),x,low),{==},ok)

def opening(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat, plus: V.Yes(Cmp.is_ge(Z.compare(x,0n))), +on: V.Yes(Cmp.is_lt(Z.compare(x,S.rows(ts)))),
            +all: {rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)) == S.bit(True{}) : S.Value}) -> Answer(list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))):
  +n = S.rows(ts)
  +one : K.Clear(x) = Count.sign(x,plus)
  +small : K.Clear(n) = upper(x,n,Z.high(63n,n),{==},one,on)
  begin(ps,ts,hs,x,small,below(x,n,one,small,on),all)

def unpacked(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat,
             ok: V.Yes(Cmp.is_ge(Z.compare(x,0n))) & (V.Yes(Cmp.is_lt(Z.compare(x,S.rows(ts)))) & {rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)) == S.bit(True{}) : S.Value})) ->
  Answer(list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))):
  (plus,tail) = ok
  (on,all) = tail
  opening(ps,ts,hs,x,plus,on,all)

def total(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat,
          ok: {G.eval(outer_guard(),G.Bind{4n,S.word(x),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Answer(list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))):
  +y = rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))
  unpacked(ps,ts,hs,x,ranged(Cmp.is_ge(Z.compare(x,0n)),Cmp.is_lt(Z.compare(x,S.rows(ts))),y,
    %allowed_whole(ps,ts,hs,x) : {_ == S.bit(True{}) : S.Value}
    ok))

def boolean(+v: S.Value, a: Answer(v)) -> (&b: Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>}):
  (+b,same) = a
  (b,%Equal.sym(S.Value,v,S.bit(b),same) : {S.predicate(_) == Some{b} : Maybe<&2,Bool>}
    {==})

# The parts of an expression.
def then(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,x}: x
    case G.If{_,x,_}: x
    case G.Expanded{G.Block{x}}: x
    case G.Block{x}: x
    case G.LimitedRows{_,_,x}: x
    case _: G.Abort{}

def else(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,x}: x
    case _: G.Abort{}

def given(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,x,_}: x
    case _: G.Abort{}

def asks(e: G.Expr) -> G.Expr:
  match e:
    case G.If{x,_,_}: x
    case _: G.Abort{}

def down(n: Nat, e: G.Expr) -> G.Expr:
  match n:
    case 0n: e
    case 1n+k: down(k,then(e))

def under(c: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.bind(c,f) == S.bind(c,g) : S.Value}:
  match c:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def branch(+c: S.Value, +a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, one: {a == x : S.Value}, two: {b == y : S.Value}) ->
  {S.choose(c,a,b) == S.choose(c,x,y) : S.Value}:
  %one : {S.choose(c,a,b) == S.choose(c,_,y) : S.Value}
  %two : {S.choose(c,a,b) == S.choose(c,a,_) : S.Value}
  {==}

# Two equal programs run alike. The programs are parameters here, so that a
# check does not have to run them to compare them.
def alike(+a: G.Expr, +b: G.Expr, +m: G.Env, +v: S.Value, same: {a == b : G.Expr}, ok: {G.execute(b,m,S.Exact{}) == v : S.Value}) -> {G.execute(a,m,S.Exact{}) == v : S.Value}:
  %Equal.sym(G.Expr,a,b,same) : {G.execute(_,m,S.Exact{}) == v : S.Value}
  ok

def raw() -> G.Expr:
  down(8n,C.body2())

def sizes(+rec: S.Atom) -> G.Env:
  G.Bind{6n,S.Good{rec},G.EmptyEnv{}}

def same_test() -> G.Expr:
  else(then(then(then(raw()))))

# The three loops over tables inside one round of the first loop.
def seek() -> G.Expr:
  down(8n,given(then(then(same_test()))))

def walk() -> G.Expr:
  down(7n,given(then(then(else(same_test())))))

def scan() -> G.Expr:
  down(10n,given(then(then(then(walk())))))

def base(+r: S.Value, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, e: G.Env) -> G.Env:
  G.Bind{9n,S.Good{at},G.Bind{8n,S.Good{xs},G.Bind{7n,S.Good{ty},G.Bind{6n,r,e}}}}

def same_next(+i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))

def strict1(+n: Nat, +r: S.Value, +ty: S.Value, +xs: S.Value, +at: S.Value, +t: S.Value, +b: S.Value, i: S.Value) ->
  {S.seq(i,M.loop2_1(n,r,ty,xs,at,t,b,i)) == M.loop2_1(n,r,ty,xs,at,t,b,i) : S.Value}:
  match n i:
    case _ S.Good{+a}: {==}
    case 0n S.Fault{}: {==}
    case 1n+k S.Fault{}: {==}

def round1(+xs: S.Value, +t: S.Value, +b: S.Value, +i: S.Value, +x: S.Value, +y: S.Value) -> S.Value:
  +v = S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n)))
  S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(xs)),S.seq(v,S.choose(S.binary(S.Eq{},S.Exact{},v,S.member(t,1n)),x,y)),b)

def env1(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +b: S.Atom, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{12n,i,G.Bind{11n,S.Good{b},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}}

def loop1(k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +b: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,seek()),env1(rec,ty,xs,at,t,b,i,e),S.Exact{}) ==
   M.loop2_1(k,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +r : S.Value = S.Good{rec}
      +j = same_next(i)
      +f : G.Env = G.Bind{13n,S.apply(~S.column,S.Good{xs},S.apply(~S.pair,i,S.word(0n))),env1(rec,ty,xs,at,t,b,i,e)}
      +g : G.Env = G.Bind{11n,S.bit(True{}),f}
      +left = G.execute(G.descend(1n+n,0n,seek()),env1(rec,ty,xs,at,t,b,i,e),S.Exact{})
      +x = M.loop2_1(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.bit(True{}),j)
      +y = M.loop2_1(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},j)
      %strict1(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.bit(True{}),j) : {left == round1(S.Good{xs},S.Good{t},S.Good{b},i,_,y) : S.Value}
      %strict1(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{b},j) : {left == round1(S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,x),_) : S.Value}
      %loop1(n,rec,ty,xs,at,t,S.Bit{True{}},j,g) : {left == round1(S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,_),S.seq(j,y)) : S.Value}
      %loop1(n,rec,ty,xs,at,t,b,j,f) :
        {left == round1(S.Good{xs},S.Good{t},S.Good{b},i,S.seq(j,G.execute(G.descend(n,0n,seek()),env1(rec,ty,xs,at,t,S.Bit{True{}},j,g),S.Exact{})),S.seq(j,_)) : S.Value}
      {==}

def strict3(+n: Nat, +r: S.Value, +ty: S.Value, +xs: S.Value, +at: S.Value, +t: S.Value, +j: S.Value, +c: S.Value, +b: S.Value, i: S.Value) ->
  {S.seq(i,M.loop2_3(n,r,ty,xs,at,t,j,c,b,i)) == M.loop2_3(n,r,ty,xs,at,t,j,c,b,i) : S.Value}:
  match n i:
    case _ S.Good{+a}: {==}
    case 0n S.Fault{}: {==}
    case 1n+k S.Fault{}: {==}

def round3(+xs: S.Value, +c: S.Value, +b: S.Value, +i: S.Value, +x: S.Value, +y: S.Value) -> S.Value:
  +v = S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n)))
  S.choose(S.binary(S.Lt{},S.Exact{},i,S.length(xs)),S.seq(v,S.choose(S.binary(S.Eq{},S.Exact{},v,S.widen32(c)),x,y)),b)

def env3(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{18n,i,G.Bind{17n,S.Good{b},G.Bind{16n,S.Good{c},G.Bind{15n,S.Good{j},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}}}}

def loop3(k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,scan()),env3(rec,ty,xs,at,t,j,c,b,i,e),S.Exact{}) ==
   M.loop2_3(k,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +r : S.Value = S.Good{rec}
      +o = same_next(i)
      +f : G.Env = G.Bind{19n,S.apply(~S.column,S.Good{xs},S.apply(~S.pair,i,S.word(0n))),env3(rec,ty,xs,at,t,j,c,b,i,e)}
      +g : G.Env = G.Bind{17n,S.bit(True{}),f}
      +left = G.execute(G.descend(1n+n,0n,scan()),env3(rec,ty,xs,at,t,j,c,b,i,e),S.Exact{})
      +x = M.loop2_3(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.bit(True{}),o)
      +y = M.loop2_3(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},o)
      %strict3(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.bit(True{}),o) : {left == round3(S.Good{xs},S.Good{c},S.Good{b},i,_,y) : S.Value}
      %strict3(n,r,S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},o) : {left == round3(S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,x),_) : S.Value}
      %loop3(n,rec,ty,xs,at,t,j,c,S.Bit{True{}},o,g) : {left == round3(S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,_),S.seq(o,y)) : S.Value}
      %loop3(n,rec,ty,xs,at,t,j,c,b,o,f) :
        {left == round3(S.Good{xs},S.Good{c},S.Good{b},i,S.seq(o,G.execute(G.descend(n,0n,scan()),env3(rec,ty,xs,at,t,j,c,S.Bit{True{}},o,g),S.Exact{})),S.seq(o,_)) : S.Value}
      {==}

# The loop over the fields, cut at each of its bindings.
def run(e: G.Expr, child: G.Expr, m: G.Env) -> S.Value:
  G.execute(G.plug(e,0n,child),m,S.Exact{})

def walks(+rec: S.Atom) -> G.Expr:
  G.unfold(16n,False{},walk(),sizes(rec))

def env2(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Value, e: G.Env) -> G.Env:
  G.Bind{15n,j,G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,at,e)}}

def link(+rec: S.Atom, +j: S.Atom) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(S.Good{rec},4n),S.apply(~S.pair,S.Good{j},S.word(6n))))

def same_onward(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Value, +at: S.Atom, +t: S.Atom, +j: S.Atom) -> S.Value:
  S.bind(link(rec,j),+j => M.loop2_2(n,S.Good{rec},S.Good{ty},xs,S.Good{at},S.Good{t},j))

def decide(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Value) -> S.Value:
  S.choose(S.invert(b),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),+w => same_onward(n,rec,ty,w,at,t,j)),
    same_onward(n,rec,ty,S.Good{xs},at,t,j))

def asked(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Value) -> S.Value:
  S.bind(M.loop2_3(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},b,S.word(0n)),+v => S.bind(v,+v => decide(n,rec,ty,xs,at,t,j,c,v)))

# The first bindings of an inner loop repeat the names around it.
def renames(names: List<&2,Nat>, e: G.Expr) -> G.Expr:
  match names:
    case Nil{}: e
    case +x <> rest: G.Let{x,G.Name{x},renames(rest,e)}

def same_answer() -> G.Expr:
  down(5n,walk())

def ask(e: G.Expr) -> G.Expr:
  G.Let{20n,renames([6n,7n,8n,9n,10n,15n,16n,17n],G.Let{18n,G.Integer{0n},G.Expanded{e}}),down(4n,walk())}

def Again(+d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +at: S.Atom, +t: S.Atom, +xs: S.Atom, +j: S.Value, +e: G.Env) -> Type:
  {G.execute(d,env2(rec,ty,xs,at,t,j,e),S.Exact{}) ==
   M.loop2_2(n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},j) : S.Value}

def seen(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, e: G.Env) -> G.Env:
  G.Bind{17n,S.Good{b},G.Bind{16n,S.Good{c},env2(rec,ty,xs,at,t,S.Good{j},e)}}

# After a search: a push or none, and the next field.
def decides(+d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +v: S.Atom, +w: S.Atom, +e: G.Env,
             one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e),
             two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(same_answer(),d,G.Bind{17n,S.Good{w},G.Bind{20n,S.Good{v},seen(rec,ty,xs,at,t,j,c,b,e)}}) == decide(n,rec,ty,xs,at,t,j,c,S.Good{w}) : S.Value}:
  +m : G.Env = G.Bind{17n,S.Good{w},G.Bind{20n,S.Good{v},seen(rec,ty,xs,at,t,j,c,b,e)}}
  +x = same_answer()
  branch(S.invert(S.Good{w}),run(then(x),d,m),run(else(x),d,m),
    S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),+w => same_onward(n,rec,ty,w,at,t,j)),
    same_onward(n,rec,ty,S.Good{xs},at,t,j),
    under(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(S.Good{c}),S.Good{S.PendingRow{Nil{}}})),
      +p => run(then(then(x)),d,G.Bind{8n,p,m}),+w => same_onward(n,rec,ty,w,at,t,j),
      +p => under(link(rec,j),+q => run(then(then(then(x))),d,G.Bind{15n,q,G.Bind{8n,S.Good{p},m}}),
        +j => M.loop2_2(n,S.Good{rec},S.Good{ty},S.Good{p},S.Good{at},S.Good{t},j),
        +q => two(p,q,G.Bind{15n,S.Good{q},G.Bind{8n,S.Good{p},m}}))),
    under(link(rec,j),+q => run(then(else(x)),d,G.Bind{15n,q,m}),+j => M.loop2_2(n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},j),
      +q => one(xs,q,G.Bind{15n,S.Good{q},m})))

def looked(+d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +e: G.Env,
             same: {G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),seen(rec,ty,xs,at,t,j,c,b,e)),S.Exact{}) ==
               M.loop2_3(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},S.word(0n)) : S.Value},
             one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e),
             two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(ask(f),d,seen(rec,ty,xs,at,t,j,c,b,e)) == asked(n,rec,ty,xs,at,t,j,c,S.Good{b}) : S.Value}:
  +m = seen(rec,ty,xs,at,t,j,c,b,e)
  +x = ask(f)
  %same : {run(x,d,m) == S.bind(_,+v => S.bind(v,+v => decide(n,rec,ty,xs,at,t,j,c,v))) : S.Value}
  under(G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),m),S.Exact{}),
    +v => run(then(x),d,G.Bind{20n,v,m}),+v => S.bind(v,+v => decide(n,rec,ty,xs,at,t,j,c,v)),
    +v => decides(d,n,rec,ty,xs,at,t,j,c,b,v,v,e,one,two))

# One round of the loop over the fields.
def same_field(e: G.Expr) -> G.Expr:
  G.If{asks(walk()),G.Let{16n,given(then(walk())),G.Let{17n,given(down(2n,walk())),ask(e)}},else(walk())}

def same_chosen(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Value, +b: S.Value) -> S.Value:
  S.bind(M.loop2_3(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},c,b,S.word(0n)),+v => S.bind(v,+v =>
    S.choose(S.invert(v),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.widen32(c),S.Good{S.PendingRow{Nil{}}})),+w => same_onward(n,rec,ty,w,at,t,j)),
      same_onward(n,rec,ty,S.Good{xs},at,t,j))))

def Looks(+f: G.Expr, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +c: S.Atom, +b: S.Atom, +m: G.Env) -> Type:
  {G.execute(f,env3(rec,ty,xs,at,t,j,c,b,S.word(0n),m),S.Exact{}) ==
   M.loop2_3(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j},S.Good{c},S.Good{b},S.word(0n)) : S.Value}

def level2(+d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +t: S.Atom, +j: S.Atom, +e: G.Env,
           look: @+c: S.Atom -> @+b: S.Atom -> @+m: G.Env -> Looks(f,rec,ty,xs,at,t,j,c,b,m),
           one: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e),
           two: @+xs: S.Atom -> @+j: S.Atom -> @+e: G.Env -> Again(d,n,rec,ty,at,t,xs,S.Good{j},e)) ->
  {run(same_field(f),d,env2(rec,ty,xs,at,t,S.Good{j},e)) == M.loop2_2(1n+n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j}) : S.Value}:
  +m = env2(rec,ty,xs,at,t,S.Good{j},e)
  +x = then(same_field(f))
  +c = S.apply(~S.column,S.member(S.Good{rec},4n),S.apply(~S.pair,S.Good{j},S.word(10n)))
  branch(S.binary(S.SignedGe{},S.Exact{},S.Good{j},S.word(0n)),run(x,d,m),S.Good{S.Pair{xs,j}},
    S.bind(c,+c => S.bind(S.binary(S.SignedLt32{},S.Exact{},c,S.word(0n)),+b => same_chosen(n,rec,ty,xs,at,t,j,c,b))),S.Good{S.Pair{xs,j}},
    under(c,+c => run(then(x),d,G.Bind{16n,c,m}),+c => S.bind(S.binary(S.SignedLt32{},S.Exact{},c,S.word(0n)),+b => same_chosen(n,rec,ty,xs,at,t,j,c,b)),
      +c => under(S.binary(S.SignedLt32{},S.Exact{},S.Good{c},S.word(0n)),+b => run(ask(f),d,G.Bind{17n,b,G.Bind{16n,S.Good{c},m}}),
        +b => same_chosen(n,rec,ty,xs,at,t,j,S.Good{c},b),
        +b => looked(d,f,n,rec,ty,xs,at,t,j,c,b,e,look(c,b,seen(rec,ty,xs,at,t,j,c,b,e)),one,two))),
    {==})

def codes2(+n: Nat, +rec: S.Atom) -> {G.descend(1n+n,0n,walks(rec)) == G.Block{G.plug(same_field(G.descend(S.visits(S.member(S.Good{rec},5n)),0n,scan())),0n,G.descend(n,0n,walks(rec)))} : G.Expr}:
  {==}

def loop2(k: Nat, +rec: S.Atom, +ty: S.Atom, +at: S.Atom, +t: S.Atom, +xs: S.Atom, j: S.Value, +e: G.Env) ->
  Again(G.descend(k,0n,walks(rec)),k,rec,ty,at,t,xs,j,e):
  match k j:
    case 0n +j: {==}
    case 1n+ +n S.Fault{}: {==}
    case 1n+ +n S.Good{+j}:
      +d = G.descend(n,0n,walks(rec))
      +h = S.visits(S.member(S.Good{rec},5n))
      +f = G.descend(h,0n,scan())
      alike(G.descend(1n+n,0n,walks(rec)),G.Block{G.plug(same_field(f),0n,d)},env2(rec,ty,xs,at,t,S.Good{j},e),
        M.loop2_2(1n+n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at},S.Good{t},S.Good{j}),codes2(n,rec),
        level2(d,f,n,rec,ty,xs,at,t,j,e,+c => +b => +m => loop3(h,rec,ty,xs,at,t,j,c,b,S.word(0n),m),
          +ys => +q => +f => loop2(n,rec,ty,at,t,ys,S.Good{q},f),+ys => +q => +f => loop2(n,rec,ty,at,t,ys,S.Good{q},f)))

# The loop over the list, cut in the same way.
def Round(+d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +at: S.Atom, +e: G.Env) -> Type:
  {G.execute(d,base(S.Good{rec},ty,xs,at,e),S.Exact{}) == M.loop2_0(n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{at}) : S.Value}

def held(+rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, e: G.Env) -> G.Env:
  G.Bind{9n,S.Good{a},G.Bind{10n,S.Good{t},base(S.Good{rec},ty,xs,i,e)}}

def same_rest(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Value, +a: S.Value) -> S.Value:
  M.loop2_0(n,S.Good{rec},S.Good{ty},xs,a)

def grown(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value, +w: S.Value) -> S.Value:
  S.choose(S.invert(w),S.bind(S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.member(t,1n),S.Good{S.PendingRow{Nil{}}})),+p => same_rest(n,rec,ty,p,a)),
    same_rest(n,rec,ty,S.Good{xs},a))

def same_array(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.bind(M.loop2_1(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},a,t,S.bit(False{}),S.word(0n)),+v => S.bind(v,+w => grown(n,rec,ty,xs,t,a,w)))

def same_parts(+n: Nat, +rec: S.Atom, +ty: S.Atom, +a: S.Value, v: S.Value) -> S.Value:
  S.bind(v,+v => S.bind(S.first(v),+p => S.bind(S.second(v),+q => same_rest(n,rec,ty,p,a))))

def same_product(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.bind(S.member(t,4n),+j => same_parts(n,rec,ty,a,M.loop2_2(S.visits(S.member(S.Good{rec},4n)),S.Good{rec},S.Good{ty},S.Good{xs},a,t,j)))

def same_push() -> G.Expr:
  down(4n,same_test())

def pushes(+d: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +v: S.Atom, +w: S.Atom, +e: G.Env,
           one: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e)) ->
  {run(same_push(),d,G.Bind{11n,S.Good{w},G.Bind{14n,S.Good{v},G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}}}) == grown(n,rec,ty,xs,S.Good{t},S.Good{a},S.Good{w}) : S.Value}:
  +m : G.Env = G.Bind{11n,S.Good{w},G.Bind{14n,S.Good{v},G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}}}
  +x = same_push()
  +c = S.apply(~S.push_row,S.Good{xs},S.apply(~S.row_cell,S.member(S.Good{t},1n),S.Good{S.PendingRow{Nil{}}}))
  branch(S.invert(S.Good{w}),run(then(x),d,m),run(else(x),d,m),S.bind(c,+p => same_rest(n,rec,ty,p,S.Good{a})),same_rest(n,rec,ty,S.Good{xs},S.Good{a}),
    under(c,+p => run(then(then(x)),d,G.Bind{8n,p,m}),+p => same_rest(n,rec,ty,p,S.Good{a}),+p => two(p,G.Bind{8n,S.Good{p},m})),
    one(xs,m))

def same_element(e: G.Expr) -> G.Expr:
  G.Let{14n,renames([6n,7n,8n,9n,10n,11n],G.Let{12n,G.Integer{0n},e}),down(3n,same_test())}

def same_arrays(+d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +e: G.Env,
           same: {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}),S.Exact{}) ==
             M.loop2_1(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           one: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e)) ->
  {run(G.Let{11n,G.Boolean{False{}},same_element(G.Expanded{f})},d,held(rec,ty,xs,i,t,a,e)) == same_array(n,rec,ty,xs,S.Good{t},S.Good{a}) : S.Value}:
  +m : G.Env = G.Bind{11n,S.bit(False{}),held(rec,ty,xs,i,t,a,e)}
  +x = same_element(G.Expanded{f})
  %same : {run(x,d,m) == S.bind(_,+v => S.bind(v,+w => grown(n,rec,ty,xs,S.Good{t},S.Good{a},w))) : S.Value}
  under(G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),S.Exact{}),
    +v => run(then(x),d,G.Bind{14n,v,m}),+v => S.bind(v,+w => grown(n,rec,ty,xs,S.Good{t},S.Good{a},w)),+v => pushes(d,n,rec,ty,xs,i,t,a,v,v,e,one,two))

def member(e: G.Expr) -> G.Expr:
  G.Let{21n,renames([6n,7n,8n,9n,10n,15n],e),down(3n,else(same_test()))}

def same_products(+d: G.Expr, +f: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +j: S.Atom, +e: G.Env,
             same: Again(f,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}),
             one: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e)) ->
  {run(member(G.Expanded{f}),d,G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}) ==
   same_parts(n,rec,ty,S.Good{a},M.loop2_2(S.visits(S.member(S.Good{rec},4n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.Good{j})) : S.Value}:
  +m : G.Env = G.Bind{15n,S.Good{j},held(rec,ty,xs,i,t,a,e)}
  +x = member(G.Expanded{f})
  %same : {run(x,d,m) == same_parts(n,rec,ty,S.Good{a},_) : S.Value}
  under(G.execute(f,env2(rec,ty,xs,a,t,S.Good{j},m),S.Exact{}),
    +v => run(then(x),d,G.Bind{21n,v,m}),+v => S.bind(S.first(v),+p => S.bind(S.second(v),+q => same_rest(n,rec,ty,p,S.Good{a}))),
    +v => under(S.first(S.Good{v}),+p => run(then(then(x)),d,G.Bind{8n,p,G.Bind{21n,S.Good{v},m}}),+p => S.bind(S.second(S.Good{v}),+q => same_rest(n,rec,ty,p,S.Good{a})),
      +p => under(S.second(S.Good{v}),+q => run(then(then(then(x))),d,G.Bind{15n,q,G.Bind{8n,S.Good{p},G.Bind{21n,S.Good{v},m}}}),+q => same_rest(n,rec,ty,S.Good{p},S.Good{a}),
        +q => one(p,G.Bind{15n,S.Good{q},G.Bind{8n,S.Good{p},G.Bind{21n,S.Good{v},m}}}))))

def same_kind(+t: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(n))

def same_slices(+t: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},same_kind(t,6n),S.binary(S.And{},S.Exact{},same_kind(t,7n),S.binary(S.SignedLt{},S.Exact{},S.member(t,11n),S.word(0n))))

def fixed(+t: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},same_kind(t,5n),S.binary(S.SignedGe{},S.Exact{},S.member(t,1n),S.word(0n)))

def others(+t: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},same_kind(t,8n),same_kind(t,9n)),same_kind(t,13n))

def lower(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.choose(others(t),same_product(n,rec,ty,xs,t,a),same_rest(n,rec,ty,S.Good{xs},a))

def same_visit(+n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +t: S.Value, +a: S.Value) -> S.Value:
  S.choose(same_slices(t),S.bit(True{}),S.choose(fixed(t),same_array(n,rec,ty,xs,t,a),lower(n,rec,ty,xs,t,a)))

def same_low(e: G.Expr) -> G.Expr:
  G.If{asks(else(same_test())),G.Let{15n,given(then(else(same_test()))),member(e)},else(else(same_test()))}

def kinds(e: G.Expr, f: G.Expr) -> G.Expr:
  G.If{asks(down(3n,raw())),then(down(3n,raw())),G.If{asks(same_test()),G.Let{11n,G.Boolean{False{}},same_element(e)},same_low(f)}}

def visits(+d: G.Expr, +f: G.Expr, +g: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +t: S.Atom, +a: S.Atom, +e: G.Env,
           seeks: @+m: G.Env -> {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),S.Exact{}) ==
             M.loop2_1(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           walk: @+j: S.Atom -> @+m: G.Env -> Again(g,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},m),
           one: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), two: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e),
           three: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), four: @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e)) ->
  {run(kinds(G.Expanded{f},G.Expanded{g}),d,held(rec,ty,xs,i,t,a,e)) == same_visit(n,rec,ty,xs,S.Good{t},S.Good{a}) : S.Value}:
  +m = held(rec,ty,xs,i,t,a,e)
  +u : S.Value = S.Good{t}
  +z : S.Value = S.Good{a}
  branch(same_slices(u),S.bit(True{}),run(else(kinds(G.Expanded{f},G.Expanded{g})),d,m),S.bit(True{}),S.choose(fixed(u),same_array(n,rec,ty,xs,u,z),lower(n,rec,ty,xs,u,z)),{==},
    branch(fixed(u),run(G.Let{11n,G.Boolean{False{}},same_element(G.Expanded{f})},d,m),run(same_low(G.Expanded{g}),d,m),same_array(n,rec,ty,xs,u,z),lower(n,rec,ty,xs,u,z),
      same_arrays(d,f,n,rec,ty,xs,i,t,a,e,seeks(G.Bind{11n,S.bit(False{}),m}),one,two),
      branch(others(u),run(then(same_low(G.Expanded{g})),d,m),run(else(same_low(G.Expanded{g})),d,m),same_product(n,rec,ty,xs,u,z),same_rest(n,rec,ty,S.Good{xs},z),
        under(S.member(u,4n),+j => run(member(G.Expanded{g}),d,G.Bind{15n,j,m}),+j => same_parts(n,rec,ty,z,M.loop2_2(S.visits(S.member(S.Good{rec},4n)),S.Good{rec},S.Good{ty},S.Good{xs},z,u,j)),
          +j => same_products(d,g,n,rec,ty,xs,i,t,a,j,e,walk(j,G.Bind{15n,S.Good{j},m}),three)),
        four(xs,m))))

def same_whole(e: G.Expr, f: G.Expr) -> G.Expr:
  G.If{asks(raw()),G.Let{10n,given(then(raw())),G.Let{9n,given(down(2n,raw())),kinds(e,f)}},else(raw())}

def level0(+d: G.Expr, +f: G.Expr, +g: G.Expr, +n: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +e: G.Env,
           seeks: @+a: S.Atom -> @+t: S.Atom -> @+m: G.Env -> {G.execute(f,env1(rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),S.Exact{}) ==
             M.loop2_1(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{ty},S.Good{xs},S.Good{a},S.Good{t},S.bit(False{}),S.word(0n)) : S.Value},
           walk: @+a: S.Atom -> @+t: S.Atom -> @+j: S.Atom -> @+m: G.Env -> Again(g,S.visits(S.member(S.Good{rec},4n)),rec,ty,a,t,xs,S.Good{j},m),
           one: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), two: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e),
           three: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e), four: @+a: S.Atom -> @+xs: S.Atom -> @+e: G.Env -> Round(d,n,rec,ty,xs,a,e)) ->
  {run(same_whole(G.Expanded{f},G.Expanded{g}),d,base(S.Good{rec},ty,xs,i,e)) == M.loop2_0(1n+n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{i}) : S.Value}:
  +m = base(S.Good{rec},ty,xs,i,e)
  +x = then(same_whole(G.Expanded{f},G.Expanded{g}))
  +c = S.apply(~S.index,S.member(S.Good{rec},5n),S.apply(~S.column,S.Good{xs},S.apply(~S.pair,S.Good{i},S.word(0n))))
  branch(S.binary(S.SignedLt{},S.Exact{},S.Good{i},S.length(S.Good{xs})),run(x,d,m),S.bit(False{}),
    S.bind(c,+t => S.bind(same_next(S.Good{i}),+a => same_visit(n,rec,ty,xs,t,a))),S.bit(False{}),
    under(c,+t => run(then(x),d,G.Bind{10n,t,m}),+t => S.bind(same_next(S.Good{i}),+a => same_visit(n,rec,ty,xs,t,a)),
      +t => under(same_next(S.Good{i}),+a => run(kinds(G.Expanded{f},G.Expanded{g}),d,G.Bind{9n,a,G.Bind{10n,S.Good{t},m}}),+a => same_visit(n,rec,ty,xs,S.Good{t},a),
        +a => visits(d,f,g,n,rec,ty,xs,i,t,a,e,seeks(a,t),walk(a,t),one(a),two(a),three(a),four(a)))),
    {==})

def seeks(+rec: S.Atom) -> G.Expr:
  G.descend(S.visits(S.member(S.Good{rec},5n)),0n,seek())

def steps(+rec: S.Atom) -> G.Expr:
  G.descend(S.visits(S.member(S.Good{rec},4n)),0n,walks(rec))

def mains(+rec: S.Atom) -> G.Expr:
  same_whole(G.Expanded{seeks(rec)},G.Expanded{steps(rec)})

# What the names hold where a loop starts. All but the record are parameters,
# as only the record gives a loop its limit.
def outer(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env) -> G.Env:
  G.Bind{9n,i,G.Bind{8n,xs,G.Bind{7n,x,G.Bind{6n,S.Good{rec},e}}}}

def there(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) -> G.Env:
  G.Bind{9n,a,G.Bind{10n,v,outer(rec,x,xs,i,e)}}

def before(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) -> G.Env:
  G.Bind{12n,S.word(0n),G.Bind{11n,S.bit(False{}),G.Bind{10n,v,outer(rec,x,xs,a,G.Bind{11n,S.bit(False{}),there(rec,x,xs,i,v,a,e)})}}}

def beside(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +w: S.Value, +e: G.Env) -> G.Env:
  G.Bind{15n,w,G.Bind{10n,v,outer(rec,x,xs,a,G.Bind{15n,w,there(rec,x,xs,i,v,a,e)})}}

def same_typed(+rec: S.Atom, +xs: S.Value, +i: S.Value) -> S.Value:
  S.apply(~S.index,S.member(S.Good{rec},5n),S.apply(~S.column,xs,S.apply(~S.pair,i,S.word(0n))))

# The step of the index, as the sizing of the loops computes it.
def later(+i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Modulo{0n},i,S.word(1n))

# The loops inside are parameters here, so that nothing looks into them.
def same_opened(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env, +a: G.Expr, +b: G.Expr) ->
  {G.unfold(16n,False{},same_whole(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,4n,b}),outer(rec,x,xs,i,e)) ==
   same_whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},a,before(rec,x,xs,i,same_typed(rec,xs,i),later(i),e)))},
     G.Expanded{G.descend(S.visits(S.member(S.Good{rec},4n)),0n,G.unfold(16n,False{},b,beside(rec,x,xs,i,same_typed(rec,xs,i),later(i),S.member(same_typed(rec,xs,i),4n),e)))}) : G.Expr}:
  {==}

def written() -> {raw() == same_whole(G.LimitedRows{6n,5n,seek()},G.LimitedRows{6n,4n,walk()}) : G.Expr}:
  {==}

def first(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +e: G.Env) ->
  {G.unfold(16n,False{},seek(),before(rec,x,xs,i,v,a,e)) == seek() : G.Expr}:
  {==}

def same_second(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +v: S.Value, +a: S.Value, +w: S.Value, +e: G.Env) ->
  {G.unfold(16n,False{},walk(),beside(rec,x,xs,i,v,a,w,e)) == walks(rec) : G.Expr}:
  {==}

def same_shape(+rec: S.Atom, +x: S.Value, +xs: S.Value, +i: S.Value, +e: G.Env) -> {G.unfold(16n,False{},raw(),outer(rec,x,xs,i,e)) == mains(rec) : G.Expr}:
  +m = outer(rec,x,xs,i,e)
  +t = same_whole(G.LimitedRows{6n,5n,seek()},G.LimitedRows{6n,4n,walk()})
  +v = same_typed(rec,xs,i)
  +w = S.member(v,4n)
  %Equal.sym(G.Expr,raw(),t,written()) : {G.unfold(16n,False{},_,m) == mains(rec) : G.Expr}
  %first(rec,x,xs,i,v,later(i),e) : {G.unfold(16n,False{},t,m) ==
    same_whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,_)},G.Expanded{steps(rec)}) : G.Expr}
  %same_second(rec,x,xs,i,v,later(i),w,e) : {G.unfold(16n,False{},t,m) ==
    same_whole(G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},seek(),before(rec,x,xs,i,v,later(i),e)))},
      G.Expanded{G.descend(S.visits(S.member(S.Good{rec},4n)),0n,_)}) : G.Expr}
  same_opened(rec,x,xs,i,e,seek(),walk())

# One round, for any body that equals another one.
def same_turn(+n: Nat, +b: G.Expr, +c: G.Expr, same: {b == c : G.Expr}) -> {G.descend(1n+n,0n,b) == G.Block{G.plug(c,0n,G.descend(n,0n,b))} : G.Expr}:
  %same : {G.descend(1n+n,0n,b) == G.Block{G.plug(_,0n,G.descend(n,0n,b))} : G.Expr}
  {==}

def loop0(k: Nat, +rec: S.Atom, +ty: S.Atom, +xs: S.Atom, +i: S.Atom, +e: G.Env) -> Round(G.descend(k,0n,mains(rec)),k,rec,ty,xs,i,e):
  match k:
    case 0n: {==}
    case 1n+ +n:
      +d = G.descend(n,0n,mains(rec))
      +h = S.visits(S.member(S.Good{rec},5n))
      +l = S.visits(S.member(S.Good{rec},4n))
      +f = G.descend(h,0n,seek())
      +g = G.descend(l,0n,walks(rec))
      alike(G.descend(1n+n,0n,mains(rec)),G.Block{G.plug(same_whole(G.Expanded{f},G.Expanded{g}),0n,d)},base(S.Good{rec},ty,xs,i,e),
        M.loop2_0(1n+n,S.Good{rec},S.Good{ty},S.Good{xs},S.Good{i}),same_turn(n,mains(rec),same_whole(G.Expanded{f},G.Expanded{g}),{==}),
        level0(d,f,g,n,rec,ty,xs,i,e,+a => +t => +m => loop1(h,rec,ty,xs,a,t,S.Bit{False{}},S.word(0n),m),+a => +t => +j => +m => loop2(l,rec,ty,a,t,xs,S.Good{j},m),
          +a => +ys => +f => loop0(n,rec,ty,ys,a,f),+a => +ys => +f => loop0(n,rec,ty,ys,a,f),+a => +ys => +f => loop0(n,rec,ty,ys,a,f),+a => +ys => +f => loop0(n,rec,ty,ys,a,f)))

def not_below(c: Cmp, plus: {Cmp.is_lt(c) == False{} : Bool}) -> V.Yes(Cmp.is_ge(c)):
  match c:
    case LT{}: Empty.absurd(V.Yes(False{}),V.never(%plus : V.Yes(_) {==}))
    case EQ{}: {==}
    case GT{}: {==}

# An index that is not negative and passed the signed test is a row.
def lower_row(+x: Nat, +n: Nat, plus: {Cmp.is_lt(Z.compare(x,0n)) == False{} : Bool}, +on: V.Yes(Cmp.is_lt(Z.compare(x,n)))) -> V.Yes(Nat.is_lt(x,n)):
  +one : K.Clear(x) = Count.sign(x,not_below(Z.compare(x,0n),plus))
  +small : K.Clear(n) = upper(x,n,Z.high(63n,n),{==},one,on)
  below(x,n,one,small,on)

# What the function does with the answer of the loop.
def settled(+r: S.Value, +x: S.Value, +z: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.length(S.member(r,21n))),
      S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.column,S.member(r,21n),S.apply(~S.pair,x,S.word(0n))),S.word(3n)),+v =>
        S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z)),z))

# The call of the loop, with the loop as a parameter.
def called(e: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{6n,G.Name{3n},G.Let{7n,G.Name{4n},
    G.Block{G.Let{8n,G.PushRow{G.NoRows{},G.RowCell{G.Name{7n},G.EmptyRow{}}},G.Let{9n,G.Integer{0n},renames([6n,7n,8n,9n],e)}}}}}}

def top(a: G.Expr, b: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Integer{0n}},G.Block{G.Return{G.Boolean{False{}}}},
    G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Length{G.Member{3n,21n}}},
      G.Block{G.Let{5n,G.Binary{S.BitAnd{64n},G.Column{G.Member{3n,21n},G.Pair{G.Name{4n},G.Integer{0n}}},G.Integer{3n}},
        G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{called(a)}}}},
      G.Return{called(b)}}}}

def list(+x: S.Atom) -> S.Value:
  S.apply(~S.push_row,S.table(Nil{}),S.apply(~S.row_cell,S.Good{x},S.Good{S.PendingRow{Nil{}}}))

def inputs(+rec: S.Atom, +x: S.Atom) -> G.Env:
  G.Bind{4n,S.Good{x},G.Bind{3n,S.Good{rec},enclosing(S.Good{rec},S.Good{x})}}

def outside(+rec: S.Atom, +x: S.Atom, +e: G.Env) -> G.Env:
  G.Bind{9n,S.word(0n),G.Bind{8n,list(x),G.Bind{7n,S.Good{x},G.Bind{6n,S.Good{rec},e}}}}

def flag(+rec: S.Atom, +x: S.Atom) -> S.Value:
  S.binary(S.BitAnd{64n},S.Modulo{0n},S.apply(~S.column,S.member(S.Good{rec},21n),S.apply(~S.pair,S.Good{x},S.word(0n))),S.word(3n))

def source() -> {C.body1() == top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}) : G.Expr}:
  {==}

def sized(+rec: S.Atom, +x: S.Atom, +a: G.Expr, +e: G.Env) -> G.Expr:
  G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},a,outer(rec,S.Good{x},list(x),S.word(0n),outside(rec,x,e))))}

def prepared(+rec: S.Atom, +x: S.Atom, +a: G.Expr) ->
  {G.prepare(top(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,5n,a}),inputs(rec,x)) ==
   top(sized(rec,x,a,G.Bind{5n,flag(rec,x),inputs(rec,x)}),sized(rec,x,a,inputs(rec,x))) : G.Expr}:
  {==}

def shaped(+rec: S.Atom, +x: S.Atom, +e: G.Env) -> {sized(rec,x,raw(),e) == G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,mains(rec))} : G.Expr}:
  %same_shape(rec,S.Good{x},list(x),S.word(0n),outside(rec,x,e)) :
    {sized(rec,x,raw(),e) == G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,_)} : G.Expr}
  {==}

def entered(+d: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value,
            same: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),S.Exact{}) == z : S.Value},
            also: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),S.Exact{}) == z : S.Value}) ->
  {G.execute(top(G.Expanded{d},G.Expanded{d}),inputs(rec,S.Word{w}),S.Exact{}) == settled(S.Good{rec},S.Good{S.Word{w}},z) : S.Value}:
  +m = inputs(rec,S.Word{w})
  +x : S.Value = S.Good{S.Word{w}}
  +h = S.member(S.Good{rec},21n)
  +c = S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.column,h,S.apply(~S.pair,x,S.word(0n))),S.word(3n))
  +f = called(G.Expanded{d})
  +g : G.Expr = G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{f}}
  branch(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => G.execute(g,G.Bind{5n,v,m},S.Exact{})),G.execute(f,m,S.Exact{})),
    S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z)),z),
    {==},
    branch(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => G.execute(g,G.Bind{5n,v,m},S.Exact{})),G.execute(f,m,S.Exact{}),
      S.bind(c,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z)),z,
      under(c,+v => G.execute(g,G.Bind{5n,v,m},S.Exact{}),+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z),
        +v => branch(S.binary(S.Ne{},S.Exact{},S.Good{v},S.word(0n)),S.binary(S.Eq{},S.Exact{},S.Good{v},S.word(2n)),G.execute(f,G.Bind{5n,S.Good{v},m},S.Exact{}),
          S.binary(S.Eq{},S.Exact{},S.Good{v},S.word(2n)),z,{==},same(G.Bind{5n,S.Good{v},m}))),
      also(m)))

def looped(+rec: S.Atom, +w: Nat) -> S.Value:
  M.loop2_0(S.visits(S.member(S.Good{rec},5n)),S.Good{rec},S.Good{S.Word{w}},S.Good{S.Table{[[w]]}},S.word(0n))

def ran(+rec: S.Atom, +w: Nat) ->
  {G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),S.Exact{}) == settled(S.Good{rec},S.Good{S.Word{w}},looped(rec,w)) : S.Value}:
  +x : S.Atom = S.Word{w}
  +m = inputs(rec,x)
  +k = S.visits(S.member(S.Good{rec},5n))
  +v = settled(S.Good{rec},S.Good{x},looped(rec,w))
  +d = G.descend(k,0n,mains(rec))
  +n : G.Env = G.Bind{5n,flag(rec,x),m}
  %Equal.sym(G.Expr,C.body1(),top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}),source()) : {G.execute(G.prepare(_,m),m,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Expr,G.prepare(top(G.LimitedRows{6n,5n,raw()},G.LimitedRows{6n,5n,raw()}),m),top(sized(rec,x,raw(),n),sized(rec,x,raw(),m)),prepared(rec,x,raw())) :
    {G.execute(_,m,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Expr,sized(rec,x,raw(),n),G.Expanded{d},shaped(rec,x,n)) : {G.execute(top(_,sized(rec,x,raw(),m)),m,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Expr,sized(rec,x,raw(),m),G.Expanded{d},shaped(rec,x,m)) : {G.execute(top(G.Expanded{d},_),m,S.Exact{}) == v : S.Value}
  entered(d,rec,w,looped(rec,w),+e => loop0(k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e)),
    +e => loop0(k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e)))

def program(+e: G.Expr, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.execute(G.prepare(e,inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w})),inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w}),S.Exact{}) ==
   G.eval(e,walk_inputs(record(ps,ts,hs),S.word(w)),S.Exact{}) : S.Value}:
  {==}

def word(+ty: Nat) -> {S.Good{S.Word{S.bits64(ty)}} == S.word64(ty) : S.Value}:
  {==}

def fits(+ty: Nat) -> {S.bits64(S.bits64(ty)) == S.bits64(ty) : Nat}:
  Narrow.low(64n,B.low(64n,ty),B.low_fits(64n,ty))

# The entry of the model, for any word as the type. It cuts the word again for the call.
def model(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +fit: {S.bits64(w) == w : Nat}) ->
  {settled(S.Good{S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}},S.Good{S.Word{w}},looped(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},w)) == M.fn235665(record(ps,ts,hs),S.word(w)) : S.Value}:
  %fit : {settled(S.Good{S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}},S.Good{S.Word{w}},looped(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},_)) == M.fn235665(record(ps,ts,hs),S.word(w)) : S.Value}
  {==}

def translated(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +fit: {S.bits64(w) == w : Nat}) ->
  {M.fn235665(record(ps,ts,hs),S.word(w)) == G.eval(C.body1(),walk_inputs(record(ps,ts,hs),S.word(w)),S.Exact{}) : S.Value}:
  +rec : S.Atom = S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}
  +f = M.fn235665(record(ps,ts,hs),S.word(w))
  %program(C.body1(),ps,ts,hs,w) : {f == _ : S.Value}
  %model(ps,ts,hs,w,fit) : {_ == G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),S.Exact{}) : S.Value}
  %ran(rec,w) : {_ == G.execute(G.prepare(C.body1(),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),S.Exact{}) : S.Value}
  {==}

def recorded(known: Bool, +two: Bool, +v: S.Value, a: Answer(v)) -> Answer(S.choose(S.bit(Bool.not(known)),S.bit(two),v)):
  match known:
    case True{}: a
    case False{}: (two,{==})

def guarded(+negative: Bool, +some: Bool, +inside: Bool, +k: Nat, +v: S.Value) -> S.Value:
  S.choose(S.bit(negative),S.bit(False{}),
    S.choose(S.bit(some),
      S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(k)),S.word(3n)),+v2 =>
        S.choose(S.binary(S.Ne{},S.Exact{},v2,S.word(0n)),S.binary(S.Eq{},S.Exact{},v2,S.word(2n)),v)),v))

def guards(negative: Bool, some: Bool, inside: Bool, +k: Nat, +v: S.Value, low: {negative == False{} : Bool} -> V.Yes(some) -> V.Yes(inside), a: Answer(v)) ->
  Answer(guarded(negative,some,inside,k,v)):
  match negative some inside:
    case True{} +s +i: (False{},{==})
    case False{} False{} +i: a
    case False{} True{} True{}: recorded(Nat.is_eq(B.masked(64n,k,3n),0n),Nat.is_eq(B.masked(64n,k,3n),2n),v,a)
    case False{} True{} False{}: Empty.absurd(Answer(guarded(False{},True{},False{},k,v)),V.never(low({==},{==})))

def entry(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat, +fit: {S.bits64(x) == x : Nat}) ->
  {M.fn235665(record(ps,ts,hs),S.word(x)) == guarded(Cmp.is_lt(Z.compare(x,0n)),Cmp.is_lt(Z.compare(x,S.rows(hs))),Nat.is_lt(x,S.rows(hs)),S.cell(S.row_at(hs,x),0n),
    list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))) : S.Value}:
  %fit : {M.fn235665(record(ps,ts,hs),S.word(x)) == guarded(Cmp.is_lt(Z.compare(x,0n)),Cmp.is_lt(Z.compare(x,S.rows(hs))),Nat.is_lt(x,S.rows(hs)),S.cell(S.row_at(hs,x),0n),
    list_rest(1n+S.rows(ts),ps,ts,hs,S.word(_),[[_]],S.word(0n))) : S.Value}
  {==}

def defined(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: Nat, +fit: {S.bits64(x) == x : Nat},
            ok: {G.eval(outer_guard(),G.Bind{4n,S.word(x),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Answer(M.fn235665(record(ps,ts,hs),S.word(x))):
  +n = S.rows(hs)
  +v = list_rest(1n+S.rows(ts),ps,ts,hs,S.word(x),[[x]],S.word(0n))
  finish(M.fn235665(record(ps,ts,hs),S.word(x)),guarded(Cmp.is_lt(Z.compare(x,0n)),Cmp.is_lt(Z.compare(x,n)),Nat.is_lt(x,n),S.cell(S.row_at(hs,x),0n),v),entry(ps,ts,hs,x,fit),
    guards(Cmp.is_lt(Z.compare(x,0n)),Cmp.is_lt(Z.compare(x,n)),Nat.is_lt(x,n),S.cell(S.row_at(hs,x),0n),v,
      +plus => +on => lower_row(x,n,plus,on),total(ps,ts,hs,x,ok)))

def asked_first(rules: Checks.Rules) -> G.Expr:
  match rules:
    case Checks.CheckCall{_,x,_}: x
    case _: G.Abort{}

def condition() -> G.Expr:
  asked_first(inner_rules())

def call_env(+r: S.Value, +ty: S.Value, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{8n,i,G.Bind{7n,ty,G.Bind{6n,r,e}}}

def call_allowed_test() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{9n}, G.Integer{0n}}

def call_stop() -> G.Expr:
  G.Not{G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{6n, 4n}, G.Pair{G.Name{9n}, G.Integer{10n}}}}, G.Length{G.Member{6n, 5n}}}}

def call_step() -> G.Expr:
  G.Widen32{G.Column{G.Member{6n, 4n}, G.Pair{G.Name{9n}, G.Integer{6n}}}}

def call_nodes(k: Nat) -> G.Expr:
  G.walk(k,9n,call_allowed_test(),call_stop(),G.Boolean{False{}},call_step(),G.Boolean{True{}})

def call_body(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.unfold(12n,False{},table_test(condition()),call_env(record(ps,ts,hs),S.word(0n),S.word(0n),G.EmptyEnv{}))

def call_raw_nodes(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value, +m: G.Env, +child: G.Expr,
              +same: {G.lookup(m,6n) == record(ps,ts,hs) : S.Value}) ->
  {G.execute(G.plug(call_nodes(k),0n,child),G.Bind{9n,j,m},S.Exact{}) == follow(k,ps,ts,hs,j) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +x = S.widen32(col(ps,j,6n))
      %call_raw_nodes(n,ps,ts,hs,x,G.Bind{9n,j,m},child,same) :
        {G.execute(G.plug(call_nodes(1n+n),0n,child),G.Bind{9n,j,m},S.Exact{}) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),S.seq(x,_)),
           S.bit(True{})) : S.Value}
      %Equal.sym(S.Value,G.lookup(m,6n),record(ps,ts,hs),same) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(10n)))),S.length(S.member(_,5n)))),S.bit(False{}),
             S.seq(S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),
               G.execute(G.plug(call_nodes(n),0n,child),G.Bind{9n,S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),G.Bind{9n,j,m}},S.Exact{}))),
           S.bit(True{})) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
             S.seq(x,G.execute(G.plug(call_nodes(n),0n,child),G.Bind{9n,x,G.Bind{9n,j,m}},S.Exact{}))),
           S.bit(True{})) : S.Value}
      {==}

def call_raw_rounds(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,call_body(ps,ts,hs)),call_env(record(ps,ts,hs),S.Good{ty},i,e),S.Exact{}) == rounds(k,ps,ts,hs,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +m = call_env(record(ps,ts,hs),S.Good{ty},i,e)
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      %call_raw_rounds(n,ps,ts,hs,ty,next,m) :
        {G.execute(G.descend(1n+n,0n,call_body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(fit(ps,ts,hs,i),S.seq(next,_),S.bit(False{})),S.bit(True{})) : S.Value}
      %call_raw_nodes(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n),m,G.descend(n,0n,call_body(ps,ts,hs)),{==}) :
        {G.execute(G.descend(1n+n,0n,call_body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(type_fits(ts,i,_),
            S.seq(next,G.execute(G.descend(n,0n,call_body(ps,ts,hs)),call_env(record(ps,ts,hs),S.Good{ty},next,m),S.Exact{})),S.bit(False{})),S.bit(True{})) : S.Value}
      {==}

def top_calls(a: G.Expr, b: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Integer{0n}},G.Block{G.Return{G.Boolean{False{}}}},
    G.If{G.Binary{S.SignedLt{},G.Name{4n},G.Length{G.Member{3n,21n}}},
      G.Block{G.Let{5n,G.Binary{S.BitAnd{64n},G.Column{G.Member{3n,21n},G.Pair{G.Name{4n},G.Integer{0n}}},G.Integer{3n}},
        G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{a}}}},
      G.Return{b}}}}

def cond(q: G.Expr) -> G.Expr:
  G.Binary{S.And{},G.Binary{S.And{},G.Binary{S.SignedGe{},G.Name{7n},G.Integer{0n}},G.Binary{S.SignedLt{},G.Name{7n},G.Length{G.Member{6n,5n}}}},
    G.Let{6n,G.Name{6n},G.Let{7n,G.Name{7n},G.Let{8n,G.Integer{0n},q}}}}

def checked(q: G.Expr, a: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{6n,G.Name{3n},G.Let{7n,G.Name{4n},G.If{cond(q),
    G.Block{G.Let{8n,G.PushRow{G.NoRows{},G.RowCell{G.Name{7n},G.EmptyRow{}}},G.Let{9n,G.Integer{0n},renames([6n,7n,8n,9n],a)}}},G.Abort{}}}}}

def call_source() -> {Checks.enforce(C.body1(),inner_rules()) ==
    top_calls(checked(G.LimitedRows{6n,5n,table_test(condition())},G.LimitedRows{6n,5n,raw()}),checked(G.LimitedRows{6n,5n,table_test(condition())},G.LimitedRows{6n,5n,raw()})) : G.Expr}:
  {==}

def call_inside(+rec: S.Atom, +x: S.Atom, +e: G.Env) -> G.Env:
  G.Bind{7n,S.Good{x},G.Bind{6n,S.Good{rec},e}}

def call_sized(+rec: S.Atom, +x: S.Atom, +q: G.Expr, +e: G.Env) -> G.Expr:
  G.Expanded{G.descend(S.visits(S.member(S.Good{rec},5n)),0n,G.unfold(16n,False{},q,call_env(S.Good{rec},S.Good{x},S.word(0n),call_inside(rec,x,e))))}

def call_prepared(+rec: S.Atom, +x: S.Atom, +q: G.Expr, +a: G.Expr) ->
  {G.prepare(top_calls(checked(G.LimitedRows{6n,5n,q},G.LimitedRows{6n,5n,a}),checked(G.LimitedRows{6n,5n,q},G.LimitedRows{6n,5n,a})),inputs(rec,x)) ==
   top_calls(checked(call_sized(rec,x,q,G.Bind{5n,flag(rec,x),inputs(rec,x)}),sized(rec,x,a,G.Bind{5n,flag(rec,x),inputs(rec,x)})),
     checked(call_sized(rec,x,q,inputs(rec,x)),sized(rec,x,a,inputs(rec,x)))) : G.Expr}:
  {==}

def call_fields(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}

def call_shaped(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: S.Atom, +e: G.Env) ->
  {G.unfold(16n,False{},table_test(condition()),call_env(S.Good{call_fields(ps,ts,hs)},S.Good{x},S.word(0n),e)) == call_body(ps,ts,hs) : G.Expr}:
  {==}

# The value of the condition where the call stands.
def Meets(+q: G.Expr, +rec: S.Atom, +x: S.Atom, +e: G.Env) -> Type:
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.Good{x},S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.Good{x},S.length(S.member(S.Good{rec},5n)))),
     G.execute(q,call_env(S.Good{rec},S.Good{x},S.word(0n),call_inside(rec,x,e)),S.Exact{})) == S.bit(True{}) : S.Value}

def allowed_call(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +e: G.Env,
                 ok: {G.eval(outer_guard(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Meets(G.Expanded{G.descend(1n+S.rows(ts),0n,call_body(ps,ts,hs))},call_fields(ps,ts,hs),S.Word{w},e):
  %Equal.sym(S.Value,G.execute(G.descend(1n+S.rows(ts),0n,call_body(ps,ts,hs)),call_env(record(ps,ts,hs),S.word(w),S.word(0n),call_inside(call_fields(ps,ts,hs),S.Word{w},e)),S.Exact{}),
      rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)),call_raw_rounds(1n+S.rows(ts),ps,ts,hs,S.Word{w},S.word(0n),call_inside(call_fields(ps,ts,hs),S.Word{w},e))) :
    {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(w),S.word(0n)),
       S.binary(S.SignedLt{},S.Exact{},S.word(w),S.length(S.table(ts)))),_) == S.bit(True{}) : S.Value}
  %allowed_whole(ps,ts,hs,w) : {_ == S.bit(True{}) : S.Value}
  ok

def call_named(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +x: S.Atom, +e: G.Env) ->
  {call_sized(call_fields(ps,ts,hs),x,table_test(condition()),e) == G.Expanded{G.descend(1n+S.rows(ts),0n,call_body(ps,ts,hs))} : G.Expr}:
  %call_shaped(ps,ts,hs,x,call_inside(call_fields(ps,ts,hs),x,e)) :
    {call_sized(call_fields(ps,ts,hs),x,table_test(condition()),e) == G.Expanded{G.descend(1n+S.rows(ts),0n,_)} : G.Expr}
  {==}

def call_checked0(+q: G.Expr, +d: G.Expr, +rec: S.Atom, +w: Nat) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(w),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(w),S.length(S.member(S.Good{rec},5n)))),
     G.execute(q,call_env(S.Good{rec},S.word(w),S.word(0n),call_inside(rec,S.Word{w},inputs(rec,S.Word{w}))),S.Exact{})),
     G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},inputs(rec,S.Word{w}))),S.Exact{}),S.Fault{}) == G.execute(checked(q,G.Expanded{d}),inputs(rec,S.Word{w}),S.Exact{}) : S.Value}:
  {==}

def call_passes0(+q: G.Expr, +d: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value,
                ok: Meets(q,rec,S.Word{w},inputs(rec,S.Word{w})),
                same: {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},inputs(rec,S.Word{w}))),S.Exact{}) == z : S.Value}) ->
  {G.execute(checked(q,G.Expanded{d}),inputs(rec,S.Word{w}),S.Exact{}) == z : S.Value}:
  +x : S.Atom = S.Word{w}
  +v = S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.Good{x},S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.Good{x},S.length(S.member(S.Good{rec},5n)))),
     G.execute(q,call_env(S.Good{rec},S.Good{x},S.word(0n),call_inside(rec,x,inputs(rec,S.Word{w}))),S.Exact{}))
  +a = G.execute(d,base(S.Good{rec},x,S.Table{[[w]]},S.Word{0n},outside(rec,x,inputs(rec,S.Word{w}))),S.Exact{})
  %call_checked0(q,d,rec,w) : {_ == z : S.Value}
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : {S.choose(_,a,S.Fault{}) == z : S.Value}
  same

def call_checked1(+q: G.Expr, +d: G.Expr, +rec: S.Atom, +w: Nat, +b: S.Atom) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(w),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(w),S.length(S.member(S.Good{rec},5n)))),
     G.execute(q,call_env(S.Good{rec},S.word(w),S.word(0n),call_inside(rec,S.Word{w},G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),S.Exact{})),
     G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),S.Exact{}),S.Fault{}) == G.execute(checked(q,G.Expanded{d}),G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})},S.Exact{}) : S.Value}:
  {==}

def call_passes1(+q: G.Expr, +d: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value, +b: S.Atom,
                ok: Meets(q,rec,S.Word{w},G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})}),
                same: {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),S.Exact{}) == z : S.Value}) ->
  {G.execute(checked(q,G.Expanded{d}),G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})},S.Exact{}) == z : S.Value}:
  +x : S.Atom = S.Word{w}
  +v = S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.Good{x},S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.Good{x},S.length(S.member(S.Good{rec},5n)))),
     G.execute(q,call_env(S.Good{rec},S.Good{x},S.word(0n),call_inside(rec,x,G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),S.Exact{}))
  +a = G.execute(d,base(S.Good{rec},x,S.Table{[[w]]},S.Word{0n},outside(rec,x,G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),S.Exact{})
  %call_checked1(q,d,rec,w,b) : {_ == z : S.Value}
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : {S.choose(_,a,S.Fault{}) == z : S.Value}
  same

def call_entered(+f: G.Expr, +g: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value,
                 same: @+v: S.Atom -> {G.execute(f,G.Bind{5n,S.Good{v},inputs(rec,S.Word{w})},S.Exact{}) == z : S.Value},
                 also: {G.execute(g,inputs(rec,S.Word{w}),S.Exact{}) == z : S.Value}) ->
  {G.execute(top_calls(f,g),inputs(rec,S.Word{w}),S.Exact{}) == settled(S.Good{rec},S.Good{S.Word{w}},z) : S.Value}:
  +m = inputs(rec,S.Word{w})
  +x : S.Value = S.Good{S.Word{w}}
  +h = S.member(S.Good{rec},21n)
  +c = S.binary(S.BitAnd{64n},S.Exact{},S.apply(~S.column,h,S.apply(~S.pair,x,S.word(0n))),S.word(3n))
  +t : G.Expr = G.If{G.Binary{S.Ne{},G.Name{5n},G.Integer{0n}},G.Block{G.Return{G.Binary{S.Eq{},G.Name{5n},G.Integer{2n}}}},G.Return{f}}
  branch(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => G.execute(t,G.Bind{5n,v,m},S.Exact{})),G.execute(g,m,S.Exact{})),
    S.bit(False{}),
    S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z)),z),
    {==},
    branch(S.binary(S.SignedLt{},S.Exact{},x,S.length(h)),S.bind(c,+v => G.execute(t,G.Bind{5n,v,m},S.Exact{})),G.execute(g,m,S.Exact{}),
      S.bind(c,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z)),z,
      under(c,+v => G.execute(t,G.Bind{5n,v,m},S.Exact{}),+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),S.binary(S.Eq{},S.Exact{},v,S.word(2n)),z),
        +v => branch(S.binary(S.Ne{},S.Exact{},S.Good{v},S.word(0n)),S.binary(S.Eq{},S.Exact{},S.Good{v},S.word(2n)),G.execute(f,G.Bind{5n,S.Good{v},m},S.Exact{}),
          S.binary(S.Eq{},S.Exact{},S.Good{v},S.word(2n)),z,{==},same(v))),
      also))

def call_finish(+c: G.Expr, +d: G.Expr, +rec: S.Atom, +w: Nat, +z: S.Value,
                fits: @+e: G.Env -> Meets(c,rec,S.Word{w},e), fitting: @+e: G.Env -> Meets(c,rec,S.Word{w},e),
                same: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),S.Exact{}) == z : S.Value},
                also: @+e: G.Env -> {G.execute(d,base(S.Good{rec},S.Word{w},S.Table{[[w]]},S.Word{0n},outside(rec,S.Word{w},e)),S.Exact{}) == z : S.Value}) ->
  {G.execute(top_calls(checked(c,G.Expanded{d}),checked(c,G.Expanded{d})),inputs(rec,S.Word{w}),S.Exact{}) == settled(S.Good{rec},S.Good{S.Word{w}},z) : S.Value}:
  call_entered(checked(c,G.Expanded{d}),checked(c,G.Expanded{d}),rec,w,z,
    +b => call_passes1(c,d,rec,w,z,b,fits(G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})}),same(G.Bind{5n,S.Good{b},inputs(rec,S.Word{w})})),
    call_passes0(c,d,rec,w,z,fitting(inputs(rec,S.Word{w})),also(inputs(rec,S.Word{w}))))

def call_joined(+q: G.Expr, +r: G.Expr, +a: G.Expr, +b: G.Expr, +c: G.Expr, +d: G.Expr,
                one: {q == c : G.Expr}, two: {r == c : G.Expr}, three: {a == d : G.Expr}, four: {b == d : G.Expr}) ->
  {top_calls(checked(q,a),checked(r,b)) == top_calls(checked(c,d),checked(c,d)) : G.Expr}:
  %one : {top_calls(checked(q,a),checked(r,b)) == top_calls(checked(_,d),checked(c,d)) : G.Expr}
  %two : {top_calls(checked(q,a),checked(r,b)) == top_calls(checked(q,d),checked(_,d)) : G.Expr}
  %three : {top_calls(checked(q,a),checked(r,b)) == top_calls(checked(q,_),checked(r,d)) : G.Expr}
  %four : {top_calls(checked(q,a),checked(r,b)) == top_calls(checked(q,a),checked(r,_)) : G.Expr}
  {==}

def call_steps(+e: G.Expr, +t: G.Expr, +s: G.Expr, +u: G.Expr, +m: G.Env, +v: S.Value,
               one: {e == t : G.Expr}, two: {G.prepare(t,m) == s : G.Expr}, three: {s == u : G.Expr}, ok: {G.execute(u,m,S.Exact{}) == v : S.Value}) ->
  {G.execute(G.prepare(e,m),m,S.Exact{}) == v : S.Value}:
  %Equal.sym(G.Expr,e,t,one) : {G.execute(G.prepare(_,m),m,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Expr,G.prepare(t,m),s,two) : {G.execute(_,m,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Expr,s,u,three) : {G.execute(_,m,S.Exact{}) == v : S.Value}
  ok

def call_any(+rec: S.Atom, +w: Nat, +c: G.Expr,
             +one: {call_sized(rec,S.Word{w},table_test(condition()),G.Bind{5n,flag(rec,S.Word{w}),inputs(rec,S.Word{w})}) == c : G.Expr},
             +two: {call_sized(rec,S.Word{w},table_test(condition()),inputs(rec,S.Word{w})) == c : G.Expr},
             fits: @+e: G.Env -> Meets(c,rec,S.Word{w},e), fitting: @+e: G.Env -> Meets(c,rec,S.Word{w},e)) ->
  {G.execute(G.prepare(Checks.enforce(C.body1(),inner_rules()),inputs(rec,S.Word{w})),inputs(rec,S.Word{w}),S.Exact{}) ==
   settled(S.Good{rec},S.Good{S.Word{w}},looped(rec,w)) : S.Value}:
  +x : S.Atom = S.Word{w}
  +m = inputs(rec,x)
  +n : G.Env = G.Bind{5n,flag(rec,x),m}
  +k = S.visits(S.member(S.Good{rec},5n))
  +d = G.descend(k,0n,mains(rec))
  +t = table_test(condition())
  +q : G.Expr = G.LimitedRows{6n,5n,t}
  +l : G.Expr = G.LimitedRows{6n,5n,raw()}
  call_steps(Checks.enforce(C.body1(),inner_rules()),top_calls(checked(q,l),checked(q,l)),
    top_calls(checked(call_sized(rec,x,t,n),sized(rec,x,raw(),n)),checked(call_sized(rec,x,t,m),sized(rec,x,raw(),m))),
    top_calls(checked(c,G.Expanded{d}),checked(c,G.Expanded{d})),m,settled(S.Good{rec},S.Good{x},looped(rec,w)),
    call_source(),call_prepared(rec,x,t,raw()),
    call_joined(call_sized(rec,x,t,n),call_sized(rec,x,t,m),sized(rec,x,raw(),n),sized(rec,x,raw(),m),c,G.Expanded{d},
      one,two,shaped(rec,x,n),shaped(rec,x,m)),
    call_finish(c,d,rec,w,looped(rec,w),fits,fitting,+e => loop0(k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e)),+e => loop0(k,rec,x,S.Table{[[w]]},S.Word{0n},outside(rec,x,e))))

def call_ran(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
             +ok: {G.eval(outer_guard(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(G.prepare(Checks.enforce(C.body1(),inner_rules()),inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w})),inputs(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Word{w}),S.Exact{}) ==
   settled(S.Good{S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}},S.Good{S.Word{w}},looped(S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},w)) : S.Value}:
  +rec : S.Atom = S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}
  +x : S.Atom = S.Word{w}
  call_any(rec,w,G.Expanded{G.descend(1n+S.rows(ts),0n,call_body(ps,ts,hs))},
    call_named(ps,ts,hs,x,G.Bind{5n,flag(rec,x),inputs(rec,x)}),call_named(ps,ts,hs,x,inputs(rec,x)),
    +e => allowed_call(ps,ts,hs,w,e,ok),+e => allowed_call(ps,ts,hs,w,e,ok))

def call_glue(+a: S.Value, +b: S.Value, +p: S.Value, +q: S.Value, +v: S.Value, one: {a == p : S.Value}, two: {b == q : S.Value},
              three: {a == v : S.Value}, four: {b == v : S.Value}) -> {p == q : S.Value}:
  %one : {_ == q : S.Value}
  %two : {a == _ : S.Value}
  %Equal.sym(S.Value,a,v,three) : {_ == b : S.Value}
  %Equal.sym(S.Value,b,v,four) : {v == _ : S.Value}
  {==}

def call_same(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
              +ok: {G.eval(outer_guard(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(Checks.enforce(C.body1(),inner_rules()),walk_inputs(record(ps,ts,hs),S.word(w)),S.Exact{}) ==
   G.eval(C.body1(),walk_inputs(record(ps,ts,hs),S.word(w)),S.Exact{}) : S.Value}:
  +rec : S.Atom = S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}}
  +m = inputs(rec,S.Word{w})
  +u : G.Env = walk_inputs(record(ps,ts,hs),S.word(w))
  +e = Checks.enforce(C.body1(),inner_rules())
  call_glue(G.execute(G.prepare(e,m),m,S.Exact{}),G.execute(G.prepare(C.body1(),m),m,S.Exact{}),G.eval(e,u,S.Exact{}),G.eval(C.body1(),u,S.Exact{}),
    settled(S.Good{rec},S.Good{S.Word{w}},looped(rec,w)),program(e,ps,ts,hs,w),program(C.body1(),ps,ts,hs,w),call_ran(ps,ts,hs,w,ok),ran(rec,w))

def caller_env(+r: S.Value, +ty: S.Value, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{2n,i,G.Bind{1n,ty,G.Bind{0n,r,e}}}

def caller_allowed_test() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{3n}, G.Integer{0n}}

def caller_stop() -> G.Expr:
  G.Not{G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{3n}, G.Integer{10n}}}}, G.Length{G.Member{0n, 5n}}}}

def caller_step() -> G.Expr:
  G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{3n}, G.Integer{6n}}}}

def caller_nodes(k: Nat) -> G.Expr:
  G.walk(k,3n,caller_allowed_test(),caller_stop(),G.Boolean{False{}},caller_step(),G.Boolean{True{}})

def caller_strip(e: G.Expr) -> G.Expr:
  match e:
    case G.Expanded{x}: x
    case _: G.Abort{}

def caller_table_test(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,G.Binary{_,_,G.If{_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.LimitedRows{_,_,x}}}},_}}}: x
    case _: G.Abort{}

def caller_body(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.unfold(12n,False{},caller_table_test(Requires.entry()),caller_env(record(ps,ts,hs),S.word(0n),S.word(0n),G.EmptyEnv{}))

def caller_raw_nodes(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value, +m: G.Env, +child: G.Expr,
              +same: {G.lookup(m,0n) == record(ps,ts,hs) : S.Value}) ->
  {G.execute(G.plug(caller_nodes(k),0n,child),G.Bind{3n,j,m},S.Exact{}) == follow(k,ps,ts,hs,j) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +x = S.widen32(col(ps,j,6n))
      %caller_raw_nodes(n,ps,ts,hs,x,G.Bind{3n,j,m},child,same) :
        {G.execute(G.plug(caller_nodes(1n+n),0n,child),G.Bind{3n,j,m},S.Exact{}) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),S.seq(x,_)),
           S.bit(True{})) : S.Value}
      %Equal.sym(S.Value,G.lookup(m,0n),record(ps,ts,hs),same) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(10n)))),S.length(S.member(_,5n)))),S.bit(False{}),
             S.seq(S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),
               G.execute(G.plug(caller_nodes(n),0n,child),G.Bind{3n,S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),G.Bind{3n,j,m}},S.Exact{}))),
           S.bit(True{})) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
             S.seq(x,G.execute(G.plug(caller_nodes(n),0n,child),G.Bind{3n,x,G.Bind{3n,j,m}},S.Exact{}))),
           S.bit(True{})) : S.Value}
      {==}

def caller_raw_rounds(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,caller_body(ps,ts,hs)),caller_env(record(ps,ts,hs),S.Good{ty},i,e),S.Exact{}) == rounds(k,ps,ts,hs,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +m = caller_env(record(ps,ts,hs),S.Good{ty},i,e)
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      %caller_raw_rounds(n,ps,ts,hs,ty,next,m) :
        {G.execute(G.descend(1n+n,0n,caller_body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(fit(ps,ts,hs,i),S.seq(next,_),S.bit(False{})),S.bit(True{})) : S.Value}
      %caller_raw_nodes(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n),m,G.descend(n,0n,caller_body(ps,ts,hs)),{==}) :
        {G.execute(G.descend(1n+n,0n,caller_body(ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(type_fits(ts,i,_),
            S.seq(next,G.execute(G.descend(n,0n,caller_body(ps,ts,hs)),caller_env(record(ps,ts,hs),S.Good{ty},next,m),S.Exact{})),S.bit(False{})),S.bit(True{})) : S.Value}
      {==}

def aggregate_type(+kind: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},kind,S.word(5n)),S.binary(S.Eq{},S.Exact{},kind,S.word(8n))),
    S.binary(S.Eq{},S.Exact{},kind,S.word(9n))),S.binary(S.Eq{},S.Exact{},kind,S.word(13n)))

def willing(+neg: Bool, +less: Bool, +inside: Bool, +kind: Nat, +scan: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(less),
    S.choose(aggregate_type(S.within(inside,S.word(kind))),scan,S.bit(True{})),S.bit(False{})))

def holding(+neg: Bool, +inside: Bool, +row: List<&2,Nat>, +called: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(False{}),S.bind(S.within(inside,S.Good{S.Row{row}}),+t =>
    S.choose(S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(6n)),S.bit(True{}),
    S.choose(S.binary(S.Eq{},S.Exact{},S.member(t,0n),S.word(7n)),
      S.binary(S.SignedLt{},S.Exact{},S.member(t,11n),S.word(0n)),
    S.choose(aggregate_type(S.member(t,0n)),called,S.bit(False{}))))))

def request(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.eval(Requires.entry(),G.Bind{1n,S.word(w),G.Bind{0n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) ==
    willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),
      S.cell(S.row_at(ts,w),0n),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))) : S.Value}:
  %caller_raw_rounds(1n+S.rows(ts),ps,ts,hs,S.Word{w},S.word(0n),G.Bind{1n,S.word(w),G.Bind{0n,record(ps,ts,hs),G.EmptyEnv{}}}) :
    {G.eval(Requires.entry(),G.Bind{1n,S.word(w),G.Bind{0n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) ==
      willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),S.cell(S.row_at(ts,w),0n),_) : S.Value}
  {==}

def walk_check(+r: S.Value, +w: S.Value) -> S.Value:
  G.eval(outer_guard(),walk_inputs(r,w),S.Exact{})

def raw_query(+r: S.Value, +w: S.Value) -> S.Value:
  G.eval(C.body1(),walk_inputs(r,w),S.Exact{})

def checked_query(+r: S.Value, +w: S.Value) -> S.Value:
  S.choose(walk_check(r,w),G.eval(Checks.enforce(C.body1(),inner_rules()),walk_inputs(r,w),S.Exact{}),S.Fault{})

def dispatch(+ts: List<&2,List<&2,Nat>>, +w: Nat, +v: S.Value) -> S.Value:
  holding(Cmp.is_lt(Z.compare(w,0n)),Nat.is_lt(w,S.rows(ts)),S.row_at(ts,w),v)

def question(+r: S.Value, +w: S.Value) -> G.Env:
  G.Bind{1n,w,G.Bind{0n,r,G.EmptyEnv{}}}

def modeled(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {M.fn235591(record(ps,ts,hs),S.word(w)) ==
   dispatch(ts,w,M.fn235665(record(ps,ts,hs),S.word(w))) : S.Value}:
  {==}

def nested_whole(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {G.eval(outer_guard(),walk_inputs(record(ps,ts,hs),S.word(ty)),S.Exact{}) ==
   S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(ty),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(ty),S.length(S.table(ts)))),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))) : S.Value}:
  %raw_rounds(1n+S.rows(ts),ps,ts,hs,S.Word{ty},S.word(0n),walk_inputs(record(ps,ts,hs),S.word(ty))) :
  {G.eval(outer_guard(),walk_inputs(record(ps,ts,hs),S.word(ty)),S.Exact{}) ==
   S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(ty),S.word(0n)),
     S.binary(S.SignedLt{},S.Exact{},S.word(ty),S.length(S.table(ts)))),_) : S.Value}
  {==}

def prefix(other: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Block{G.Return{G.Boolean{False{}}}},
    G.Let{2n, G.Index{G.Member{0n, 5n}, G.Name{1n}},
    G.If{G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{0n, 6n}}, G.Block{G.Return{G.Boolean{True{}}}},
    G.If{G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{1n, 7n}}, G.Block{G.Return{G.Binary{S.SignedLt{}, G.Member{2n, 11n}, G.Integer{0n}}}},
    G.If{G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{2n, 5n}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{3n, 8n}}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{4n, 9n}}}, G.Binary{S.Eq{}, G.Member{2n, 0n}, G.Constant{5n, 13n}}}, G.Block{G.Return{G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{1n}, other}}}}},
    G.Return{G.Boolean{False{}}}}}}}}}

def partial_query(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +body: G.Expr) ->
  {G.execute(prefix(body),question(record(ps,ts,hs),S.word(w)),S.Exact{}) ==
    dispatch(ts,w,G.execute(body,walk_inputs(record(ps,ts,hs),S.word(w)),S.Exact{})) : S.Value}:
  {==}

def outer_test(q: G.Expr) -> G.Expr:
  G.Binary{S.And{},G.Binary{S.And{},G.Binary{S.SignedGe{},G.Name{4n},G.Integer{0n}},G.Binary{S.SignedLt{},G.Name{4n},G.Length{G.Member{3n,5n}}}},
    G.Let{3n,G.Name{3n},G.Let{4n,G.Name{4n},G.Let{5n,G.Integer{0n},G.LimitedRows{3n,5n,q}}}}}

def scans(+a: G.Expr) -> G.Expr:
  top(G.LimitedRows{6n,5n,a},G.LimitedRows{6n,5n,a})

def checking(+q: G.Expr, +a: G.Expr) -> G.Expr:
  top_calls(checked(G.LimitedRows{6n,5n,q},G.LimitedRows{6n,5n,a}),checked(G.LimitedRows{6n,5n,q},G.LimitedRows{6n,5n,a}))

def scoped_plain(+r: S.Value, +w: S.Value, +a: G.Expr) ->
  {G.prepare(prefix(scans(a)),question(r,w)) == prefix(G.prepare(scans(a),walk_inputs(r,w))) : G.Expr}:
  {==}

def scoped_guard(+r: S.Value, +w: S.Value, +p: G.Expr, +q: G.Expr, +a: G.Expr) ->
  {G.prepare(prefix(G.If{outer_test(p),checking(q,a),G.Abort{}}),question(r,w)) ==
    prefix(G.If{G.prepare(outer_test(p),walk_inputs(r,w)),G.prepare(checking(q,a),walk_inputs(r,w)),G.Abort{}}) : G.Expr}:
  {==}

def opens(+r: S.Value, +w: S.Value, +child: G.Expr) -> Type:
  {G.prepare(prefix(child),question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}

def plain_scope(+r: S.Value, +w: S.Value, +child: G.Expr, +a: G.Expr,
                same: {child == scans(a) : G.Expr}) -> opens(r,w,child):
  %Equal.sym(G.Expr,child,scans(a),same) : opens(r,w,_)
  scoped_plain(r,w,a)

def guarded_scope(+r: S.Value, +w: S.Value, +child: G.Expr, +p: G.Expr, +q: G.Expr, +a: G.Expr,
                  same: {child == G.If{outer_test(p),checking(q,a),G.Abort{}} : G.Expr}) -> opens(r,w,child):
  %Equal.sym(G.Expr,child,G.If{outer_test(p),checking(q,a),G.Abort{}},same) : opens(r,w,_)
  scoped_guard(r,w,p,q,a)

def use_scope(+r: S.Value, +w: S.Value, +root: G.Expr, +child: G.Expr,
              head: {root == prefix(child) : G.Expr}, step: opens(r,w,child)) ->
  {G.prepare(root,question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}:
  %Equal.sym(G.Expr,root,prefix(child),head) :
    {G.prepare(_,question(r,w)) == prefix(G.prepare(child,walk_inputs(r,w))) : G.Expr}
  step

def checked_body() -> G.Expr:
  G.If{outer_guard(),Checks.enforce(C.body1(),inner_rules()),G.Abort{}}

def whole_call() -> {Checks.enforce(C.tree(),Requires.rules()) == prefix(checked_body()) : G.Expr}:
  {==}

def expanded_call() -> {checked_body() == G.If{outer_test(table_test(outer_guard())),checking(table_test(condition()),raw()),G.Abort{}} : G.Expr}:
  {==}

def plain_open(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.prepare(C.tree(),question(record(ps,ts,hs),S.word(w))) ==
    prefix(G.prepare(C.body1(),walk_inputs(record(ps,ts,hs),S.word(w)))) : G.Expr}:
  use_scope(record(ps,ts,hs),S.word(w),C.tree(),C.body1(),{==},
    plain_scope(record(ps,ts,hs),S.word(w),C.body1(),raw(),source()))

def plain_query(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.eval(C.tree(),question(record(ps,ts,hs),S.word(w)),S.Exact{}) ==
    dispatch(ts,w,raw_query(record(ps,ts,hs),S.word(w))) : S.Value}:
  +body = G.prepare(C.body1(),walk_inputs(record(ps,ts,hs),S.word(w)))
  %Equal.sym(G.Expr,G.prepare(C.tree(),question(record(ps,ts,hs),S.word(w))),prefix(body),plain_open(ps,ts,hs,w)) :
    {G.execute(_,question(record(ps,ts,hs),S.word(w)),S.Exact{}) == dispatch(ts,w,raw_query(record(ps,ts,hs),S.word(w))) : S.Value}
  partial_query(ps,ts,hs,w,body)

def guarded_open(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.prepare(Checks.enforce(C.tree(),Requires.rules()),question(record(ps,ts,hs),S.word(w))) ==
    prefix(G.prepare(checked_body(),walk_inputs(record(ps,ts,hs),S.word(w)))) : G.Expr}:
  use_scope(record(ps,ts,hs),S.word(w),Checks.enforce(C.tree(),Requires.rules()),checked_body(),whole_call(),
    guarded_scope(record(ps,ts,hs),S.word(w),checked_body(),table_test(outer_guard()),table_test(condition()),raw(),expanded_call()))

def guarded_query(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.eval(Checks.enforce(C.tree(),Requires.rules()),question(record(ps,ts,hs),S.word(w)),S.Exact{}) ==
    dispatch(ts,w,checked_query(record(ps,ts,hs),S.word(w))) : S.Value}:
  +body = G.prepare(checked_body(),walk_inputs(record(ps,ts,hs),S.word(w)))
  %Equal.sym(G.Expr,G.prepare(Checks.enforce(C.tree(),Requires.rules()),question(record(ps,ts,hs),S.word(w))),prefix(body),guarded_open(ps,ts,hs,w)) :
    {G.execute(_,question(record(ps,ts,hs),S.word(w)),S.Exact{}) == dispatch(ts,w,checked_query(record(ps,ts,hs),S.word(w))) : S.Value}
  partial_query(ps,ts,hs,w,body)

# If the check succeeds, the model supplies an answer and the
# checked call agrees with the model. In particular, short circuits
# impose no condition on the result of a call that is never taken.
def Agrees(+a: S.Value, +b: S.Value) -> Type:
  Answer(a) & {b == a : S.Value}

def fixed_bit(+a: Bool) -> Agrees(S.bit(a),S.bit(a)):
  ((a,{==}),{==})

def either_bit(a: Bool, +b: Bool) -> Answer(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b))):
  match a:
    case True{}: yes()
    case False{}: (b,{==})

def otherwise(+v: S.Value, +b: Bool, proved: Answer(v)) -> Answer(S.binary(S.Or{},S.Exact{},v,S.bit(b))):
  (+a,same) = proved
  %Equal.sym(S.Value,v,S.bit(a),same) : Answer(S.binary(S.Or{},S.Exact{},_,S.bit(b)))
  either_bit(a,b)

def composite(+k: Nat) -> Answer(aggregate_type(S.word(k))):
  +a = Nat.is_eq(k,5n)
  +b = Nat.is_eq(k,8n)
  +c = Nat.is_eq(k,9n)
  +d = Nat.is_eq(k,13n)
  +x = S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b))
  otherwise(S.binary(S.Or{},S.Exact{},x,S.bit(c)),d,otherwise(x,c,either_bit(a,b)))

def deciding(+is_slice: Bool, +is_ref: Bool, +short: Bool, +k: S.Value, +a: S.Value) -> S.Value:
  S.choose(S.bit(is_slice),S.bit(True{}),S.choose(S.bit(is_ref),S.bit(short),S.choose(k,a,S.bit(False{}))))

def decided_kind(slice: Bool, ref: Bool, +short: Bool, group: Bool, +a: S.Value, +b: S.Value, +scan: S.Value,
                 ok: {S.choose(S.bit(group),scan,S.bit(True{})) == S.bit(True{}) : S.Value},
                 run: {scan == S.bit(True{}) : S.Value} -> Agrees(a,b)) ->
  Agrees(deciding(slice,ref,short,S.bit(group),a),deciding(slice,ref,short,S.bit(group),b)):
  match slice ref group:
    case True{} _ _: fixed_bit(True{})
    case False{} True{} _: fixed_bit(short)
    case False{} False{} False{}: fixed_bit(False{})
    case False{} False{} True{}: run(ok)

def observed_kind(+slice: Bool, +ref: Bool, +short: Bool, +k: S.Value, +a: S.Value, +b: S.Value, +scan: S.Value,
            +group: Bool, +same: {k == S.bit(group) : S.Value}, ok: {S.choose(k,scan,S.bit(True{})) == S.bit(True{}) : S.Value},
            run: {scan == S.bit(True{}) : S.Value} -> Agrees(a,b)) ->
  Agrees(deciding(slice,ref,short,k,a),deciding(slice,ref,short,k,b)):
  %Equal.sym(S.Value,k,S.bit(group),same) : Agrees(deciding(slice,ref,short,_,a),deciding(slice,ref,short,_,b))
  decided_kind(slice,ref,short,group,a,b,scan,%same : {S.choose(_,scan,S.bit(True{})) == S.bit(True{}) : S.Value} ok,run)

def by_kind(+slice: Bool, +ref: Bool, +short: Bool, +k: S.Value, +a: S.Value, +b: S.Value, +scan: S.Value,
            tag: Answer(k), ok: {S.choose(k,scan,S.bit(True{})) == S.bit(True{}) : S.Value},
            run: {scan == S.bit(True{}) : S.Value} -> Agrees(a,b)) ->
  Agrees(deciding(slice,ref,short,k,a),deciding(slice,ref,short,k,b)):
  (+group,same) = tag
  observed_kind(slice,ref,short,k,a,b,scan,group,same,ok,run)

def query_result(neg: Bool, less: Bool, inside: Bool, +row: List<&2,Nat>, +a: S.Value, +b: S.Value, +scan: S.Value,
                 ok: {willing(neg,less,inside,S.cell(row,0n),scan) == S.bit(True{}) : S.Value},
                 bound: {neg == False{} : Bool} -> V.Yes(less) -> V.Yes(inside),
                 run: {neg == False{} : Bool} -> V.Yes(less) -> {scan == S.bit(True{}) : S.Value} -> Agrees(a,b)) ->
  Agrees(holding(neg,inside,row,a),holding(neg,inside,row,b)):
  match neg less inside:
    case True{} _ _: fixed_bit(False{})
    case False{} False{} +j:
      Empty.absurd(Agrees(holding(False{},j,row,a),holding(False{},j,row,b)),Tk.yes(S.bit(False{}),ok))
    case False{} True{} False{}:
      Empty.absurd(Agrees(holding(False{},False{},row,a),holding(False{},False{},row,b)),V.never(bound({==},{==})))
    case False{} True{} True{}:
      +k = S.cell(row,0n)
      by_kind(Nat.is_eq(k,6n),Nat.is_eq(k,7n),Cmp.is_lt(Z.compare(S.cell(row,11n),0n)),aggregate_type(S.word(k)),a,b,scan,
        composite(k),ok,run({==},{==}))

def required(+a: Bool, +b: Bool, +c: S.Value, first_ok: V.Yes(a), second_ok: V.Yes(b),
             last_ok: {c == S.bit(True{}) : S.Value}) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),c) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,a,True{},first_ok) :
    {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(_),S.bit(b)),c) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,b,True{},second_ok) :
    {S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(True{}),S.bit(_)),c) == S.bit(True{}) : S.Value}
  last_ok

def combine_answer(+model: S.Value, +plain: S.Value, +checked: S.Value, +test: S.Value,
                   answer: Answer(model), raw_same: {model == plain : S.Value},
                   test_yes: {test == S.bit(True{}) : S.Value}, safe: {checked == plain : S.Value}) ->
  Agrees(model,S.choose(test,checked,S.Fault{})):
  (answer,
   %Equal.sym(S.Value,test,S.bit(True{}),test_yes) : {S.choose(_,checked,S.Fault{}) == model : S.Value}
   Equal.trans(S.Value,checked,plain,model,safe,Equal.sym(S.Value,model,plain,raw_same)))

def covered_call(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
                 +fit: {S.bits64(w) == w : Nat},
                 +allowed: {G.eval(outer_guard(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.EmptyEnv{}}},S.Exact{}) == S.bit(True{}) : S.Value},
                 seen: {walk_check(record(ps,ts,hs),S.word(w)) == S.bit(True{}) : S.Value}) ->
  Agrees(M.fn235665(record(ps,ts,hs),S.word(w)),checked_query(record(ps,ts,hs),S.word(w))):
  +r = record(ps,ts,hs)
  +x = S.word(w)
  combine_answer(M.fn235665(r,x),raw_query(r,x),G.eval(Checks.enforce(C.body1(),inner_rules()),walk_inputs(r,x),S.Exact{}),
                 walk_check(r,x),defined(ps,ts,hs,w,fit,allowed),translated(ps,ts,hs,w,fit),seen,call_same(ps,ts,hs,w,allowed))

def nested_run(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
               +fit: {S.bits64(w) == w : Nat}, plus: {Cmp.is_lt(Z.compare(w,0n)) == False{} : Bool},
               before: V.Yes(Cmp.is_lt(Z.compare(w,S.rows(ts)))),
               elements: {rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)) == S.bit(True{}) : S.Value}) ->
  Agrees(M.fn235665(record(ps,ts,hs),S.word(w)),checked_query(record(ps,ts,hs),S.word(w))):
  +r = record(ps,ts,hs)
  +x = S.word(w)
  +test = S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(w,0n))),
            S.bit(Cmp.is_lt(Z.compare(w,S.rows(ts))))),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)))
  +ok = required(Cmp.is_ge(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)),
                 not_below(Z.compare(w,0n),plus),before,elements)
  +allowed = Equal.trans(S.Value,G.eval(outer_guard(),G.Bind{4n,x,G.Bind{3n,r,G.EmptyEnv{}}},S.Exact{}),
                         test,S.bit(True{}),allowed_whole(ps,ts,hs,w),ok)
  seen = Equal.trans(S.Value,walk_check(r,x),test,S.bit(True{}),nested_whole(ps,ts,hs,w),ok)
  covered_call(ps,ts,hs,w,fit,allowed,seen)

def query_ok(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
             +fit: {S.bits64(w) == w : Nat},
             ok: {G.eval(Requires.entry(),question(record(ps,ts,hs),S.word(w)),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Agrees(dispatch(ts,w,M.fn235665(record(ps,ts,hs),S.word(w))),dispatch(ts,w,checked_query(record(ps,ts,hs),S.word(w)))):
  +r = record(ps,ts,hs)
  +x = S.word(w)
  +neg = Cmp.is_lt(Z.compare(w,0n))
  +less = Cmp.is_lt(Z.compare(w,S.rows(ts)))
  +inside = Nat.is_lt(w,S.rows(ts))
  +row = S.row_at(ts,w)
  +scan = rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))
  query_result(neg,less,inside,row,M.fn235665(r,x),checked_query(r,x),scan,
    %request(ps,ts,hs,w) : {_ == S.bit(True{}) : S.Value} ok,
    plus => before => lower_row(w,S.rows(ts),plus,before),
    plus => before => elements => nested_run(ps,ts,hs,w,fit,plus,before,elements))

def observed(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
             +fit: {S.bits64(w) == w : Nat}) ->
  {dispatch(ts,w,M.fn235665(record(ps,ts,hs),S.word(w))) ==
    G.eval(C.tree(),question(record(ps,ts,hs),S.word(w)),S.Exact{}) : S.Value}:
  +r = record(ps,ts,hs)
  +x = S.word(w)
  +plain = G.eval(C.tree(),question(r,x),S.Exact{})
  %Equal.sym(S.Value,M.fn235665(r,x),raw_query(r,x),translated(ps,ts,hs,w,fit)) :
    {dispatch(ts,w,_) == plain : S.Value}
  Equal.sym(S.Value,plain,dispatch(ts,w,raw_query(r,x)),plain_query(ps,ts,hs,w))

def named(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {question(record(ps,ts,hs),S.word64(ty)) == C.inputs(ps,ts,hs,ty) : G.Env}:
  {==}

def lifted(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
           +v: S.Value, same: {S.word(w) == v : S.Value}, +fit: {S.bits64(w) == w : Nat}) ->
  {S.predicate(M.fn235591(record(ps,ts,hs),v)) ==
    S.predicate(G.eval(C.tree(),question(record(ps,ts,hs),v),S.Exact{})) : Maybe<&2,Bool>}:
  +r = record(ps,ts,hs)
  +x = S.word(w)
  +plain = G.eval(C.tree(),question(r,x),S.Exact{})
  %same : {S.predicate(M.fn235591(r,_)) == S.predicate(G.eval(C.tree(),question(r,_),S.Exact{})) : Maybe<&2,Bool>}
  %Equal.trans(S.Value,M.fn235591(r,x),dispatch(ts,w,M.fn235665(r,x)),plain,
                modeled(ps,ts,hs,w),observed(ps,ts,hs,w,fit)) :
    {S.predicate(M.fn235591(r,x)) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def translation(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: Nat) ->
  {M.run(ps,ts,hs,ty) == S.predicate(G.eval(C.tree(),C.inputs(ps,ts,hs,ty),S.Exact{})) : Maybe<&2,Bool>}:
  %named(ps,ts,hs,ty) : {M.run(ps,ts,hs,ty) == S.predicate(G.eval(C.tree(),_,S.Exact{})) : Maybe<&2,Bool>}
  lifted(ps,ts,hs,S.bits64(ty),S.word64(ty),word(ty),fits(ty))

def has_answer(+a: S.Value, +b: S.Value, result: Agrees(a,b)) -> Answer(a):
  (answer,_) = result
  answer

def same_result(+a: S.Value, +b: S.Value, result: Agrees(a,b)) -> {b == a : S.Value}:
  (_,same) = result
  same

def Laws.defined(p0,p1,p2,p3,ok):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +r = record(p0,p1,p2)
  +w = S.bits64(p3)
  +x = S.word(w)
  answer = has_answer(dispatch(p1,w,M.fn235665(r,x)),dispatch(p1,w,checked_query(r,x)),query_ok(p0,p1,p2,w,fits(p3),ok))
  boolean(M.fn235591(r,x),finish(M.fn235591(r,x),dispatch(p1,w,M.fn235665(r,x)),modeled(p0,p1,p2,w),answer))

def Safety.total(p0,p1,p2,p3,ok):
  Laws.defined(p0,p1,p2,p3,ok)

# Row zero has no children. Its kind takes the default branch.
def Safety.satisfiable():
  ([],([[1n]],([],(0n,{==}))))

def call_lifted(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat,
                +v: S.Value, same: {S.word(w) == v : S.Value}, +fit: {S.bits64(w) == w : Nat},
                ok: {G.eval(Requires.entry(),question(record(ps,ts,hs),S.word(w)),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(Checks.enforce(C.tree(),Requires.rules()),question(record(ps,ts,hs),v),S.Exact{}) ==
    G.eval(C.tree(),question(record(ps,ts,hs),v),S.Exact{}) : S.Value}:
  +r = record(ps,ts,hs)
  +x = S.word(w)
  +actual = G.eval(Checks.enforce(C.tree(),Requires.rules()),question(r,x),S.Exact{})
  +plain = G.eval(C.tree(),question(r,x),S.Exact{})
  +it = dispatch(ts,w,M.fn235665(r,x))
  match_call = same_result(it,dispatch(ts,w,checked_query(r,x)),query_ok(ps,ts,hs,w,fit,ok))
  %same : {G.eval(Checks.enforce(C.tree(),Requires.rules()),question(r,_),S.Exact{}) ==
    G.eval(C.tree(),question(r,_),S.Exact{}) : S.Value}
  Equal.trans(S.Value,actual,it,plain,
    Equal.trans(S.Value,actual,dispatch(ts,w,checked_query(r,x)),it,guarded_query(ps,ts,hs,w),match_call),
    observed(ps,ts,hs,w,fit))

def Safety.calls(p0,p1,p2,p3,allowed):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  %named(p0,p1,p2,p3) : {G.eval(Checks.enforce(C.tree(),Requires.rules()),_,S.Exact{}) == G.eval(C.tree(),_,S.Exact{}) : S.Value}
  call_lifted(p0,p1,p2,S.bits64(p3),S.word64(p3),word(p3),fits(p3),allowed)
