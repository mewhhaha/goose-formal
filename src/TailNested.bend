import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./RegionCacheSource.bend as Y
import ./MemoRows.bend as Rows
import ./NestedModel.bend as K
import ./RegionModel.bend as W
import ./RegionRule.bend as R
import ./RelativeAgree.bend as A
import ./Semantics.bend as S
import ./SizeBounds.bend as Bounds
import ./SizeClass.bend as D
import ./StorageAgree.bend as F
import ./StorageCache.bend as E
import ./TailCache.bend as Cache
import ./TailAgree.bend as T
import ./TailModel.bend as P
import ./TailRooted.bend as C
import ./TailRule.bend as U
import ./TailScan.bend as Z
import ./TailValue.bend as V
import ./SharedSize.bend as L

# The queries that the model nests, on whole values.
def fixed(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) ->
  {M.fn716966(Y.input(xs,ys),S.word(k)) == X.value(xs,U.fixed(U.Plain{S.Exact{}},xs,ys,k)) : S.Value}:
  F.query_result(xs,ys,k)

def relative(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) ->
  {M.fn716735(Y.input(xs,ys),S.word(k),S.bit(True{})) == X.value(xs,U.relative(U.Plain{S.Exact{}},xs,ys,k)) : S.Value}:
  A.query_result(True{},xs,ys,k)

def self(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) ->
  {M.fn713222(Y.input(xs,ys),S.word(k)) == X.value(xs,U.self(U.Plain{S.Exact{}},xs,ys,k)) : S.Value}:
  K.self(xs,ys,k)

def width(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) ->
  {M.fn714427(Y.input(xs,ys),S.word(k)) == R.result(S.Exact{},xs,ys,k) : S.Value}:
  W.query(xs,ys,k)

# The scan of the prefix fields in the model.
def fixed_at(+r: S.Value,+j: S.Value) -> S.Value:
  M.fn716966(r,S.widen32(V.node(r,j,10n)))

def width_at(+q: S.Value,+r: S.Value,+j: S.Value) -> S.Value:
  M.fn714427(r,S.widen32(V.node(r,j,10n)))

def scan_step(+n: Nat,+r: S.Value,+j: S.Value,+i: S.Value) ->
  {N.tail_scan(1n+n,r,j,i) == S.choose(Z.test(r,j,i),Z.body(+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(n,r,j,i),r,j),
    V.both(S.bit(False{}),r)) : S.Value}:
  {==}

def Scan(+n: Nat,+xs: U.Rows(),+i: Nat) -> Type:
  @+zs: U.Rows() -> @+j: Nat ->
  {N.tail_scan(n,Y.input(xs,zs),S.word(j),S.word(i)) == X.value(xs,U.flip(U.scan(n,U.Plain{S.Exact{}},i,xs,zs,S.link(True{},j)))) : S.Value}

def fixed_read(+xs: U.Rows(),+zs: U.Rows(),+j: Nat,live: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  Z.Fixed(U.Plain{S.Exact{}},xs,zs,j,D.wide(S.row_at(xs,j),10n),fixed_at):
  +k = D.wide(S.row_at(xs,j),10n)
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},live) :
    {M.fn716966(Y.input(xs,zs),S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,j),10n))))) == X.value(xs,U.fixed(U.Plain{S.Exact{}},xs,zs,k)) : S.Value}
  fixed(xs,zs,k)

def width_read(+m: Nat,+xs: U.Rows(),+j: Nat,live: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  Z.Width(m,U.Plain{S.Exact{}},xs,j,D.wide(S.row_at(xs,j),10n),width_at):
  +_ => +zs => +_ =>
    +k = D.wide(S.row_at(xs,j),10n)
    +goal = X.value(xs,U.flip(U.width(U.Plain{S.Exact{}},xs,zs,k)))
    %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},live) :
      {V.flow(M.fn714427(Y.input(xs,zs),S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,j),10n))))),+t => +z => V.both(Z.none(S.first(t)),z)) == goal : S.Value}
    %Equal.sym(S.Value,M.fn714427(Y.input(xs,zs),S.word(k)),R.result(S.Exact{},xs,zs,k),width(xs,zs,k)) :
      {V.flow(_,+t => +z => V.both(Z.none(S.first(t)),z)) == goal : S.Value}
    Z.zeroed(xs,R.run(S.schedule(1n+S.rows(zs),1n+S.rows(xs)),S.Exact{},1n,xs,zs,D.At{k},0n))

def scan(+n: Nat,+xs: U.Rows(),+i: Nat) -> Scan(n,xs,i):
  match n:
    case 0n: +zs => +j => {==}
    case 1n+ +m:
      +zs => +j =>
        +k = S.link(True{},j)
        +r = Y.input(xs,zs)
        +row = S.row_at(xs,k)
        +sign = D.nonnegative(k)
        +live = Nat.is_lt(i,S.rows(zs))
        +other = Nat.is_ne(k,S.cell(S.row_at(zs,i),16n))
        +goal = X.value(xs,U.flip(U.scan(1n+m,U.Plain{S.Exact{}},i,xs,zs,k)))
        %Equal.sym(S.Value,N.tail_scan(1n+m,r,S.word(j),S.word(i)),
          S.choose(Z.test(r,S.word(j),S.word(i)),Z.body(+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(m,r,j,S.word(i)),r,S.word(j)),
            T.reply(xs,False{},zs)),scan_step(m,r,S.word(j),S.word(i))) : {_ == goal : S.Value}
        %Equal.sym(S.Value,Z.test(r,S.word(j),S.word(i)),Z.more(sign,live,other),Z.guard(xs,zs,i,j)) :
          {S.choose(_,Z.body(+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(m,r,j,S.word(i)),r,S.word(j)),
            T.reply(xs,False{},zs)) == goal : S.Value}
        Z.turn(xs,zs,sign,live,other,Nat.is_lt(k,S.rows(xs)),
          Z.body(+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(m,r,j,S.word(i)),r,S.word(j)),
          T.reply(xs,False{},zs),
          U.also(Z.here(U.Plain{S.Exact{}},xs,zs,k),+ws => U.scan(m,U.Plain{S.Exact{}},i,xs,ws,D.wide(row,6n)),U.keep(False{})),{==},
          +ok => Z.entered(S.rows(zs),xs,zs,j,Z.here(U.Plain{S.Exact{}},xs,zs,k),Z.held(S.rows(zs),U.Plain{S.Exact{}},xs,zs,k,{==}),+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(m,r,j,S.word(i)),
            +ws => U.scan(m,U.Plain{S.Exact{}},i,xs,ws,D.wide(row,6n)),ok,
            Z.visited(S.rows(zs),U.Plain{S.Exact{}},xs,zs,{==},k,fixed_at,width_at,ok,fixed_read(xs,zs,k,ok),width_read(S.rows(zs),xs,k,ok)),
            +ws => +_ => scan(m,xs,i)(ws,S.cell(row,6n))),
          +no => Z.missing(xs,zs,j,+r => +at => Z.hit(fixed_at,width_at,r,at),+_ => +r => +j => N.tail_scan(m,r,j,S.word(i)),no))

def class(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {V.flow(M.fn712481(Y.input(xs,ys),S.word(i)),+q => +w => V.both(V.eq(S.first(q),2n),w)) == X.value(xs,U.size(U.Plain{S.Exact{}},xs,ys,i)) : S.Value}:
  +r = X.classify(xs,ys,i,S.Exact{})
  %Equal.sym(S.Value,M.fn712481(Y.input(xs,ys),S.word(i)),D.value(xs,r),L.classifies(1n+S.rows(ys),1n+S.rows(xs),xs,ys,i)) :
    {V.flow(_,+q => +w => V.both(V.eq(S.first(q),2n),w)) == X.value(xs,U.heavy(r)) : S.Value}
  Z.weighed(xs,r)

def root(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {M.fn21026(Y.input(xs,ys),S.word(i)) == T.rooted(xs,S.row_at(ys,i)) : S.Value}:
  C.rooted(xs,ys,i,inside)

def get(+ys: U.Rows(),+xs: U.Rows(),+i: Nat,+k: Nat) ->
  {M.fn712270(Y.input(xs,ys),S.word(i),S.word(k)) == E.read(False{},S.Exact{},ys,i,k) : S.Value}:
  {==}

def save(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+b: Bool,+k: Nat) ->
  {M.fn712340(Y.input(xs,ys),S.word(i),S.word(k),S.bit(b)) ==
   E.checked(False{},S.Exact{},xs,ys,i,k,X.code(b),Rows.valid(Nat.is_lt(i,S.rows(ys)),Bounds.small(i))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def unflipped(+xs: U.Rows(),+r: X.Reply) ->
  {V.flow(X.value(xs,U.flip(r)),+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def fields(+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+j: Nat) ->
  {V.flow(N.tail_visit(Y.input(xs,zs),S.word(j),S.word(i)),+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)) ==
   X.value(xs,T.fields(U.Plain{S.Exact{}},xs,zs,i,j)) : S.Value}:
  +r = T.fields(U.Plain{S.Exact{}},xs,zs,i,j)
  %Equal.sym(S.Value,N.tail_scan(1n+S.rows(xs),Y.input(xs,zs),S.word(j),S.word(i)),X.value(xs,U.flip(r)),scan(1n+S.rows(xs),xs,i)(zs,j)) :
    {V.flow(_,+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)) == X.value(xs,r) : S.Value}
  unflipped(xs,r)

def element(+xs: U.Rows(),+zs: U.Rows(),+live: Bool,+k: Nat) ->
  {M.fn716735(Y.input(xs,zs),S.within(live,S.word(k)),S.bit(True{})) ==
   X.value(xs,Bool.pick(X.Reply,live,U.relative(U.Plain{S.Exact{}},xs,zs,k),X.Failed{})) : S.Value}:
  match live:
    case True{}: relative(xs,zs,k)
    case False{}: {==}

def load(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {M.fn712270(Y.input(xs,ys),S.word(i),S.word(24n)) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value}:
  %Equal.sym(S.Value,M.fn712270(Y.input(xs,ys),S.word(i),S.word(24n)),E.read(False{},S.Exact{},ys,i,24n),get(ys,xs,i,24n)) :
    {_ == S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value}
  Cache.loaded(U.Plain{S.Exact{}},ys,i)

def putter(+xs: U.Rows(),+i: Nat,+shift: Nat,+same: {24n == shift : Nat}) ->
  T.Saved(U.Plain{S.Exact{}},xs,i,_ => +r => +i => +b => M.fn712340(r,i,S.word(shift),b),V.base(G.EmptyEnv{},S.word(0n),S.word(i))):
  +ok => +b => +zs =>
    %same : {M.fn712340(Y.input(xs,zs),S.word(i),S.word(_),S.bit(b)) == S.within(Nat.is_lt(i,S.rows(zs)),Y.input(xs,U.changed(zs,i,b))) : S.Value}
    Cache.put(U.Plain{S.Exact{}},xs,zs,i,b,+k => M.fn712340(Y.input(xs,zs),S.word(i),S.word(k),S.bit(b)),ok,+k => save(xs,zs,i,b,k))

def reader(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+shift: Nat,+same: {24n == shift : Nat}) ->
  {M.fn712270(Y.input(xs,ys),S.word(i),S.word(shift)) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value}:
  %same : {M.fn712270(Y.input(xs,ys),S.word(i),S.word(_)) ==
    S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value}
  load(xs,ys,i)

# One level of the model at any shift. A concrete one must not meet the
# whole body, or the checker would unfold its clear mask.
def level(+m: Nat,+shift: Nat,-below: @+r: S.Value -> @+i: S.Value -> S.Value,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
          down: @+zs: U.Rows() -> @+k: Nat -> {below(Y.input(xs,zs),S.word(k)) == X.value(xs,U.run(m,U.Plain{S.Exact{}},xs,zs,k)) : S.Value},
          read: {M.fn712270(Y.input(xs,ys),S.word(i),S.word(shift)) ==
            S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),E.encode(U.lookup(ys,i))) : S.Value},
          put: T.Saved(U.Plain{S.Exact{}},xs,i,_ => +r => +i => +b => M.fn712340(r,i,S.word(shift),b),V.base(G.EmptyEnv{},S.word(0n),S.word(i)))) ->
  {N.tail_level(shift,Y.input(xs,ys),S.word(i),below) == X.value(xs,U.run(1n+m,U.Plain{S.Exact{}},xs,ys,i)) : S.Value}:
  +r = Y.input(xs,ys)
  %Equal.sym(S.Value,N.tail_level(shift,r,S.word(i),below),
    V.query(_ => +r => +i => M.fn712270(r,i,S.word(shift)),_ => +r => +i => M.fn21026(r,i),_ => +r => +i => M.fn712481(r,i),
      _ => +r => +i => M.fn713222(r,i),_ => below,
      _ => +r => +j => +row => V.flow(N.tail_visit(r,j,row),+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)),
      _ => +r => +i => M.fn716735(r,i,S.bit(True{})),_ => +r => +i => M.fn716735(r,i,S.bit(True{})),
      _ => +r => +i => +b => M.fn712340(r,i,S.word(shift),b),G.EmptyEnv{},r,S.word(i)),P.unfold(shift,r,S.word(i),below)) :
    {_ == X.value(xs,U.run(1n+m,U.Plain{S.Exact{}},xs,ys,i)) : S.Value}
  T.query(S.rows(ys),U.Plain{S.Exact{}},xs,ys,{==},i,m,
    _ => +r => +i => M.fn712270(r,i,S.word(shift)),_ => +r => +i => M.fn21026(r,i),_ => +r => +i => M.fn712481(r,i),
    _ => +r => +i => M.fn713222(r,i),_ => below,
    _ => +r => +j => +row => V.flow(N.tail_visit(r,j,row),+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)),
    _ => +r => +i => M.fn716735(r,i,S.bit(True{})),_ => +r => +i => M.fn716735(r,i,S.bit(True{})),
    _ => +r => +i => +b => M.fn712340(r,i,S.word(shift),b),G.EmptyEnv{},
    read,+inside => root(xs,ys,i,inside),class(xs,ys,i),
    +ws => +_ => +k => self(xs,ws,k),
    +_ => +_ => +k => +zs => +_ => down(zs,k),
    +_ => +_ => +_ => +_ => +_ => +_ => +zs => +_ => +j => fields(xs,zs,i,j),
    +_ => +_ => +k => +_ => +_ => +_ => +_ => +_ => +_ => +zs => +_ => element(xs,zs,Nat.is_lt(k,S.rows(zs)),S.cell(S.row_at(zs,k),1n)),
    +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +zs => +_ => relative(xs,zs,i),put)

def model(+n: Nat,+shift: Nat,+same: {24n == shift : Nat},+xs: U.Rows()) ->
  @+ys: U.Rows() -> @+i: Nat -> {N.tail_model(n,shift,Y.input(xs,ys),S.word(i)) == X.value(xs,U.run(1n+n,U.Plain{S.Exact{}},xs,ys,i)) : S.Value}:
  match n:
    case 0n: +ys => +i =>
      level(0n,shift,+r => +i => S.Fault{},xs,ys,i,+zs => +k => {==},reader(xs,ys,i,shift,same),putter(xs,i,shift,same))
    case 1n+ +m: +ys => +i =>
      level(1n+m,shift,+r => +i => N.tail_model(m,shift,r,i),xs,ys,i,model(m,shift,same,xs),reader(xs,ys,i,shift,same),putter(xs,i,shift,same))
