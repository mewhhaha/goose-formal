import Base
import ./BINDINGS.bend as Slot
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./RelativeCache.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Q
import ./SizeClass.bend as D
import ./SizeTotal.bend as Z
import ./StageRule.bend as K
import ./StorageCache.bend as E
import ./StorageGraph.bend as H
import ./TailCount.bend as N
import ./TailRule.bend as U
import ./TailValue.bend as V

# The shared steps of the source and the model compute the rule. Each
# nested query is a parameter with one hypothesis, at the exact environment
# where the source runs it.
def reply(+xs: U.Rows(),+b: Bool,+zs: U.Rows()) -> S.Value:
  X.value(xs,X.Flagged{b,zs})

def Next(+m: Nat,-xs: U.Rows(),-next: V.Then(),-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply) -> Type:
  @+b: Bool -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  {next(reply(xs,b,zs),Y.input(xs,zs)) == X.value(xs,U.also(X.Flagged{b,zs},yes,no)) : S.Value}

# Continue after a nested query, on the rows that it left.
def flow(+m: Nat,+xs: U.Rows(),+r: X.Reply,-next: V.Then(),-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
         size: N.Count(m,r),go: Next(m,xs,next,yes,no)) -> {V.flow(X.value(xs,r),next) == X.value(xs,U.also(r,yes,no)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: go(b,zs,size)

def plain(+xs: U.Rows(),+r: X.Reply) -> {V.plain(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

# One nested step whose value is already known.
def after(+m: Nat,+xs: U.Rows(),-v: S.Value,+r: X.Reply,-next: V.Then(),-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
          same: {v == X.value(xs,r) : S.Value},size: N.Count(m,r),go: Next(m,xs,next,yes,no)) ->
  {V.flow(v,next) == X.value(xs,U.also(r,yes,no)) : S.Value}:
  %Equal.sym(S.Value,v,X.value(xs,r),same) : {V.flow(_,next) == X.value(xs,U.also(r,yes,no)) : S.Value}
  flow(m,xs,r,next,yes,no,size,go)

def settled(+xs: U.Rows(),-v: S.Value,+r: X.Reply,same: {v == X.value(xs,r) : S.Value}) ->
  {V.plain(v) == X.value(xs,r) : S.Value}:
  %Equal.sym(S.Value,v,X.value(xs,r),same) : {V.plain(_) == X.value(xs,r) : S.Value}
  plain(xs,r)

def flag(+xs: U.Rows(),+b: Bool,+zs: U.Rows()) ->
  {S.choose(S.bit(b),reply(xs,True{},zs),reply(xs,True{},zs)) ==
   X.value(xs,U.also(X.Flagged{b,zs},U.keep(True{}),U.keep(True{}))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def kept(+xs: U.Rows(),+r: X.Reply) ->
  {V.flow(X.value(xs,r),+q => +w => S.choose(S.first(q),V.both(S.bit(True{}),w),V.both(S.bit(False{}),w))) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def second_env(+env: G.Env,+xs: U.Rows(),+b: Bool,+zs: U.Rows()) -> G.Env:
  G.Bind{Slot.tail126(),S.bit(b),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail125(),reply(xs,b,zs),env}}}

def tail(+check: U.Mode,+xs: U.Rows(),+k: Nat,+rec: Bool) -> @+zs: U.Rows() -> X.Reply:
  +zs => Bool.pick(X.Reply,rec,X.Flagged{True{},zs},U.element(check,xs,zs,k))

# The element comes from a column. A row that is gone stops the call.
def Relative(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,-f: V.Call(),+env: G.Env) -> Type:
  {f(env,Y.input(xs,zs),S.within(Nat.is_lt(k,S.rows(zs)),S.word(S.cell(S.row_at(zs,k),1n)))) ==
   X.value(xs,U.element(check,xs,zs,k)) : S.Value}

def Second(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,-f: V.Call(),+env: G.Env) -> Type:
  @+b: Bool -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  {f(second_env(env,xs,b,zs),Y.input(xs,zs),S.word(i)) == X.value(xs,U.relative(check,xs,zs,i)) : S.Value}

def ending(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+array: Bool,+rec: Bool,
           -first: V.Call(),+env: G.Env,one: {Bool.or(array,rec) == True{} : Bool},ask: Relative(check,xs,zs,k,first,env)) ->
  {V.ending(first,env,Y.input(xs,zs),S.word(k),S.bit(array),S.bit(rec)) == X.value(xs,tail(check,xs,k,rec)(zs)) : S.Value}:
  match array rec:
    case _ True{}: {==}
    case True{} False{}: ask
    case False{} False{}: Z.impossible({V.ending(first,env,Y.input(xs,zs),S.word(k),S.bit(False{}),S.bit(False{})) ==
      X.value(xs,tail(check,xs,k,False{})(zs)) : S.Value},one)

def either(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+b: Bool,+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},-second: V.Call(),+env: G.Env,ask: Second(m,check,xs,i,second,env)) ->
  {V.plain(V.either(second,second_env(env,xs,b,zs),Y.input(xs,zs),S.word(i),S.bit(b))) ==
   X.value(xs,U.linked(check,xs,i,X.Flagged{b,zs})) : S.Value}:
  match b:
    case True{}: settled(xs,V.either(second,second_env(env,xs,True{},zs),Y.input(xs,zs),S.word(i),S.bit(True{})),
      U.linked(check,xs,i,X.Flagged{True{},zs}),
      after(m,xs,second(second_env(env,xs,True{},zs),Y.input(xs,zs),S.word(i)),U.relative(check,xs,zs,i),
        +q => +w => S.choose(S.first(q),V.both(S.bit(True{}),w),V.both(S.bit(True{}),w)),U.keep(True{}),U.keep(True{}),
        ask(True{},zs,ok),N.relative(m,check,xs,i)(zs,ok),+c => +ws => +_ => flag(xs,c,ws)))
    case False{}: settled(xs,V.either(second,second_env(env,xs,False{},zs),Y.input(xs,zs),S.word(i),S.bit(False{})),
      U.linked(check,xs,i,X.Flagged{False{},zs}),
      (%Equal.sym(S.Value,second(second_env(env,xs,False{},zs),Y.input(xs,zs),S.word(i)),X.value(xs,U.relative(check,xs,zs,i)),ask(False{},zs,ok)) :
        {V.flow(_,+q => +w => S.choose(S.first(q),V.both(S.bit(True{}),w),V.both(S.bit(False{}),w))) ==
         X.value(xs,U.relative(check,xs,zs,i)) : S.Value}
      kept(xs,U.relative(check,xs,zs,i))))

def linked(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+i: Nat,+k: Nat,+array: Bool,+rec: Bool,
           -first: V.Call(),-second: V.Call(),+env: G.Env,one: {Bool.or(array,rec) == True{} : Bool},
           ask: Relative(check,xs,zs,k,first,env),again: Second(m,check,xs,i,second,env)) ->
  {V.linked(first,second,env,Y.input(xs,zs),S.word(i),S.word(k),S.bit(array),S.bit(rec)) ==
   X.value(xs,U.linked(check,xs,i,tail(check,xs,k,rec)(zs))) : S.Value}:
  after(m,xs,V.ending(first,env,Y.input(xs,zs),S.word(k),S.bit(array),S.bit(rec)),tail(check,xs,k,rec)(zs),
    +q => +w => S.bind(S.first(q),+b => V.plain(V.either(second,G.Bind{Slot.tail126(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail125(),q,env}}},w,S.word(i),b))),
    +ws => U.also(U.relative(check,xs,ws,i),U.keep(True{}),U.keep(True{})),+ws => U.relative(check,xs,ws,i),
    ending(check,xs,zs,k,array,rec,first,env,one,ask),
    N.pick(m,rec,X.Flagged{True{},zs},U.element(check,xs,zs,k),ok,N.element(m,check,xs,k)(zs,ok)),
    +b => +ws => +ok => either(m,check,xs,i,b,ws,ok,second,env,again))

def scan_env(+env: G.Env,+j: Nat) -> G.Env:
  G.Bind{Slot.tail53(),S.word(j),G.Bind{Slot.tail52(),S.bit(True{}),env}}

def prefix_env(+env: G.Env,+xs: U.Rows(),+zs: U.Rows(),+j: Nat) -> G.Env:
  G.Bind{Slot.tail52(),S.bit(True{}),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail110(),reply(xs,True{},zs),scan_env(env,j)}}}

def fields(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+j: Nat) -> X.Reply:
  U.scan(1n+S.rows(xs),check,i,xs,zs,S.link(True{},j))

def Scan(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,-f: V.Scan(),+env: G.Env) -> Type:
  @+j: Nat -> {f(scan_env(env,j),Y.input(xs,zs),S.word(j),S.word(i)) == X.value(xs,fields(check,xs,zs,i,j)) : S.Value}

def First(+m: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat,-f: V.Call(),+env: G.Env) -> Type:
  @+j: Nat -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> Relative(check,xs,zs,k,f,prefix_env(env,xs,zs,j))

def Again(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,-f: V.Call(),+env: G.Env) -> Type:
  @+j: Nat -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> Second(m,check,xs,i,f,prefix_env(env,xs,zs,j))

def accept(+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool) -> @+zs: U.Rows() -> X.Reply:
  +zs => U.linked(check,xs,i,tail(check,xs,k,rec)(zs))

# What follows the first field: the scan, then both tail questions.
def begun(scan: V.Scan(),first: V.Call(),second: V.Call(),+env: G.Env,+r: S.Value,+i: S.Value,+k: S.Value,
          +array: S.Value,+rec: S.Value) -> @+j: S.Value -> S.Value:
  +j => V.bound(scan(G.Bind{Slot.tail53(),j,G.Bind{Slot.tail52(),S.bit(True{}),env}},r,j,i),+q => +w => +b =>
    V.plain(S.choose(b,V.linked(first,second,G.Bind{Slot.tail52(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail110(),q,G.Bind{Slot.tail53(),j,G.Bind{Slot.tail52(),S.bit(True{}),env}}}}},
      w,i,k,array,rec),V.both(S.bit(False{}),w))))

def decided(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,+array: Bool,+rec: Bool,+j: Nat,
            -first: V.Call(),-second: V.Call(),+env: G.Env,+b: Bool,+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},one: {Bool.or(array,rec) == True{} : Bool},
            ask: First(m,check,xs,k,first,env),again: Again(m,check,xs,i,second,env)) ->
  {V.plain(S.choose(S.bit(b),V.linked(first,second,G.Bind{Slot.tail52(),S.bit(b),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail110(),reply(xs,b,zs),scan_env(env,j)}}},
     Y.input(xs,zs),S.word(i),S.word(k),S.bit(array),S.bit(rec)),reply(xs,False{},zs))) ==
   X.value(xs,U.also(X.Flagged{b,zs},accept(check,xs,i,k,rec),U.keep(False{}))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: settled(xs,V.linked(first,second,prefix_env(env,xs,zs,j),Y.input(xs,zs),S.word(i),S.word(k),S.bit(array),S.bit(rec)),
      accept(check,xs,i,k,rec)(zs),linked(m,check,xs,zs,ok,i,k,array,rec,first,second,prefix_env(env,xs,zs,j),one,ask(j,zs,ok),again(j,zs,ok)))

def begins(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+i: Nat,+k: Nat,+array: Bool,+rec: Bool,+live: Bool,+j: Nat,
           -scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,one: {Bool.or(array,rec) == True{} : Bool},
           walk: Scan(check,xs,zs,i,scan,env),ask: First(m,check,xs,k,first,env),again: Again(m,check,xs,i,second,env)) ->
  {S.bind(S.within(live,S.word(j)),begun(scan,first,second,env,Y.input(xs,zs),S.word(i),S.word(k),S.bit(array),S.bit(rec))) ==
   X.value(xs,U.also(Bool.pick(X.Reply,live,fields(check,xs,zs,i,j),X.Failed{}),accept(check,xs,i,k,rec),U.keep(False{}))) : S.Value}:
  match live:
    case False{}: {==}
    case True{}: after(m,xs,scan(scan_env(env,j),Y.input(xs,zs),S.word(j),S.word(i)),fields(check,xs,zs,i,j),
      +q => +w => S.bind(S.first(q),+b => V.plain(S.choose(b,V.linked(first,second,
        G.Bind{Slot.tail52(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail110(),q,scan_env(env,j)}}},w,S.word(i),S.word(k),S.bit(array),S.bit(rec)),V.both(S.bit(False{}),w)))),
      accept(check,xs,i,k,rec),U.keep(False{}),walk(j),N.fields(1n+S.rows(xs),m,check,i,xs,S.link(True{},j))(zs,ok),
      +b => +ws => +ok => decided(m,check,xs,i,k,array,rec,j,first,second,env,b,ws,ok,one,ask,again))

def prefixed(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+i: Nat,+k: Nat,+array: Bool,+rec: Bool,+live: Bool,+decl: Nat,
             -scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,one: {Bool.or(array,rec) == True{} : Bool},
             walk: Scan(check,xs,zs,i,scan,env),ask: First(m,check,xs,k,first,env),again: Again(m,check,xs,i,second,env)) ->
  {S.bind(V.node(Y.input(xs,zs),S.within(live,S.word(decl)),4n),
     begun(scan,first,second,env,Y.input(xs,zs),S.word(i),S.word(k),S.bit(array),S.bit(rec))) ==
   X.value(xs,U.also(Bool.pick(X.Reply,live,U.node(xs,decl,4n,+j => U.scan(1n+S.rows(xs),check,i,xs,zs,j)),X.Failed{}),
     accept(check,xs,i,k,rec),U.keep(False{}))) : S.Value}:
  match live:
    case False{}: {==}
    case True{}: begins(m,check,xs,zs,ok,i,k,array,rec,Nat.is_lt(decl,S.rows(xs)),S.cell(S.row_at(xs,decl),4n),scan,first,second,env,one,walk,ask,again)

# One of the two kinds of tail was found.
def candidate(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+i: Nat,+k: Nat,+array: Bool,+rec: Bool,
              -scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,one: {Bool.or(array,rec) == True{} : Bool},
              walk: Scan(check,xs,zs,i,scan,env),ask: First(m,check,xs,k,first,env),again: Again(m,check,xs,i,second,env)) ->
  {V.after(scan,first,second,env,Y.input(xs,zs),S.word(i),S.word(i),S.word(k),S.bit(array),S.bit(rec)) ==
   X.value(xs,U.after(check,xs,zs,i,tail(check,xs,k,rec))) : S.Value}:
  match array rec:
    case True{} True{}: prefixed(m,check,xs,zs,ok,i,k,True{},True{},Nat.is_lt(i,S.rows(zs)),S.cell(S.row_at(zs,i),3n),scan,first,second,env,one,walk,ask,again)
    case True{} False{}: prefixed(m,check,xs,zs,ok,i,k,True{},False{},Nat.is_lt(i,S.rows(zs)),S.cell(S.row_at(zs,i),3n),scan,first,second,env,one,walk,ask,again)
    case False{} True{}: prefixed(m,check,xs,zs,ok,i,k,False{},True{},Nat.is_lt(i,S.rows(zs)),S.cell(S.row_at(zs,i),3n),scan,first,second,env,one,walk,ask,again)
    case False{} False{}: Z.impossible({V.after(scan,first,second,env,Y.input(xs,zs),S.word(i),S.word(i),S.word(k),S.bit(False{}),S.bit(False{})) ==
      X.value(xs,U.after(check,xs,zs,i,tail(check,xs,k,False{}))) : S.Value},one)

def Run(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),-f: V.Call(),+env: G.Env) -> Type:
  @+k: Nat -> {f(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)) == X.value(xs,U.self(check,xs,zs,k)) : S.Value}

def turned(+xs: U.Rows(),+b: Bool,+zs: U.Rows()) ->
  {reply(xs,Bool.not(b),zs) == X.value(xs,U.also(X.Flagged{b,zs},U.keep(False{}),U.keep(True{}))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def flipped(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+k: Nat,-run: V.Call(),+env: G.Env,ask: Run(check,xs,zs,run,env)) ->
  {V.flow(run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),+q => +w => V.both(S.invert(S.first(q)),w)) ==
   X.value(xs,U.flip(U.self(check,xs,zs,k))) : S.Value}:
  after(m,xs,run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),U.self(check,xs,zs,k),
    +q => +w => V.both(S.invert(S.first(q)),w),U.keep(False{}),U.keep(True{}),ask(k),N.self(m,check,xs,k)(zs,ok),+b => +ws => +_ => turned(xs,b,ws))

def same(+live: Bool,+v: Nat,+k: Nat) -> {V.eq(S.within(live,S.word(v)),k) == S.within(live,S.bit(Nat.is_eq(v,k))) : S.Value}:
  match live:
    case True{}: {==}
    case False{}: {==}

def grown(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+k: Nat,-run: V.Call(),+env: G.Env,ask: Run(check,xs,zs,run,env),
          +sign: Bool,+live: Bool,+array: Bool,+old: Bool,+both: Bool) ->
  {S.choose(V.and(V.and(S.bit(sign),S.within(live,S.bit(array))),V.or(S.within(live,S.bit(old)),S.within(live,S.bit(both)))),
     V.flow(run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),+q => +w => V.both(S.invert(S.first(q)),w)),reply(xs,False{},zs)) ==
   X.value(xs,Bool.pick(X.Reply,sign,Bool.pick(X.Reply,live,Bool.pick(X.Reply,Bool.and(array,Bool.or(old,both)),U.flip(U.self(check,xs,zs,k)),
     X.Flagged{False{},zs}),X.Failed{}),X.Flagged{False{},zs})) : S.Value}:
  match sign live array old both:
    case False{} True{} _ _ _: {==}
    case False{} False{} _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} False{} _ _: {==}
    case True{} True{} True{} False{} False{}: {==}
    case True{} True{} True{} True{} _: flipped(m,check,xs,zs,ok,k,run,env,ask)
    case True{} True{} True{} False{} True{}: flipped(m,check,xs,zs,ok,k,run,env,ask)

def growing(+m: Nat,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+k: Nat,-run: V.Call(),+env: G.Env,ask: Run(check,xs,zs,run,env)) ->
  {V.growing(run,G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)) == X.value(xs,U.growing(check,xs,zs,k)) : S.Value}:
  +row = S.row_at(zs,k)
  +live = Nat.is_lt(k,S.rows(zs))
  %Equal.sym(S.Value,V.eq(S.within(live,S.word(S.cell(row,0n))),5n),S.within(live,S.bit(Nat.is_eq(S.cell(row,0n),5n))),same(live,S.cell(row,0n),5n)) :
    {S.choose(V.and(V.and(S.bit(D.nonnegative(k)),_),V.or(V.eq(S.within(live,S.word(S.cell(row,9n))),3n),V.eq(S.within(live,S.word(S.cell(row,9n))),4n))),
       V.flow(run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),+q => +w => V.both(S.invert(S.first(q)),w)),reply(xs,False{},zs)) ==
     X.value(xs,U.growing(check,xs,zs,k)) : S.Value}
  %Equal.sym(S.Value,V.eq(S.within(live,S.word(S.cell(row,9n))),3n),S.within(live,S.bit(Nat.is_eq(S.cell(row,9n),3n))),same(live,S.cell(row,9n),3n)) :
    {S.choose(V.and(V.and(S.bit(D.nonnegative(k)),S.within(live,S.bit(Nat.is_eq(S.cell(row,0n),5n)))),V.or(_,V.eq(S.within(live,S.word(S.cell(row,9n))),4n))),
       V.flow(run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),+q => +w => V.both(S.invert(S.first(q)),w)),reply(xs,False{},zs)) ==
     X.value(xs,U.growing(check,xs,zs,k)) : S.Value}
  %Equal.sym(S.Value,V.eq(S.within(live,S.word(S.cell(row,9n))),4n),S.within(live,S.bit(Nat.is_eq(S.cell(row,9n),4n))),same(live,S.cell(row,9n),4n)) :
    {S.choose(V.and(V.and(S.bit(D.nonnegative(k)),S.within(live,S.bit(Nat.is_eq(S.cell(row,0n),5n)))),V.or(S.within(live,S.bit(Nat.is_eq(S.cell(row,9n),3n))),_)),
       V.flow(run(G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,zs),S.word(k)),+q => +w => V.both(S.invert(S.first(q)),w)),reply(xs,False{},zs)) ==
     X.value(xs,U.growing(check,xs,zs,k)) : S.Value}
  grown(m,check,xs,zs,ok,k,run,env,ask,D.nonnegative(k),live,Nat.is_eq(S.cell(row,0n),5n),Nat.is_eq(S.cell(row,9n),3n),Nat.is_eq(S.cell(row,9n),4n))

# The rows that the array question left, and then those of the nested
# record.
def grown_env(+env: G.Env,+xs: U.Rows(),+k: Nat,+a: Bool,+zs: U.Rows()) -> G.Env:
  G.Bind{Slot.tail49(),S.bit(a),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail48(),reply(xs,a,zs),G.Bind{Slot.tail30(),S.word(k),env}}}}

def asked_env(+env: G.Env,+xs: U.Rows(),+b: Bool,+zs: U.Rows()) -> G.Env:
  G.Bind{Slot.tail51(),S.bit(b),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail50(),reply(xs,b,zs),env}}}

def rules(+n: Nat,+check: U.Mode,+xs: U.Rows()) -> U.Child():
  +zs => +k => U.run(n,check,xs,zs,k)

def Child(+m: Nat,+check: U.Mode,+xs: U.Rows(),+n: Nat,-f: V.Call(),+env: G.Env) -> Type:
  @+k: Nat -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  {f(grown_env(env,xs,k,False{},zs),Y.input(xs,zs),S.word(k)) == X.value(xs,U.run(n,check,xs,zs,k)) : S.Value}

def At(+m: Nat,-f: @+k: Nat -> @+env: G.Env -> @+zs: U.Rows() -> Type,+xs: U.Rows(),+env: G.Env) -> Type:
  @+k: Nat -> @+a: Bool -> @+ws: U.Rows() -> @+b: Bool -> @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} ->
  f(k,asked_env(grown_env(env,xs,k,a,ws),xs,b,zs),zs)

def Scans(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,-f: V.Scan(),+env: G.Env) -> Type:
  At(m,+_ => +e => +zs => Scan(check,xs,zs,i,f,e),xs,env)

def Firsts(+m: Nat,+check: U.Mode,+xs: U.Rows(),-f: V.Call(),+env: G.Env) -> Type:
  At(m,+k => +e => +_ => First(m,check,xs,k,f,e),xs,env)

def Agains(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,-f: V.Call(),+env: G.Env) -> Type:
  At(m,+_ => +e => +_ => Again(m,check,xs,i,f,e),xs,env)

def answered(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,+ws: U.Rows(),+b: Bool,+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},
             -scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,
             walk: Scans(m,check,xs,i,scan,env),ask: Firsts(m,check,xs,first,env),again: Agains(m,check,xs,i,second,env)) ->
  {V.plain(V.after(scan,first,second,asked_env(grown_env(env,xs,k,False{},ws),xs,b,zs),
     Y.input(xs,zs),S.word(i),S.word(i),S.word(k),S.bit(False{}),S.bit(b))) ==
   X.value(xs,U.also(X.Flagged{b,zs},+ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{}))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: settled(xs,V.after(scan,first,second,asked_env(grown_env(env,xs,k,False{},ws),xs,True{},zs),
        Y.input(xs,zs),S.word(i),S.word(i),S.word(k),S.bit(False{}),S.bit(True{})),U.after(check,xs,zs,i,U.keep(True{})),
      candidate(m,check,xs,zs,ok,i,k,False{},True{},scan,first,second,asked_env(grown_env(env,xs,k,False{},ws),xs,True{},zs),{==},
        walk(k,False{},ws,True{},zs,ok),ask(k,False{},ws,True{},zs,ok),again(k,False{},ws,True{},zs,ok)))

def nested(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,+a: Bool,+ws: U.Rows(),+ok: {S.rows(ws) == m : Nat},+n: Nat,
           -child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,down: Child(m,check,xs,n,child,env),
           walk: Scans(m,check,xs,i,scan,env),ask: Firsts(m,check,xs,first,env),again: Agains(m,check,xs,i,second,env)) ->
  {V.bound(V.nested(child,grown_env(env,xs,k,a,ws),Y.input(xs,ws),S.word(k),S.bit(a)),+t => +z => +b =>
     V.plain(V.after(scan,first,second,G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,grown_env(env,xs,k,a,ws)}}},z,S.word(i),S.word(i),S.word(k),S.bit(a),b))) ==
   X.value(xs,U.also(X.Flagged{a,ws},+zs => U.after(check,xs,zs,i,+ts => U.element(check,xs,ts,k)),
     +zs => U.also(U.run(n,check,xs,zs,k),+ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{})))) : S.Value}:
  match a:
    case True{}: settled(xs,V.after(scan,first,second,asked_env(grown_env(env,xs,k,True{},ws),xs,False{},ws),
        Y.input(xs,ws),S.word(i),S.word(i),S.word(k),S.bit(True{}),S.bit(False{})),U.after(check,xs,ws,i,+ts => U.element(check,xs,ts,k)),
      candidate(m,check,xs,ws,ok,i,k,True{},False{},scan,first,second,asked_env(grown_env(env,xs,k,True{},ws),xs,False{},ws),{==},
        walk(k,True{},ws,False{},ws,ok),ask(k,True{},ws,False{},ws,ok),again(k,True{},ws,False{},ws,ok)))
    case False{}: after(m,xs,child(grown_env(env,xs,k,False{},ws),Y.input(xs,ws),S.word(k)),U.run(n,check,xs,ws,k),
      +t => +z => S.bind(S.first(t),+b => V.plain(V.after(scan,first,second,
        G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,grown_env(env,xs,k,False{},ws)}}},z,S.word(i),S.word(i),S.word(k),S.bit(False{}),b))),
      +ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{}),down(k,ws,ok),N.run(m,n,check,xs)(k)(ws,ok),
      +b => +zs => +ok => answered(m,check,xs,i,k,ws,b,zs,ok,scan,first,second,env,walk,ask,again))

# The rows at the start of the record part, inside the first guard.
def held_env(+env: G.Env,+xs: U.Rows(),+zs: U.Rows()) -> G.Env:
  G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail29(),reply(xs,True{},zs),env}}

def tailed(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+live: Bool,+c: Nat,+n: Nat,
           -run: V.Call(),-child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,
           self: Run(check,xs,ys,run,env),down: Child(m,check,xs,n,child,env),
           walk: Scans(m,check,xs,i,scan,env),ask: Firsts(m,check,xs,first,env),again: Agains(m,check,xs,i,second,env)) ->
  {S.bind(S.widen32(S.within(live,S.word(c))),+k => V.bound(V.growing(run,G.Bind{Slot.tail30(),k,env},Y.input(xs,ys),k),+q => +w => +a =>
     V.bound(V.nested(child,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}},w,k,a),+t => +z => +b =>
       V.plain(V.after(scan,first,second,G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}}}}},
         z,S.word(i),S.word(i),k,a,b))))) ==
   X.value(xs,Bool.pick(X.Reply,live,U.follow(check,xs,ys,i,S.link(True{},c),rules(n,check,xs)),X.Failed{})) : S.Value}:
  match live:
    case False{}: {==}
    case True{}:
      +k = S.link(True{},c)
      after(m,xs,V.growing(run,G.Bind{Slot.tail30(),S.word(k),env},Y.input(xs,ys),S.word(k)),U.growing(check,xs,ys,k),
        +q => +w => S.bind(S.first(q),+a =>
          V.bound(V.nested(child,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),S.word(k),env}}}},w,S.word(k),a),+t => +z => +b =>
            V.plain(V.after(scan,first,second,G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),S.word(k),env}}}}}}},
              z,S.word(i),S.word(i),S.word(k),a,b)))),
        +zs => U.after(check,xs,zs,i,+ts => U.element(check,xs,ts,k)),
        +zs => U.also(U.run(n,check,xs,zs,k),+ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{})),
        growing(m,check,xs,ys,ok,k,run,env,self),N.growing(m,check,xs,k)(ys,ok),
        +a => +ws => +ok => nested(m,check,xs,i,k,a,ws,ok,n,child,scan,first,second,env,down,walk,ask,again))

def record(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+live: Bool,+stop: Nat,+n: Nat,
           -run: V.Call(),-child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,
           self: Run(check,xs,ys,run,env),down: Child(m,check,xs,n,child,env),
           walk: Scans(m,check,xs,i,scan,env),ask: Firsts(m,check,xs,first,env),again: Agains(m,check,xs,i,second,env)) ->
  {S.bind(S.widen32(V.node(Y.input(xs,ys),S.within(live,S.word(stop)),10n)),+k => V.bound(V.growing(run,G.Bind{Slot.tail30(),k,env},Y.input(xs,ys),k),+q => +w => +a =>
     V.bound(V.nested(child,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}},w,k,a),+t => +z => +b =>
       V.plain(V.after(scan,first,second,G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}}}}},
         z,S.word(i),S.word(i),k,a,b))))) ==
   X.value(xs,Bool.pick(X.Reply,live,U.node(xs,stop,10n,+k => U.follow(check,xs,ys,i,k,rules(n,check,xs))),X.Failed{})) : S.Value}:
  match live:
    case False{}: {==}
    case True{}: tailed(m,check,xs,ys,ok,i,Nat.is_lt(stop,S.rows(xs)),S.cell(S.row_at(xs,stop),10n),n,run,child,scan,first,second,env,self,down,walk,ask,again)

def Held(+m: Nat,-f: @+env: G.Env -> @+zs: U.Rows() -> Type,+xs: U.Rows(),+env: G.Env) -> Type:
  @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> f(held_env(env,xs,zs),zs)

def opened(+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+b: Bool,+zs: U.Rows(),+ok: {S.rows(zs) == m : Nat},+n: Nat,
           -run: V.Call(),-child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,
           self: Held(m,+e => +ws => Run(check,xs,ws,run,e),xs,env),down: Held(m,+e => +_ => Child(m,check,xs,n,child,e),xs,env),
           walk: Held(m,+e => +_ => Scans(m,check,xs,i,scan,e),xs,env),ask: Held(m,+e => +_ => Firsts(m,check,xs,first,e),xs,env),
           again: Held(m,+e => +_ => Agains(m,check,xs,i,second,e),xs,env)) ->
  {S.choose(S.bit(b),V.record(run,child,scan,first,second,G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail29(),reply(xs,b,zs),env}},Y.input(xs,zs),S.word(i),S.word(i)),
     reply(xs,False{},zs)) == X.value(xs,U.also(X.Flagged{b,zs},+ws => U.record(check,xs,ws,i,rules(n,check,xs)),U.keep(False{}))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: record(m,check,xs,zs,ok,i,Nat.is_lt(i,S.rows(zs)),S.cell(S.row_at(zs,i),16n),n,run,child,scan,first,second,held_env(env,xs,zs),
      self(zs,ok),down(zs,ok),walk(zs,ok),ask(zs,ok),again(zs,ok))

# The root test reads the declaration only for a record that has one.
def rooted(+xs: U.Rows(),+row: List<&2,Nat>) -> S.Value:
  +decl = S.cell(row,3n)
  S.choose(S.bit(Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(decl))),
    S.within(Nat.is_lt(decl,S.rows(xs)),S.bit(D.root(S.row_at(xs,decl)))),S.bit(False{}))

def gated(+live: Bool,+root: S.Value,+kind: Nat,+decl: Nat,+stop: Nat) -> S.Value:
  V.and(V.and(V.and(V.eq(S.within(live,S.word(kind)),8n),S.invert(root)),V.least(S.within(live,S.word(decl)))),V.least(S.within(live,S.word(stop))))

def picked(+xs: U.Rows(),+ys: U.Rows(),+record: Bool,+sign: Bool,+inside: Bool,+root: Bool,+last: Bool,-v: S.Value,-next: V.Then(),-r: X.Reply,
           no: {next(reply(xs,False{},ys),Y.input(xs,ys)) == reply(xs,False{},ys) : S.Value},
           go: {V.flow(v,next) == X.value(xs,r) : S.Value}) ->
  {V.flow(S.choose(V.and(V.and(V.and(S.bit(record),S.invert(S.choose(S.bit(Bool.and(record,sign)),S.within(inside,S.bit(root)),S.bit(False{})))),S.bit(sign)),S.bit(last)),
     v,reply(xs,False{},ys)),next) ==
   X.value(xs,Bool.pick(X.Reply,Bool.and(record,sign),Bool.pick(X.Reply,inside,
     Bool.pick(X.Reply,Bool.and(Bool.not(root),last),r,X.Flagged{False{},ys}),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match record sign inside root last:
    case False{} _ _ _ _: no
    case True{} False{} _ _ _: no
    case True{} True{} False{} _ _: {==}
    case True{} True{} True{} True{} _: no
    case True{} True{} True{} False{} False{}: no
    case True{} True{} True{} False{} True{}: go

def inspected(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+n: Nat,
              -root: V.Call(),-size: V.Call(),-run: V.Call(),-child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),+env: G.Env,
              live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
              root_is: {root(env,Y.input(xs,ys),S.word(i)) == rooted(xs,S.row_at(ys,i)) : S.Value},
              large: {V.heavy(size,env,Y.input(xs,ys),S.word(i)) == X.value(xs,U.size(check,xs,ys,i)) : S.Value},
              self: Held(m,+e => +ws => Run(check,xs,ws,run,e),xs,env),down: Held(m,+e => +_ => Child(m,check,xs,n,child,e),xs,env),
              walk: Held(m,+e => +_ => Scans(m,check,xs,i,scan,e),xs,env),ask: Held(m,+e => +_ => Firsts(m,check,xs,first,e),xs,env),
              again: Held(m,+e => +_ => Agains(m,check,xs,i,second,e),xs,env)) ->
  {V.inspect(root,size,run,child,scan,first,second,env,Y.input(xs,ys),S.word(i),S.word(i)) ==
   X.value(xs,U.choose(check,xs,ys,i,rules(n,check,xs))) : S.Value}:
  +row = S.row_at(ys,i)
  +kind = S.cell(row,0n)
  +decl = S.cell(row,3n)
  +stop = S.cell(row,16n)
  %Equal.sym(S.Value,root(env,Y.input(xs,ys),S.word(i)),rooted(xs,row),root_is) :
    {V.flow(S.choose(gated(Nat.is_lt(i,S.rows(ys)),_,kind,decl,stop),V.heavy(size,env,Y.input(xs,ys),S.word(i)),reply(xs,False{},ys)),+q => +w =>
      S.choose(S.first(q),V.record(run,child,scan,first,second,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail29(),q,env}},w,S.word(i),S.word(i)),V.both(S.bit(False{}),w))) ==
     X.value(xs,U.choose(check,xs,ys,i,rules(n,check,xs))) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    {V.flow(S.choose(gated(_,rooted(xs,row),kind,decl,stop),V.heavy(size,env,Y.input(xs,ys),S.word(i)),reply(xs,False{},ys)),+q => +w =>
      S.choose(S.first(q),V.record(run,child,scan,first,second,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail29(),q,env}},w,S.word(i),S.word(i)),V.both(S.bit(False{}),w))) ==
     X.value(xs,U.choose(check,xs,ys,i,rules(n,check,xs))) : S.Value}
  picked(xs,ys,Nat.is_eq(kind,8n),D.nonnegative(decl),Nat.is_lt(decl,S.rows(xs)),D.root(S.row_at(xs,decl)),D.nonnegative(stop),
    V.heavy(size,env,Y.input(xs,ys),S.word(i)),+q => +w =>
      S.choose(S.first(q),V.record(run,child,scan,first,second,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail29(),q,env}},w,S.word(i),S.word(i)),V.both(S.bit(False{}),w)),
    U.also(U.size(check,xs,ys,i),+zs => U.record(check,xs,zs,i,rules(n,check,xs)),U.keep(False{})),{==},
    after(m,xs,V.heavy(size,env,Y.input(xs,ys),S.word(i)),U.size(check,xs,ys,i),+q => +w =>
        S.choose(S.first(q),V.record(run,child,scan,first,second,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail29(),q,env}},w,S.word(i),S.word(i)),V.both(S.bit(False{}),w)),
      +zs => U.record(check,xs,zs,i,rules(n,check,xs)),U.keep(False{}),large,N.size(m,check,xs,i)(ys,ok),
      +b => +zs => +ok => opened(m,check,xs,i,b,zs,ok,n,run,child,scan,first,second,env,self,down,walk,ask,again)))

def save_env(+env: G.Env,+xs: U.Rows(),+b: Bool,+zs: U.Rows()) -> G.Env:
  G.Bind{Slot.tail6(),S.bit(b),G.Bind{Slot.tail0(),Y.input(xs,zs),G.Bind{Slot.tail131(),reply(xs,b,zs),env}}}

def Save(+xs: U.Rows(),+i: Nat,-f: V.Save(),+env: G.Env) -> Type:
  @+b: Bool -> @+zs: U.Rows() ->
  {f(save_env(env,xs,b,zs),Y.input(xs,zs),S.word(i),S.bit(b)) ==
   S.within(Nat.is_lt(i,S.rows(zs)),Y.input(xs,U.changed(zs,i,b))) : S.Value}

def committed(+xs: U.Rows(),+zs: U.Rows(),+b: Bool,+live: Bool) ->
  {S.chain(S.within(live,Y.input(xs,zs)),+z => V.both(S.bit(b),z)) == X.value(xs,Bool.pick(X.Reply,live,X.Flagged{b,zs},X.Failed{})) : S.Value}:
  match live:
    case True{}: {==}
    case False{}: {==}

def stored(+xs: U.Rows(),+i: Nat,+r: X.Reply,-save: V.Save(),+env: G.Env,put: Save(xs,i,save,env)) ->
  {V.saved(True{},save,env,S.word(i),X.value(xs,r)) == X.value(xs,U.commit(i,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}:
      %Equal.sym(S.Value,save(save_env(env,xs,b,zs),Y.input(xs,zs),S.word(i),S.bit(b)),
        S.within(Nat.is_lt(i,S.rows(zs)),Y.input(xs,U.changed(zs,i,b))),put(b,zs)) :
        {S.chain(_,+z => V.both(S.bit(b),z)) == X.value(xs,U.commit(i,X.Flagged{b,zs})) : S.Value}
      committed(xs,U.changed(zs,i,b),b,Nat.is_lt(i,S.rows(zs)))

def saved(+xs: U.Rows(),+i: Nat,+r: X.Reply,-v: S.Value,-save: V.Save(),+env: G.Env,
          done: {v == X.value(xs,r) : S.Value},put: Save(xs,i,save,env)) ->
  {V.saved(True{},save,env,S.word(i),v) == X.value(xs,U.commit(i,r)) : S.Value}:
  %Equal.sym(S.Value,v,X.value(xs,r),done) : {V.saved(True{},save,env,S.word(i),_) == X.value(xs,U.commit(i,r)) : S.Value}
  stored(xs,i,r,save,env,put)

# A cached answer ends the query. A miss starts it with a zero in slot 5.
def missed(body: V.Call(),save: V.Save(),+env: G.Env,+r: S.Value,+i: S.Value) -> @+hit: S.Value -> S.Value:
  +hit => S.choose(S.binary(S.Ne{},S.Exact{},hit,S.word(0n)),V.both(V.eq(hit,2n),r),
    S.bind(S.bind(i,+at => S.second(V.both(S.apply(~S.index,S.member(r,5n),at),at))),+row =>
      V.saved(True{},save,V.base(env,hit,row),i,body(V.base(env,hit,row),r,row))))

def fresh(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,-body: V.Call(),-save: V.Save(),+env: G.Env,
          live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          done: {body(V.base(env,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == X.value(xs,r) : S.Value},
          put: Save(xs,i,save,V.base(env,S.word(0n),S.word(i)))) ->
  {missed(body,save,env,Y.input(xs,ys),S.word(i))(S.word(0n)) == X.value(xs,U.commit(i,r)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    {S.bind(S.second(V.both(S.within(_,S.Good{S.Row{S.row_at(ys,i)}}),S.word(i))),+row =>
       V.saved(True{},save,V.base(env,S.word(0n),row),S.word(i),body(V.base(env,S.word(0n),row),Y.input(xs,ys),row))) == X.value(xs,U.commit(i,r)) : S.Value}
  saved(xs,i,r,body(V.base(env,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)),save,V.base(env,S.word(0n),S.word(i)),done,put)

def cached(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,+hit: Maybe<&2,D.Class>,-body: V.Call(),-save: V.Save(),+env: G.Env,
           live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           done: {body(V.base(env,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == X.value(xs,r) : S.Value},
           put: Save(xs,i,save,V.base(env,S.word(0n),S.word(i)))) ->
  {S.bind(E.encode(hit),missed(body,save,env,Y.input(xs,ys),S.word(i))) == X.value(xs,X.select(ys,hit,U.commit(i,r))) : S.Value}:
  match hit:
    case None{}: fresh(xs,ys,i,r,body,save,env,live,done,put)
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}

def joined(+a: Bool,+b: Bool) -> {V.or(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# The setter runs only for a key that fits 32 bits.
def Saved(+check: U.Mode,+xs: U.Rows(),+i: Nat,-f: V.Save(),+env: G.Env) -> Type:
  @+ok: {U.fits(check,i) == True{} : Bool} -> Save(xs,i,f,env)

def routed(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,+valid: Bool,-body: V.Call(),-save: V.Save(),+env: G.Env,
           +live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           ok: {Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)) == valid : Bool},
           done: {body(V.base(env,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == X.value(xs,r) : S.Value},
           put: Saved(check,xs,i,save,V.base(env,S.word(0n),S.word(i)))) ->
  {S.bind(S.within(valid,E.encode(U.lookup(ys,i))),missed(body,save,env,Y.input(xs,ys),S.word(i))) ==
   X.value(xs,Bool.pick(X.Reply,valid,X.select(ys,U.lookup(ys,i),U.commit(i,r)),X.Failed{})) : S.Value}:
  match valid:
    case False{}: {==}
    case True{}: cached(xs,ys,i,r,U.lookup(ys,i),body,save,env,live,done,
      put(Z.right(Nat.is_lt(i,S.rows(ys)),U.fits(check,i),ok)))

# The body runs only for a row inside the table.
def Body(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,-body: V.Call(),+env: G.Env) -> Type:
  @+inside: {X.outside(i,ys) == False{} : Bool} ->
  {body(V.base(env,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == X.value(xs,r) : S.Value}

def split(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,+out: Bool,-body: V.Call(),-save: V.Save(),+env: G.Env,
          +same: {X.outside(i,ys) == out : Bool},done: Body(xs,ys,i,r,body,env),
          put: Saved(check,xs,i,save,V.base(env,S.word(0n),S.word(i)))) ->
  {S.choose(S.bit(out),reply(xs,False{},ys),S.bind(S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))),
     missed(body,save,env,Y.input(xs,ys),S.word(i)))) ==
   X.value(xs,Bool.pick(X.Reply,out,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),
     X.select(ys,U.lookup(ys,i),U.commit(i,r)),X.Failed{}))) : S.Value}:
  match out:
    case True{}: {==}
    case False{}:
      +live = H.inside(i,ys,same)
      routed(check,xs,ys,i,r,Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),body,save,env,live,{==},done(same),put)

def whole(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,-get: V.Call(),-body: V.Call(),-save: V.Save(),+env: G.Env,
          load: {get(env,Y.input(xs,ys),S.word(i)) ==
            S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value},
          done: Body(xs,ys,i,r,body,env),put: Saved(check,xs,i,save,V.base(env,S.word(0n),S.word(i)))) ->
  {S.choose(V.outside(Y.input(xs,ys),S.word(i)),reply(xs,False{},ys),S.bind(get(env,Y.input(xs,ys),S.word(i)),
     missed(body,save,env,Y.input(xs,ys),S.word(i)))) ==
   X.value(xs,Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),
     X.select(ys,U.lookup(ys,i),U.commit(i,r)),X.Failed{}))) : S.Value}:
  +goal = X.value(xs,Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),
     X.select(ys,U.lookup(ys,i),U.commit(i,r)),X.Failed{})))
  %Equal.sym(S.Value,get(env,Y.input(xs,ys),S.word(i)),
    S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))),load) :
    {S.choose(V.outside(Y.input(xs,ys),S.word(i)),reply(xs,False{},ys),S.bind(_,missed(body,save,env,Y.input(xs,ys),S.word(i)))) == goal : S.Value}
  %Equal.sym(S.Value,V.outside(Y.input(xs,ys),S.word(i)),S.bit(X.outside(i,ys)),
    joined(Cmp.is_lt(Q.compare(i,0n)),Cmp.is_ge(Q.compare(i,S.rows(ys))))) :
    {S.choose(_,reply(xs,False{},ys),S.bind(S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))),
      missed(body,save,env,Y.input(xs,ys),S.word(i)))) == goal : S.Value}
  split(check,xs,ys,i,r,X.outside(i,ys),body,save,env,{==},done,put)

# The nested queries of one call, each in the environment that the steps
# above give it. The base environment has a zero in slot 5.
def query(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+n: Nat,
          -get: V.Call(),-root: V.Call(),-size: V.Call(),-run: V.Call(),-child: V.Call(),-scan: V.Scan(),-first: V.Call(),-second: V.Call(),
          -save: V.Save(),+outer: G.Env,
          load: {get(outer,Y.input(xs,ys),S.word(i)) ==
            S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value},
          root_is: @+inside: {X.outside(i,ys) == False{} : Bool} ->
            {root(V.base(outer,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == rooted(xs,S.row_at(ys,i)) : S.Value},
          large: {V.heavy(size,V.base(outer,S.word(0n),S.word(i)),Y.input(xs,ys),S.word(i)) == X.value(xs,U.size(check,xs,ys,i)) : S.Value},
          self: Held(m,+e => +ws => Run(check,xs,ws,run,e),xs,V.base(outer,S.word(0n),S.word(i))),
          down: Held(m,+e => +_ => Child(m,check,xs,n,child,e),xs,V.base(outer,S.word(0n),S.word(i))),
          walk: Held(m,+e => +_ => Scans(m,check,xs,i,scan,e),xs,V.base(outer,S.word(0n),S.word(i))),
          ask: Held(m,+e => +_ => Firsts(m,check,xs,first,e),xs,V.base(outer,S.word(0n),S.word(i))),
          again: Held(m,+e => +_ => Agains(m,check,xs,i,second,e),xs,V.base(outer,S.word(0n),S.word(i))),
          put: Saved(check,xs,i,save,V.base(outer,S.word(0n),S.word(i)))) ->
  {V.query(get,root,size,run,child,scan,first,second,save,outer,Y.input(xs,ys),S.word(i)) ==
   X.value(xs,U.query(check,xs,ys,i,rules(n,check,xs))) : S.Value}:
  whole(check,xs,ys,i,U.choose(check,xs,ys,i,rules(n,check,xs)),get,
    +e => +r => +row => V.inspect(root,size,run,child,scan,first,second,e,r,S.word(i),row),save,outer,load,
    +inside => inspected(m,check,xs,ys,ok,i,n,root,size,run,child,scan,first,second,V.base(outer,S.word(0n),S.word(i)),
      H.inside(i,ys,inside),root_is(inside),large,self,down,walk,ask,again),put)
