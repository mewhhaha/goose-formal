import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./ListLinks.bend as L
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# life_paged_set stores the value of key k in slot k & 1023 of the page
# dir[k >> 10]. A negative directory entry has no page yet. The first
# store appends 1024 slots of -1 to the pool and publishes the old pool
# length as the page. The worker state holds one such map from source
# roots (fields 1 and 2) and one from source sets (fields 4 and 5).
def directory(side: Bool) -> Nat:
  match side:
    case True{}: 1n
    case False{}: 4n

def pool(side: Bool) -> Nat:
  match side:
    case True{}: 2n
    case False{}: 5n

def record(side: Bool, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  match side:
    case True{}: S.Good{S.Field{1n,S.Table{xs},S.Field{2n,S.Table{ys},S.EmptyRecord{}}}}
    case False{}: S.Good{S.Field{4n,S.Table{xs},S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}

def entry(xs: List<&2,List<&2,Nat>>, b: Nat) -> Nat:
  S.cell(S.row_at(xs,b),0n)

def offset(xs: List<&2,List<&2,Nat>>, b: Nat) -> Nat:
  B.extend(31n,32n,entry(xs,b))

# The source below runs either with the checked arithmetic of the model
# or with the wrapping arithmetic of the optimized code. The page size is
# an argument, so that proofs never expand a page of 1024 slots.
def place(+side: Bool, +owner: S.Value, +at: S.Value, +w: S.Value) -> S.Value:
  S.update(S.apply(~S.revise,S.member(owner,pool(side)),
    S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),w))),owner,pool(side))

def allocate(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat,
             +page: S.Value, +size: S.Value, +at: S.Value, +w: S.Value) -> S.Value:
  +v0 = record(side,xs,ys)
  S.chain(S.update(S.apply(~S.revise,S.member(v0,directory(side)),
    S.apply(~S.pair,S.word(b),S.apply(~S.pair,S.word(0n),page))),v0,directory(side)), +v1 =>
  S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),
    S.apply(~S.pair,size,S.Good{S.PendingRow{T.minus()}})),v1,pool(side)), +v2 =>
    place(side,v2,at,w)))

def plus(+mode: S.Policy, +a: S.Value, +k: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},mode,a,S.word(k))

def selected(+size: Nat, +mode: S.Policy, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
             +b: Nat, +o: Nat, +w: S.Value, +off: S.Value) -> S.Value:
  +n = S.word(S.rows(ys))
  S.choose(S.binary(S.SignedLt{},mode,off,S.word(0n)),
    allocate(side,xs,ys,b,S.cast32(mode,n),plus(mode,n,size),plus(mode,n,o),w),
    place(side,record(side,xs,ys),plus(mode,off,o),w))

def source(+size: Nat, +mode: S.Policy, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
           +b: Nat, +o: Nat, +w: S.Value) -> S.Value:
  S.bind(S.widen32(S.within(Nat.is_lt(b,S.rows(xs)),S.word(entry(xs,b)))), +off =>
    selected(size,mode,side,xs,ys,b,o,w,off))

# A store with an explicit bounds test in the order of the machine.
def finish(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat) -> S.Value:
  +order = Nat.cmp(at,S.rows(ys))
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),record(side,xs,S.replaced(ys,at,0n,v)),S.Fault{}))

def stored(+side: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(side,xs,zs),S.Fault{})) ==
   S.update(S.within(Cmp.is_lt(order),S.table(zs)),record(side,xs,ys),pool(side)) : S.Value}:
  match side order:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def assign(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat) ->
  {place(side,record(side,xs,ys),S.word(at),S.word(v)) ==
   S.update(S.set_row(ys,at,0n,v),record(side,xs,ys),pool(side)) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def finished(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat) ->
  {finish(side,xs,ys,at,v) == place(side,record(side,xs,ys),S.word(at),S.word(v)) : S.Value}:
  +zs = S.replaced(ys,at,0n,v)
  %Equal.sym(S.Value,place(side,record(side,xs,ys),S.word(at),S.word(v)),
    S.update(S.set_row(ys,at,0n,v),record(side,xs,ys),pool(side)),assign(side,xs,ys,at,v)) :
    {finish(side,xs,ys,at,v) == _ : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,at,0n,v),S.within(Nat.is_lt(at,S.rows(ys)),S.table(zs)),L.edit(ys,at,0n,v)) :
    {finish(side,xs,ys,at,v) == S.update(_,record(side,xs,ys),pool(side)) : S.Value}
  stored(side,Nat.cmp(at,S.rows(ys)),xs,ys,zs)

def settled(+order: Cmp, +v: S.Value, ok: {Cmp.is_lt(order) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),v,S.Fault{})) == v : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: Empty.absurd({S.Fault{} == v : S.Value},E.conflict(ok))
    case GT{}: Empty.absurd({S.Fault{} == v : S.Value},E.conflict(ok))

def saved(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat,
          ok: {Nat.is_lt(at,S.rows(ys)) == True{} : Bool}) ->
  {place(side,record(side,xs,ys),S.word(at),S.word(v)) == record(side,xs,S.replaced(ys,at,0n,v)) : S.Value}:
  %finished(side,xs,ys,at,v) : {_ == record(side,xs,S.replaced(ys,at,0n,v)) : S.Value}
  settled(Nat.cmp(at,S.rows(ys)),record(side,xs,S.replaced(ys,at,0n,v)),ok)

def larger(+ys: List<&2,List<&2,Nat>>, +t: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(ys,S.repeated_cells(S.shortfall(S.rows(ys),t),T.minus()))

# After the directory store the old pool is still in place.
def changed(+side: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +t: Nat, +at: S.Value, +w: S.Value, +ok: Bool) ->
  {S.chain(S.update(S.table(zs),record(side,xs,ys),directory(side)), +v1 =>
     S.chain(S.update(S.within(ok,S.table(larger(ys,t))),v1,pool(side)), +v2 => place(side,v2,at,w))) ==
   S.choose(S.bit(ok),place(side,record(side,zs,larger(ys,t)),at,w),S.Fault{}) : S.Value}:
  match side ok:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def opened(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +page: Nat, +t: Nat,
           +at: S.Value, +w: S.Value) ->
  {allocate(side,xs,ys,b,S.word(page),S.word(t),at,w) ==
   S.chain(S.update(S.set_row(xs,b,0n,page),record(side,xs,ys),directory(side)), +v1 =>
     S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),S.Good{S.Pair{S.Word{t},S.PendingRow{T.minus()}}}),v1,pool(side)), +v2 =>
       place(side,v2,at,w))) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def resized(+side: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +t: Nat, +at: S.Value, +w: S.Value) ->
  {S.chain(S.update(S.table(zs),record(side,xs,ys),directory(side)), +v1 =>
     S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),S.Good{S.Pair{S.Word{t},S.PendingRow{T.minus()}}}),v1,pool(side)), +v2 =>
       place(side,v2,at,w))) ==
   S.chain(S.update(S.table(zs),record(side,xs,ys),directory(side)), +v1 =>
     S.chain(S.update(S.within(S.enlarges(S.rows(ys),t),S.table(larger(ys,t))),v1,pool(side)), +v2 => place(side,v2,at,w))) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def allocated(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +page: Nat, +t: Nat,
              +at: S.Value, +w: S.Value, ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}) ->
  {allocate(side,xs,ys,b,S.word(page),S.word(t),at,w) ==
   S.choose(S.bit(S.enlarges(S.rows(ys),t)),
     place(side,record(side,S.replaced(xs,b,0n,page),larger(ys,t)),at,w),S.Fault{}) : S.Value}:
  +zs = S.replaced(xs,b,0n,page)
  +more = S.enlarges(S.rows(ys),t)
  +goal = S.choose(S.bit(more),place(side,record(side,zs,larger(ys,t)),at,w),S.Fault{})
  Equal.trans(S.Value,allocate(side,xs,ys,b,S.word(page),S.word(t),at,w),
    S.chain(S.update(S.set_row(xs,b,0n,page),record(side,xs,ys),directory(side)), +v1 =>
      S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),S.Good{S.Pair{S.Word{t},S.PendingRow{T.minus()}}}),v1,pool(side)), +v2 =>
        place(side,v2,at,w))),goal,opened(side,xs,ys,b,page,t,at,w),
    %Equal.sym(S.Value,S.set_row(xs,b,0n,page),S.table(zs),L.allowed(xs,b,0n,page,ok)) :
      {S.chain(S.update(_,record(side,xs,ys),directory(side)), +v1 =>
         S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),S.Good{S.Pair{S.Word{t},S.PendingRow{T.minus()}}}),v1,pool(side)), +v2 =>
           place(side,v2,at,w))) == goal : S.Value}
    Equal.trans(S.Value,
      S.chain(S.update(S.table(zs),record(side,xs,ys),directory(side)), +v1 =>
        S.chain(S.update(S.apply(~S.resize,S.member(v1,pool(side)),S.Good{S.Pair{S.Word{t},S.PendingRow{T.minus()}}}),v1,pool(side)), +v2 =>
          place(side,v2,at,w))),
      S.chain(S.update(S.table(zs),record(side,xs,ys),directory(side)), +v1 =>
        S.chain(S.update(S.within(more,S.table(larger(ys,t))),v1,pool(side)), +v2 => place(side,v2,at,w))),
      goal,resized(side,xs,zs,ys,t,at,w),changed(side,xs,zs,ys,t,at,w,more)))
