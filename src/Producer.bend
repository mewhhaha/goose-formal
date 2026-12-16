import Base
import ./Bits.bend as Bits
import ./Bounds.bend as A
import ./Buckets.bend as B
import ./Capacity.bend as D
import ./Intern.bend as I
import ./Links.bend as L
import ./Names.bend as N
import ./Occupancy.bend as O
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z

# Observe the live table, count and token rows. Scratch storage is
# private. The host stops at allocation failure, without rollback.
type Outcome is Data:
  ScratchAbort{size: Nat, table: B.Memory, count: Nat, rows: List<&2,List<&2,Nat>>}
  ResizeAbort{size: Nat, table: B.Memory, count: Nat, rows: List<&2,List<&2,Nat>>}
  Committed{size: Nat, table: B.Memory, count: Nat, rows: List<&2,List<&2,Nat>>}
  OutOfProbes{}

def commit(move: I.Search, size: Nat, m: B.Memory, n: Nat, rows: List<&2,List<&2,Nat>>, +i: Nat, h: Nat) -> Outcome:
  match move:
    case I.Full{}: OutOfProbes{}
    case I.Hole{slot}: Committed{size,B.PutSlot{m,slot,1n+i},1n+n,I.update(rows,i,h,1n+i)}
    case I.Hit{rep}: Committed{size,m,n,I.update(rows,i,h,1n+rep)}

def temporary(ids: List<&2,Nat>, slots: Nat) -> Bool:
  match ids slots:
    case Nil{} _: True{}
    case i <> rest 0n: False{}
    case i <> rest 1n+n: temporary(rest,n)

def reserve(space: Bool, table: Bool, size: Nat, m: B.Memory, n: Nat, rows: List<&2,List<&2,Nat>>, done: Outcome) -> Outcome:
  match space table:
    case False{} _: ScratchAbort{size,m,n,rows}
    case True{} False{}: ResizeAbort{0n,B.Cleared{},n,rows}
    case True{} True{}: done

def finish(+grow: Bool, +k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat) -> Outcome:
  +c : I.Corpus = I.Source{data,rows}
  commit(B.action(grow,k,m,c,i,h),Z.weight(O.level(grow,k)),B.prepare(grow,k,m,c),n,rows,i,h)

def run(+k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, scratch: Nat, pool: Nat) -> Outcome:
  +size = Z.weight(k)
  +grow = Nat.is_lt(size,Z.twice(1n+n))
  Bool.pick(Outcome,grow,reserve(temporary(B.collect(size,m),scratch),Nat.is_le(Z.twice(size),pool),
    size,m,n,rows,finish(True{},k,m,n,data,rows,i,h)),finish(False{},k,m,n,data,rows,i,h))

def budget(+xs: List<&2,Nat>, +slots: Nat) ->
  {temporary(xs,slots) == Nat.is_le(S.count(xs),slots) : Bool}:
  match xs slots:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case i <> rest 0n: {==}
    case i <> rest 1n+n: budget(rest,n)

def copied(+k: Nat, +m: B.Memory, +t: I.Table, +c: I.Corpus, +n: Nat,
           stored: {n == D.used(k,t) : Nat},
           scan: {B.collect(Z.weight(k),m) == H.moves(Z.weight(k),t) : List<&2,Nat>} &
             B.Hashes(B.collect(Z.weight(k),m),c)) ->
  {S.count(B.collect(Z.weight(k),m)) == n : Nat}:
  (ids,hashes) = scan
  +size = Z.weight(k)
  %Equal.sym(Nat,n,D.used(k,t),stored) : {S.count(B.collect(size,m)) == _ : Nat}
  %Equal.sym(List<&2,Nat>,B.collect(size,m),H.moves(size,t),ids) : {S.count(_) == D.used(k,t) : Nat}
  O.scanned(H.buckets(size),t)

def success(+move: I.Search, +size: Nat, +m: B.Memory, +n: Nat, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat,
            ok: U.Success(move,i)) ->
  {commit(move,size,m,n,rows,i,h) ==
   Committed{size,B.store(move,m,i),O.updated(move,n),I.update(rows,i,h,U.assigned(move,i))} : Outcome}:
  match move:
    case I.Full{}:
      match ok:
    case I.Hole{slot}: {==}
    case I.Hit{rep}: {==}

def complete(+grow: Bool, +k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> Outcome:
  +move = B.pending(grow,k,m,data,rows,i)
  Committed{Z.weight(O.level(grow,k)),B.store(move,B.prepare(grow,k,m,I.Source{data,rows}),i),
            O.updated(move,n),B.written_rows(data,rows,i,move)}

def selected(grow: Bool, space: Bool, room: Bool, size: Nat, m: B.Memory, n: Nat, rows: List<&2,List<&2,Nat>>, done: Outcome) -> Outcome:
  match grow space room:
    case False{} _ _: done
    case True{} False{} _: ScratchAbort{size,m,n,rows}
    case True{} True{} False{}: ResizeAbort{0n,B.Cleared{},n,rows}
    case True{} True{} True{}: done

def dispatch(+grow: Bool, +space: Bool, +room: Bool, +k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>,
             +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat,
             committed: {finish(grow,k,m,n,data,rows,i,h) == complete(grow,k,m,n,data,rows,i) : Outcome}) ->
  {Bool.pick(Outcome,grow,reserve(space,room,Z.weight(k),m,n,rows,finish(True{},k,m,n,data,rows,i,h)),
    finish(False{},k,m,n,data,rows,i,h)) ==
   selected(grow,space,room,Z.weight(k),m,n,rows,complete(grow,k,m,n,data,rows,i)) : Outcome}:
  match grow space room:
    case False{} _ _: committed
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: committed

def spec(+k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, scratch: Nat, pool: Nat) -> Outcome:
  +size = Z.weight(k)
  +grow = D.resize(size,n)
  selected(grow,Nat.is_le(n,scratch),Nat.is_le(Z.twice(size),pool),size,m,n,rows,complete(grow,k,m,n,data,rows,i))

def Behavior(+k: Nat, +m: B.Memory, +t: I.Table, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
             +i: Nat, +j: Nat, +h: Nat) -> Type:
  B.Contract(k,m,t,data,rows,i,j,n) &
  (@+scratch:Nat -> @+pool:Nat ->
    {run(k,m,n,data,rows,i,h,scratch,pool) == spec(k,m,n,data,rows,i,scratch,pool) : Outcome})

def outcome(+k: Nat, +m: B.Memory, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat,
            +scratch: Nat, +pool: Nat, hash: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat},
            count: {S.count(B.collect(Z.weight(k),m)) == n : Nat},
            ok: U.Success(B.pending(B.growth(k,n),k,m,data,rows,i),i)) ->
  {run(k,m,n,data,rows,i,h,scratch,pool) == spec(k,m,n,data,rows,i,scratch,pool) : Outcome}:
  +size = Z.weight(k)
  +grow = B.growth(k,n)
  +c : I.Corpus = I.Source{data,rows}
  +ids = B.collect(size,m)
  +room = Nat.is_le(Z.twice(size),pool)
  +digest = I.digest(I.word(c,i))
  %count : {run(k,m,n,data,rows,i,h,scratch,pool) ==
    selected(grow,Nat.is_le(_,scratch),room,size,m,n,rows,complete(grow,k,m,n,data,rows,i)) : Outcome}
  %budget(ids,scratch) : {run(k,m,n,data,rows,i,h,scratch,pool) ==
    selected(grow,_,room,size,m,n,rows,complete(grow,k,m,n,data,rows,i)) : Outcome}
  dispatch(grow,temporary(ids,scratch),room,k,m,n,data,rows,i,h,
    %Equal.sym(Nat,h,digest,hash) : {finish(grow,k,m,n,data,rows,i,_) == complete(grow,k,m,n,data,rows,i) : Outcome}
    success(B.pending(grow,k,m,data,rows,i),Z.weight(O.level(grow,k)),B.prepare(grow,k,m,c),n,rows,i,digest,ok))

def observe(+k: Nat, +m: B.Memory, +t: I.Table, +n: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +i: Nat, +j: Nat, +h: Nat, hash: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat},
            count: {S.count(B.collect(Z.weight(k),m)) == n : Nat}, done: B.Contract(k,m,t,data,rows,i,j,n)) ->
  Behavior(k,m,t,n,data,rows,i,j,h):
  (published,(issued,rest)) = done
  +move = B.pending(B.growth(k,n),k,m,data,rows,i)
  L.twice(U.Success(move,i),Behavior(k,m,t,n,data,rows,i,j,h),L.duplicate(I.issued(move,i,U.assigned(move,i)),issued),
    a => b => ((published,(a,rest)),+scratch => +pool => outcome(k,m,n,data,rows,i,h,scratch,pool,hash,count,b)))

law execute:
  for +k: Nat
  for +m: B.Memory
  for +t: I.Table
  for +n: Nat
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +h: Nat
  for hash: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat}
  for image: B.Represents(H.buckets(Z.weight(k)),m,t,I.Source{data,rows})
  for stored: {n == D.used(k,t) : Nat}
  for valid: I.Writable(S.row_at(rows,i))
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for prior: I.Index(U.plan(k),t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),I.Source{data,rows}))
  Behavior(k,m,t,n,data,rows,i,j,h)

def execute(k,m,t,n,data,rows,i,j,h,hash,image,stored,valid,apart,prior,capacity,names):
  +k = k
  +m = m
  +t = t
  +n = n
  +data = data
  +rows = rows
  +i = i
  +j = j
  +h = h
  +c : I.Corpus = I.Source{data,rows}
  +xs = H.buckets(Z.weight(k))
  L.twice(B.Represents(xs,m,t,c),Behavior(k,m,t,n,data,rows,i,j,h),B.duplicate(xs,m,t,c,image),a => b =>
    L.twice({n == D.used(k,t) : Nat},Behavior(k,m,t,n,data,rows,i,j,h),B.twice(n,D.used(k,t),stored),x => y =>
      observe(k,m,t,n,data,rows,i,j,h,hash,copied(k,m,t,c,n,x,B.scan(Z.weight(k),m,t,c,a)),
        B.intern(k,m,t,data,rows,i,j,n,b,y,valid,apart,prior,capacity,names))))

# Bootstrapping has no earlier key or representative. No temporary
# allocations occur. Keep the exponent symbolic during normalization.
def first_slot(+k: Nat, h: Nat) -> Nat:
  Bits.masked(64n,h,Z.mask(k))

def startup(+k: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, pool: Nat) -> Outcome:
  +size = Z.weight(k)
  +empty : B.Memory = B.Cleared{}
  reserve(temporary(B.collect(0n,empty),0n),Nat.is_le(size,pool),0n,empty,0n,rows,
    commit(B.probe(B.path(k,h),empty,I.Source{data,rows},I.word(I.Source{data,rows},i),h,False{}),size,empty,0n,rows,i,h))

def initial(space: Bool, k: Nat, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat) -> Outcome:
  match space:
    case False{}: ResizeAbort{0n,B.Cleared{},0n,rows}
    case True{}:
      +k = k
      Committed{Z.weight(k),B.PutSlot{B.Cleared{},first_slot(k,h),1n+i},1n+0n,I.update(rows,i,h,1n+i)}

def first_case(+space: Bool, +k: Nat, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat) ->
  {reserve(True{},space,0n,B.Cleared{},0n,rows,
    commit(I.Hole{first_slot(k,h)},Z.weight(k),B.Cleared{},0n,rows,i,h)) == initial(space,k,rows,i,h) : Outcome}:
  match space:
    case False{}: {==}
    case True{}: {==}

law first:
  for +k: Nat
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +h: Nat
  for +pool: Nat
  {startup(k,data,rows,i,h,pool) == initial(Nat.is_le(Z.weight(k),pool),k,rows,i,h) : Outcome}

def first(k,data,rows,i,h,pool):
  +k = k
  first_case(Nat.is_le(Z.weight(k),pool),k,rows,i,h)

law initialized:
  for +k: Nat
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for valid: I.Writable(S.row_at(rows,i))
  B.Published(False{},k,B.Cleared{},I.Blank{},data,rows,i,
    I.Hole{first_slot(k,I.digest(I.word(I.Source{data,rows},i)))}) &
  {1n == D.used(k,I.add(U.plan(k),I.Blank{},I.Source{data,rows},i)) : Nat}

def initialized(k,data,rows,i,valid):
  +k = k
  +data = data
  +rows = rows
  +i = i
  +c : I.Corpus = I.Source{data,rows}
  (B.published(False{},k,B.Cleared{},I.Blank{},data,rows,i,B.blank(H.buckets(Z.weight(k)),c),valid),
    O.start(k,c,i))

# Re-establish the lookup facts needed by the next request for both
# the newly issued key and an arbitrary earlier token's original key.
def Indexed(+grow: Bool, +k: Nat, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +i: Nat, +j: Nat, +move: I.Search) -> Type:
  +c : I.Corpus = I.Source{data,rows}
  +p = D.plan(grow,k)
  +out = I.add(p,D.table(grow,k,t,c),c,i)
  +after = B.written_rows(data,rows,i,move)
  +now : I.Corpus = I.Source{data,after}
  +id = U.assigned(move,i)
  (I.Stored(S.row_at(after,i),I.digest(I.word(c,i)),id) & I.Index(p,out,now,I.word(now,i),id)) &
  ({S.row_at(after,j) == S.row_at(rows,j) : List<&2,Nat>} & I.Index(p,out,now,I.word(now,j),N.key(N.load(rows,j))))

def after(+grow: Bool, +k: Nat, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
          +i: Nat, +j: Nat, valid: I.Writable(S.row_at(rows,i)), apart: A.Truth(Bool.not(Nat.is_eq(i,j))),
          ready: D.Ready(grow,k,t,I.Source{data,rows},i,j,N.key(N.load(rows,j)))) ->
  Indexed(grow,k,t,data,rows,i,j,I.lookup(D.plan(grow,k),D.table(grow,k,t,I.Source{data,rows}),
    I.Source{data,rows},I.word(I.Source{data,rows},i))):
  (issued,past) = ready
  +k = k
  +t = t
  +data = data
  +rows = rows
  +i = i
  +j = j
  +c : I.Corpus = I.Source{data,rows}
  +p = D.plan(grow,k)
  +before = D.table(grow,k,t,c)
  +actual = I.lookup(p,before,c,I.word(c,i))
  +id = U.assigned(actual,i)
  +old = N.key(N.load(rows,j))
  +h = I.digest(I.word(c,i))
  (I.insert_token(data,rows,p,before,i,h,id,valid,issued),
   I.previous_token(data,rows,p,before,i,h,id,j,old,apart,past))

law retained:
  for +k: Nat
  for +m: B.Memory
  for +t: I.Table
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +n: Nat
  for image: B.Represents(H.buckets(Z.weight(k)),m,t,I.Source{data,rows})
  for stored: {n == D.used(k,t) : Nat}
  for valid: I.Writable(S.row_at(rows,i))
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for prior: I.Index(U.plan(k),t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),I.Source{data,rows}))
  Indexed(B.growth(k,n),k,t,data,rows,i,j,B.pending(B.growth(k,n),k,m,data,rows,i))

def retained(k,m,t,data,rows,i,j,n,image,stored,valid,apart,prior,capacity,names):
  +k = k
  +m = m
  +t = t
  +data = data
  +rows = rows
  +i = i
  +j = j
  +c : I.Corpus = I.Source{data,rows}
  +grow = B.growth(k,n)
  +actual = I.lookup(D.plan(grow,k),D.table(grow,k,t,c),c,I.word(c,i))
  +old = N.key(N.load(rows,j))
  +move = B.pending(grow,k,m,data,rows,i)
  %Equal.sym(I.Search,move,actual,B.found(grow,k,m,t,c,i,image)) : Indexed(grow,k,t,data,rows,i,j,_)
  after(grow,k,t,data,rows,i,j,valid,apart,
    D.branch(grow,k,t,c,i,j,old,%stored : {D.resize(Z.weight(k),_) == grow : Bool} {==},capacity,names,prior))
