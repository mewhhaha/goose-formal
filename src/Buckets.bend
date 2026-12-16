import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capacity.bend as D
import ./Intern.bend as I
import ./Occupancy.bend as O
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Links.bend as L
import ./Names.bend as N
import ./Complement.bend as J
import ./Vacancy.bend as V

# Last store wins. A table here is an array image, independent of the
# insertion history, its capacity or whether a store was to a vacancy.
type Memory is Data:
  Cells{data: List<&2,Nat>}
  Cleared{}
  PutSlot{old: Memory, slot: Nat, value: Nat}

def get(mem: Memory, +at: Nat) -> Nat:
  match mem:
    case Cells{xs}: S.cell(xs,at)
    case Cleared{}: 0n
    case PutSlot{before,slot,value}: Bool.pick(Nat,Nat.is_eq(slot,at),value,get(before,at))

def saved(c: I.Corpus, i: Nat) -> Nat:
  match c:
    case I.Source{text,rows}: S.cell(S.row_at(rows,i),0n)

def Cached(v: Nat, +c: I.Corpus) -> Type:
  match v:
    case 0n: Unit
    case 1n+ +i: {saved(c,i) == I.digest(I.word(c,i)) : Nat}

def Matches(+mem: Memory, t: I.Table, c: I.Corpus, +at: Nat) -> Type:
  {get(mem,at) == I.entry(t,at) : Nat} & Cached(get(mem,at),c)

def Represents(xs: List<&2,Nat>, +mem: Memory, +t: I.Table, +c: I.Corpus) -> Type:
  match xs:
    case Nil{}: Unit
    case at <> rest: Matches(mem,t,c,at) & Represents(rest,mem,t,c)

def twice(+x: Nat, +y: Nat, same: {x == y : Nat}) -> {x == y : Nat} & {x == y : Nat}:
  %same : {x == _ : Nat} & {x == _ : Nat}
  ({==},{==})

def copy_hash(+v: Nat, +c: I.Corpus, ok: Cached(v,c)) -> Cached(v,c) & Cached(v,c):
  match v:
    case 0n: (Unit{},Unit{})
    case 1n+ +i: twice(saved(c,i),I.digest(I.word(c,i)),ok)

def duplicate(+xs: List<&2,Nat>, +mem: Memory, +t: I.Table, +c: I.Corpus, ok: Represents(xs,mem,t,c)) ->
  Represents(xs,mem,t,c) & Represents(xs,mem,t,c):
  match xs:
    case Nil{}: (Unit{},Unit{})
    case +at <> +rest:
      ((same,hash),tail) = ok
      L.twice({get(mem,at) == I.entry(t,at) : Nat},Represents(at <> rest,mem,t,c) & Represents(at <> rest,mem,t,c),
        twice(get(mem,at),I.entry(t,at),same),v => w =>
      L.twice(Cached(get(mem,at),c),Represents(at <> rest,mem,t,c) & Represents(at <> rest,mem,t,c),
        copy_hash(get(mem,at),c,hash),h => g =>
        L.twice(Represents(rest,mem,t,c),Represents(at <> rest,mem,t,c) & Represents(at <> rest,mem,t,c),
          duplicate(rest,mem,t,c,tail),a => b => (((v,h),a),((w,g),b)))))

def collect(n: Nat, +mem: Memory) -> List<&2,Nat>:
  match n:
    case 0n: []
    case 1n+ +i: H.push(get(mem,i),collect(i,mem))

def Hashes(xs: List<&2,Nat>, +c: I.Corpus) -> Type:
  match xs:
    case Nil{}: Unit
    case i <> rest: Cached(1n+i,c) & Hashes(rest,c)

def push(+v: Nat, +xs: List<&2,Nat>, +c: I.Corpus, hash: Cached(v,c), prior: Hashes(xs,c)) ->
  Hashes(H.push(v,xs),c):
  match v:
    case 0n: prior
    case 1n+i: (hash,prior)

def scan_step(+j: Nat, +mem: Memory, +t: I.Table, +c: I.Corpus,
              current: {get(mem,j) == I.entry(t,j) : Nat} & Cached(get(mem,j),c),
              previous: {collect(j,mem) == H.moves(j,t) : List<&2,Nat>} & Hashes(collect(j,mem),c)) ->
  {collect(1n+j,mem) == H.moves(1n+j,t) : List<&2,Nat>} & Hashes(collect(1n+j,mem),c):
  (value,cached) = current
  (rest,hashes) = previous
  eq : {collect(1n+j,mem) == H.moves(1n+j,t) : List<&2,Nat>} =
    %value : {collect(1n+j,mem) == H.push(_,H.moves(j,t)) : List<&2,Nat>}
    %rest : {collect(1n+j,mem) == H.push(get(mem,j),_) : List<&2,Nat>}
    {==}
  (eq,push(get(mem,j),collect(j,mem),c,cached,hashes))

def scan(+n: Nat, +mem: Memory, +t: I.Table, +c: I.Corpus, ok: Represents(H.buckets(n),mem,t,c)) ->
  {collect(n,mem) == H.moves(n,t) : List<&2,Nat>} & Hashes(collect(n,mem),c):
  match n:
    case 0n: ({==},Unit{})
    case 1n+ +j:
      (here,rest) = ok
      scan_step(j,mem,t,c,here,scan(j,mem,t,c,rest))

def store(move: I.Search, mem: Memory, i: Nat) -> Memory:
  match move:
    case I.Hole{at}: PutSlot{mem,at,1n+i}
    case _: mem

def set_at(+test: Bool, +old: Nat, +i: Nat, +c: I.Corpus,
           free: A.Truth(test) -> {0n == old : Nat}, cached: Cached(old,c), fresh: Cached(1n+i,c)) ->
  {Bool.pick(Nat,test,1n+i,old) == Bool.pick(Nat,Nat.is_eq(old,0n),Bool.pick(Nat,test,1n+i,0n),old) : Nat} &
  Cached(Bool.pick(Nat,test,1n+i,old),c):
  match test old:
    case False{} 0n: ({==},Unit{})
    case False{} 1n+j: ({==},cached)
    case True{} 0n: ({==},fresh)
    case True{} 1n+ +j:
      Empty.absurd({1n+i == 1n+j : Nat} & Cached(1n+i,c),B.impossible(j,%free(Unit{}) : Z.Below(_,1n+0n) Unit{}))

def choose(+test: Bool, +a: Nat, +slot: Nat, +xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus,
           equal: A.Truth(test) -> {a == slot : Nat}, here: Matches(m,t,c,a),
           later: A.Truth(L.contains(xs,slot)) -> Matches(m,t,c,slot),
           found: A.Truth(Bool.or(test,L.contains(xs,slot)))) -> Matches(m,t,c,slot):
  match test:
    case True{}:
      %equal(Unit{}) : Matches(m,t,c,_)
      here
    case False{}: later(found)

def read(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +at: Nat,
         ok: Represents(xs,m,t,c), found: A.Truth(L.contains(xs,at))) -> Matches(m,t,c,at):
  match xs:
    case Nil{}:
      match found:
    case +a <> +rest:
      (here,tail) = ok
      choose(Nat.is_eq(a,at),a,at,rest,m,t,c,p => Q.identical(a,at,p),here,
        p => read(rest,m,t,c,at,tail,p),found)

def written(+old: Nat, +slot: Nat, +at: Nat, +i: Nat) ->
  {Bool.pick(Nat,Nat.is_eq(old,0n),Bool.pick(Nat,Nat.is_eq(slot,at),1n+i,0n),old) ==
   I.fill(old,at,I.Hole{slot},i) : Nat}:
  match old:
    case 0n: {==}
    case 1n+n: {==}

def same_value(+slot: Nat, +at: Nat, +t: I.Table, +old: Nat, free: {0n == I.entry(t,slot) : Nat},
               value: {old == I.entry(t,at) : Nat}, same: A.Truth(Nat.is_eq(slot,at))) ->
  {0n == old : Nat}:
  %Equal.sym(Nat,old,I.entry(t,at),value) : {0n == _ : Nat}
  %Q.identical(slot,at,same) : {0n == I.entry(t,_) : Nat}
  free

def cell(+m: Memory, +t: I.Table, +c: I.Corpus, +slot: Nat, +at: Nat, +i: Nat,
         free: {0n == I.entry(t,slot) : Nat}, before: Matches(m,t,c,at), fresh: Cached(1n+i,c)) ->
  Matches(PutSlot{m,slot,1n+i},I.More{t,I.Hole{slot},i},c,at):
  (value,cached) = before
  +v = get(m,at)
  +out = get(PutSlot{m,slot,1n+i},at)
  L.twice({v == I.entry(t,at) : Nat},Matches(PutSlot{m,slot,1n+i},I.More{t,I.Hole{slot},i},c,at),
    twice(v,I.entry(t,at),value),a => b =>
    %a : {out == I.fill(_,at,I.Hole{slot},i) : Nat} & Cached(out,c)
    %written(v,slot,at,i) : {out == _ : Nat} & Cached(out,c)
    set_at(Nat.is_eq(slot,at),v,i,c,p => same_value(slot,at,t,v,free,b,p),cached,fresh))

def put(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +slot: Nat, +i: Nat,
        free: {0n == I.entry(t,slot) : Nat}, ok: Represents(xs,m,t,c), fresh: Cached(1n+i,c)) ->
  Represents(xs,PutSlot{m,slot,1n+i},I.More{t,I.Hole{slot},i},c):
  match xs:
    case Nil{}: Unit{}
    case +at <> +rest:
      (here,tail) = ok
      L.twice({0n == I.entry(t,slot) : Nat},Represents(at <> rest,PutSlot{m,slot,1n+i},I.More{t,I.Hole{slot},i},c),
        twice(0n,I.entry(t,slot),free),a => b =>
        L.twice(Cached(1n+i,c),Represents(at <> rest,PutSlot{m,slot,1n+i},I.More{t,I.Hole{slot},i},c),
          copy_hash(1n+i,c,fresh),x => y =>
          (cell(m,t,c,slot,at,i,a,here,x),put(rest,m,t,c,slot,i,b,tail,y))))

def twice_false(+f: Bool, p: {False{} == f : Bool}) -> {False{} == f : Bool} & {False{} == f : Bool}:
  %p : {False{} == _ : Bool} & {False{} == _ : Bool}
  ({==},{==})

def unchanged(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +move: I.Search, +i: Nat,
              skip: {False{} == H.room(move) : Bool}, ok: Represents(xs,m,t,c)) ->
  Represents(xs,m,I.More{t,move,i},c):
  match xs:
    case Nil{}: Unit{}
    case +at <> +rest:
      ((value,cached),tail) = ok
      +out : I.Table = I.More{t,move,i}
      +f = H.room(move)
      L.twice({False{} == f : Bool},Represents(at <> rest,m,out,c),twice_false(f,skip),a => b =>
      ((%O.no_write(I.entry(t,at),at,move,i,O.silent(move,at,i,a)) : {get(m,at) == _ : Nat}
        value,cached),unchanged(rest,m,t,c,move,i,b,tail)))

def apply(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +move: I.Search, +i: Nat,
          ok: Represents(xs,m,t,c), valid: O.Valid(move,xs,t), fresh: Cached(1n+i,c)) ->
  Represents(xs,store(move,m,i),I.More{t,move,i},c):
  match move:
    case I.Hole{+at}:
      (inside,free) = valid
      put(xs,m,t,c,at,i,free,ok,fresh)
    case I.Hit{+rep}: unchanged(xs,m,t,c,I.Hit{rep},i,{==},ok)
    case I.Full{}: unchanged(xs,m,t,c,I.Full{},i,{==},ok)

# Relocation only seeks a zero. The normal probe loads the hash from
# the token row, checks the byte count and stops at the first mismatch.
def test(+c: I.Corpus, +rep: Nat, +w: List<&2,Nat>, h: Nat) -> Bool:
  +v = I.word(c,rep)
  Bool.and(Bool.and(Nat.is_eq(h,saved(c,rep)),Nat.is_eq(S.count(w),S.count(v))),Q.equal(w,v))

def inspect(old: Nat, at: Nat, c: I.Corpus, w: List<&2,Nat>, h: Nat, moving: Bool, rest: I.Search) -> I.Search:
  match old moving:
    case 0n _: I.Hole{at}
    case 1n+i True{}: rest
    case 1n+ +i False{}: I.prefer(test(c,i,w,h),i,rest)

def probe(path: List<&2,Nat>, +m: Memory, +c: I.Corpus, +w: List<&2,Nat>, +h: Nat, +moving: Bool) -> I.Search:
  match path:
    case Nil{}: I.Full{}
    case +at <> +more: inspect(get(m,at),at,c,w,h,moving,probe(more,m,c,w,h,moving))

def filters(+w: List<&2,Nat>, +v: List<&2,Nat>, equal: A.Truth(Q.equal(w,v))) ->
  {Bool.and(Nat.is_eq(I.digest(w),I.digest(v)),Nat.is_eq(S.count(w),S.count(v))) == True{} : Bool}:
  %Q.reflect(w,v,equal) : {Bool.and(Nat.is_eq(I.digest(w),I.digest(_)),Nat.is_eq(S.count(w),S.count(_))) == True{} : Bool}
  I.reflexive(I.digest(w),S.count(w))

def passes(+c: I.Corpus, +rep: Nat, +w: List<&2,Nat>, cached: Cached(1n+rep,c)) ->
  {test(c,rep,w,I.digest(w)) == Q.equal(w,I.word(c,rep)) : Bool}:
  +v = I.word(c,rep)
  %Equal.sym(Nat,saved(c,rep),I.digest(v),cached) :
    {Bool.and(Bool.and(Nat.is_eq(I.digest(w),_),Nat.is_eq(S.count(w),S.count(v))),Q.equal(w,v)) == Q.equal(w,v) : Bool}
  I.keep(Bool.and(Nat.is_eq(I.digest(w),I.digest(v)),Nat.is_eq(S.count(w),S.count(v))),
         Q.equal(w,v),ok => filters(w,v,ok))

def expected(moving: Bool, path: List<&2,Nat>, t: I.Table, c: I.Corpus, w: List<&2,Nat>) -> I.Search:
  match moving:
    case True{}: H.seek(path,t)
    case False{}: I.find(path,t,c,w)

def at_slot(moving: Bool, v: Nat, at: Nat, c: I.Corpus, w: List<&2,Nat>, rest: I.Search) -> I.Search:
  match moving:
    case True{}: H.vacant(v,at,rest)
    case False{}: I.inspect(v,at,c,w,rest)

def check_slot(+v: Nat, +moving: Bool, +at: Nat, +c: I.Corpus, +w: List<&2,Nat>, +rest: I.Search,
               cache: Cached(v,c)) ->
  {inspect(v,at,c,w,I.digest(w),moving,rest) == at_slot(moving,v,at,c,w,rest) : I.Search}:
  match v moving:
    case 0n True{}: {==}
    case 0n False{}: {==}
    case 1n+i True{}: {==}
    case 1n+ +i False{}:
      %passes(c,i,w,cache) : {I.prefer(test(c,i,w,I.digest(w)),i,rest) == I.prefer(_,i,rest) : I.Search}
      {==}

def unroll(+moving: Bool, +at: Nat, +rest: List<&2,Nat>, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>) ->
  {at_slot(moving,I.entry(t,at),at,c,w,expected(moving,rest,t,c,w)) == expected(moving,at <> rest,t,c,w) : I.Search}:
  match moving:
    case True{}: {==}
    case False{}: {==}

def step(+at: Nat, +rest: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>, +moving: Bool,
         current: Matches(m,t,c,at), next: {probe(rest,m,c,w,I.digest(w),moving) == expected(moving,rest,t,c,w) : I.Search}) ->
  {probe(at <> rest,m,c,w,I.digest(w),moving) == expected(moving,at <> rest,t,c,w) : I.Search}:
  (v,cache) = current
  +r = probe(rest,m,c,w,I.digest(w),moving)
  %unroll(moving,at,rest,t,c,w) :
    {inspect(get(m,at),at,c,w,I.digest(w),moving,r) == _ : I.Search}
  %v : {inspect(get(m,at),at,c,w,I.digest(w),moving,r) == at_slot(moving,_,at,c,w,expected(moving,rest,t,c,w)) : I.Search}
  %next : {inspect(get(m,at),at,c,w,I.digest(w),moving,r) == at_slot(moving,get(m,at),at,c,w,_) : I.Search}
  check_slot(get(m,at),moving,at,c,w,r,cache)

def stop(+moving: Bool, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>) ->
  {I.Full{} == expected(moving,[],t,c,w) : I.Search}:
  match moving:
    case False{}: {==}
    case True{}: {==}

def walk(+path: List<&2,Nat>, +xs: List<&2,Nat>, +m: Memory, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>, +moving: Bool,
         ok: Represents(xs,m,t,c), bounded: A.Truth(H.covered(path,xs))) ->
  {probe(path,m,c,w,I.digest(w),moving) == expected(moving,path,t,c,w) : I.Search}:
  match path:
    case Nil{}: stop(moving,t,c,w)
    case +at <> +rest:
      L.twice(Represents(xs,m,t,c),{probe(at <> rest,m,c,w,I.digest(w),moving) == expected(moving,at <> rest,t,c,w) : I.Search},
        duplicate(xs,m,t,c,ok),a => b =>
        V.use(L.contains(xs,at),H.covered(rest,xs),{probe(at <> rest,m,c,w,I.digest(w),moving) == expected(moving,at <> rest,t,c,w) : I.Search},
          L.split(L.contains(xs,at),H.covered(rest,xs),bounded),here => later =>
          step(at,rest,m,t,c,w,moving,read(xs,m,t,c,at,a,here),walk(rest,xs,m,t,c,w,moving,b,later))))

def path(+k: Nat, h: Nat) -> List<&2,Nat>:
  I.orbit(Z.weight(k),B.masked(64n,h,Z.mask(k)),Z.mask(k))

def relocate(ids: List<&2,Nat>, +k: Nat, +c: I.Corpus) -> Memory:
  match ids:
    case Nil{}: Cleared{}
    case +i <> rest:
      +m = relocate(rest,k,c)
      +h = saved(c,i)
      store(probe(path(k,h),m,c,I.word(c,i),h,True{}),m,i)

def blank(+xs: List<&2,Nat>, +c: I.Corpus) -> Represents(xs,Cleared{},I.Blank{},c):
  match xs:
    case Nil{}: Unit{}
    case at <> rest: (({==},Unit{}),blank(rest,c))

def one(+m: Memory, +t: I.Table, +k: Nat, +c: I.Corpus, +i: Nat, hash: Cached(1n+i,c),
        before: Represents(H.buckets(Z.weight(k)),m,t,c)) ->
  Represents(H.buckets(Z.weight(k)),store(probe(path(k,saved(c,i)),m,c,I.word(c,i),saved(c,i),True{}),m,i),
             I.More{t,H.place(U.plan(k),t,c,i),i},c):
  +w = I.word(c,i)
  +slots = H.buckets(Z.weight(k))
  +p = path(k,I.digest(w))
  +dst : I.Table = I.More{t,H.place(U.plan(k),t,c,i),i}
  L.twice(Cached(1n+i,c),Represents(slots,store(probe(path(k,saved(c,i)),m,c,w,saved(c,i),True{}),m,i),dst,c),
    copy_hash(1n+i,c,hash),a => b =>
    %Equal.sym(Nat,saved(c,i),I.digest(w),a) : Represents(slots,store(probe(path(k,_),m,c,w,_,True{}),m,i),dst,c)
    L.twice(Represents(slots,m,t,c),Represents(slots,store(probe(p,m,c,w,I.digest(w),True{}),m,i),dst,c),
      duplicate(slots,m,t,c,before),x => y =>
      %Equal.sym(I.Search,probe(p,m,c,w,I.digest(w),True{}),H.seek(p,t),
        walk(p,slots,m,t,c,w,True{},x,H.masked_path(Z.weight(k),Z.mask(k),w))) :
        Represents(slots,store(_,m,i),dst,c)
      apply(slots,m,t,c,H.seek(p,t),i,y,O.seek(p,slots,t,H.masked_path(Z.weight(k),Z.mask(k),w)),b)))

law rebuilt:
  for +ids: List<&2,Nat>
  for +k: Nat
  for +c: I.Corpus
  for hashes: Hashes(ids,c)
  Represents(H.buckets(Z.weight(k)),relocate(ids,k,c),H.rebuild(ids,U.plan(k),c),c)

def rebuilt(ids,k,c,hashes):
  match ids:
    case Nil{}: blank(H.buckets(Z.weight(k)),c)
    case +i <> +rest:
      (h,later) = hashes
      +k = k
      +c = c
      one(relocate(rest,k,c),H.rebuild(rest,U.plan(k),c),k,c,i,h,rebuilt(rest,k,c,later))

def copied(+k: Nat, +t: I.Table, +c: I.Corpus, +ids: List<&2,Nat>,
           scanned: {ids == H.moves(Z.weight(k),t) : List<&2,Nat>} & Hashes(ids,c)) ->
  Represents(H.buckets(Z.weight(1n+k)),relocate(ids,1n+k,c),D.table(True{},k,t,c),c):
  (same,hashes) = scanned
  %same : Represents(H.buckets(Z.weight(1n+k)),relocate(ids,1n+k,c),H.rebuild(_,U.plan(1n+k),c),c)
  rebuilt(ids,1n+k,c,hashes)

def prepare(grow: Bool, +k: Nat, m: Memory, c: I.Corpus) -> Memory:
  match grow:
    case True{}: relocate(collect(Z.weight(k),m),1n+k,c)
    case False{}: m

def prepared(+grow: Bool, +k: Nat, +m: Memory, +t: I.Table, +c: I.Corpus,
             ok: Represents(H.buckets(Z.weight(k)),m,t,c)) ->
  Represents(H.buckets(Z.weight(O.level(grow,k))),prepare(grow,k,m,c),D.table(grow,k,t,c),c):
  match grow:
    case True{}: copied(k,t,c,collect(Z.weight(k),m),scan(Z.weight(k),m,t,c,ok))
    case False{}: ok

def action(+grow: Bool, +k: Nat, +m: Memory, +c: I.Corpus, +i: Nat, +h: Nat) -> I.Search:
  probe(path(O.level(grow,k),h),prepare(grow,k,m,c),c,I.word(c,i),h,False{})

def found(+grow: Bool, +k: Nat, +m: Memory, +t: I.Table, +c: I.Corpus, +i: Nat,
          ok: Represents(H.buckets(Z.weight(k)),m,t,c)) ->
  {action(grow,k,m,c,i,I.digest(I.word(c,i))) ==
   I.lookup(D.plan(grow,k),D.table(grow,k,t,c),c,I.word(c,i)) : I.Search}:
  match grow:
    case False{}:
      walk(I.path(U.plan(k),I.word(c,i)),H.buckets(Z.weight(k)),m,t,c,I.word(c,i),False{},ok,
        H.masked_path(Z.weight(k),Z.mask(k),I.word(c,i)))
    case True{}:
      walk(I.path(U.plan(1n+k),I.word(c,i)),H.buckets(Z.weight(1n+k)),prepare(True{},k,m,c),
        D.table(True{},k,t,c),c,I.word(c,i),False{},prepared(True{},k,m,t,c,ok),
        H.masked_path(Z.weight(1n+k),Z.mask(1n+k),I.word(c,i)))

def refresh(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, +id: Nat) -> I.Corpus:
  I.Source{data,I.update(rows,i,h,id)}

def renewed(+same: Bool, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, +id: Nat, +j: Nat,
            yes: A.Truth(same) -> {i == j : Nat},
            no: A.Truth(Bool.not(same)) -> {S.row_at(I.update(rows,i,h,id),j) == S.row_at(rows,j) : List<&2,Nat>},
            fresh: {saved(refresh(data,rows,i,h,id),i) == h : Nat},
            valid: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat},
            old: Cached(1n+j,I.Source{data,rows})) ->
  {saved(refresh(data,rows,i,h,id),j) == I.digest(I.word(I.Source{data,rows},j)) : Nat}:
  match same:
    case True{}:
      +c : I.Corpus = I.Source{data,rows}
      +after = refresh(data,rows,i,h,id)
      %yes(Unit{}) : {saved(after,_) == I.digest(I.word(c,_)) : Nat}
      %valid : {saved(after,i) == _ : Nat}
      fresh
    case False{}:
      %Equal.sym(List<&2,Nat>,S.row_at(I.update(rows,i,h,id),j),S.row_at(rows,j),no(Unit{})) :
        {S.cell(_,0n) == I.digest(I.word(I.Source{data,rows},j)) : Nat}
      old

def keep_hash(+v: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +h: Nat, +id: Nat,
              fresh: {saved(refresh(data,rows,i,h,id),i) == h : Nat},
              valid: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat},
              old: Cached(v,I.Source{data,rows})) -> Cached(v,refresh(data,rows,i,h,id)):
  match v:
    case 0n: Unit{}
    case 1n+ +j:
      +c : I.Corpus = I.Source{data,rows}
      +after = refresh(data,rows,i,h,id)
      %Equal.sym(List<&2,Nat>,I.word(after,j),I.word(c,j),I.spelling_frame(data,rows,i,h,id,j)) :
        {saved(after,j) == I.digest(_) : Nat}
      renewed(Nat.is_eq(i,j),data,rows,i,h,id,j,p => Q.identical(i,j,p),
        p => I.untouched(rows,i,j,h,id,p),fresh,valid,old)

def renew(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
          +i: Nat, +h: Nat, +id: Nat, ok: Represents(xs,m,t,I.Source{data,rows}),
          fresh: {saved(refresh(data,rows,i,h,id),i) == h : Nat},
          valid: {h == I.digest(I.word(I.Source{data,rows},i)) : Nat}) ->
  Represents(xs,m,t,refresh(data,rows,i,h,id)):
  match xs:
    case Nil{}: Unit{}
    case +at <> +rest:
      ((same,hash),tail) = ok
      +out = refresh(data,rows,i,h,id)
      +digest = I.digest(I.word(I.Source{data,rows},i))
      L.twice({saved(out,i) == h : Nat},Represents(at <> rest,m,t,out),twice(saved(out,i),h,fresh),a => b =>
        L.twice({h == digest : Nat},Represents(at <> rest,m,t,out),twice(h,digest,valid),d => e =>
          ((same,keep_hash(get(m,at),data,rows,i,h,id,a,d,hash)),renew(rest,m,t,data,rows,i,h,id,tail,b,e))))

def install(+xs: List<&2,Nat>, +m: Memory, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +i: Nat, +move: I.Search, ok: Represents(xs,m,t,I.Source{data,rows}), free: O.Valid(move,xs,t),
            writable: I.Writable(S.row_at(rows,i))) ->
  Represents(xs,store(move,m,i),I.More{t,move,i},
    refresh(data,rows,i,I.digest(I.word(I.Source{data,rows},i)),U.assigned(move,i))):
  +c : I.Corpus = I.Source{data,rows}
  +h = I.digest(I.word(c,i))
  +id = U.assigned(move,i)
  +out = refresh(data,rows,i,h,id)
  +token = S.row_at(I.update(rows,i,h,id),i)
  L.twice({saved(out,i) == h : Nat},Represents(xs,store(move,m,i),I.More{t,move,i},out),
    twice(saved(out,i),h,Pair.fst({S.cell(token,0n) == h : Nat},{S.cell(token,3n) == id : Nat},
      I.stored(rows,i,h,id,writable))),a => b =>
    apply(xs,m,t,out,move,i,renew(xs,m,t,data,rows,i,h,id,ok,a,{==}),free,
      %Equal.sym(List<&2,Nat>,I.word(out,i),I.word(c,i),I.spelling_frame(data,rows,i,h,id,i)) :
        {saved(out,i) == I.digest(_) : Nat}
      b))

def safe_slot(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>) ->
  O.Valid(I.lookup(D.plan(grow,k),t,c,w),H.buckets(Z.weight(O.level(grow,k))),t):
  match grow:
    case False{}:
      O.find(I.path(U.plan(k),w),H.buckets(Z.weight(k)),t,c,w,H.masked_path(Z.weight(k),Z.mask(k),w))
    case True{}:
      O.find(I.path(U.plan(1n+k),w),H.buckets(Z.weight(1n+k)),t,c,w,H.masked_path(Z.weight(1n+k),Z.mask(1n+k),w))

def pending(+grow: Bool, +k: Nat, +m: Memory, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> I.Search:
  +c : I.Corpus = I.Source{data,rows}
  action(grow,k,m,c,i,I.digest(I.word(c,i)))

def Published(+grow: Bool, +k: Nat, +m: Memory, +t: I.Table, +data: List<&2,Nat>,
              +rows: List<&2,List<&2,Nat>>, +i: Nat, +move: I.Search) -> Type:
  +c : I.Corpus = I.Source{data,rows}
  +h = I.digest(I.word(c,i))
  Represents(H.buckets(Z.weight(O.level(grow,k))),store(move,prepare(grow,k,m,c),i),
             I.add(D.plan(grow,k),D.table(grow,k,t,c),c,i),refresh(data,rows,i,h,U.assigned(move,i)))

law published:
  for +grow: Bool
  for +k: Nat
  for +m: Memory
  for +t: I.Table
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: Represents(H.buckets(Z.weight(k)),m,t,I.Source{data,rows})
  for writable: I.Writable(S.row_at(rows,i))
  Published(grow,k,m,t,data,rows,i,pending(grow,k,m,data,rows,i))

def published(grow,k,m,t,data,rows,i,ok,writable):
  +grow = grow
  +k = k
  +m = m
  +t = t
  +data = data
  +rows = rows
  +i = i
  +c : I.Corpus = I.Source{data,rows}
  +w = I.word(c,i)
  +xs = H.buckets(Z.weight(k))
  +table = D.table(grow,k,t,c)
  +move = I.lookup(D.plan(grow,k),table,c,w)
  L.twice(Represents(xs,m,t,c),Published(grow,k,m,t,data,rows,i,pending(grow,k,m,data,rows,i)),
    duplicate(xs,m,t,c,ok),a => b =>
    %Equal.sym(I.Search,pending(grow,k,m,data,rows,i),move,found(grow,k,m,t,c,i,a)) :
      Published(grow,k,m,t,data,rows,i,_)
    install(H.buckets(Z.weight(O.level(grow,k))),prepare(grow,k,m,c),table,data,rows,i,move,
      prepared(grow,k,m,t,c,b),safe_slot(grow,k,table,c,w),writable))

def written_rows(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, move: I.Search) -> List<&2,List<&2,Nat>>:
  I.update(rows,i,I.digest(I.word(I.Source{data,rows},i)),U.assigned(move,i))

def EqualKeys(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> Type:
  +c : I.Corpus = I.Source{data,rows}
  {Nat.is_eq(N.key(N.load(rows,i)),N.key(N.load(rows,j))) == Q.equal(I.word(c,i),I.word(c,j)) : Bool}

def keys(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
         +p: I.Plan, +t: I.Table, +h: Nat, +id: Nat, valid: I.Writable(S.row_at(rows,i)),
         apart: A.Truth(Bool.not(Nat.is_eq(i,j))),
         issued: I.Issued(I.lookup(p,t,I.Source{data,rows},I.word(I.Source{data,rows},i)),i,id),
         prior: I.Index(p,t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))) ->
  EqualKeys(data,I.update(rows,i,h,id),i,j):
  +after = I.update(rows,i,h,id)
  +out : I.Corpus = I.Source{data,after}
  +table = I.add(p,t,I.Source{data,rows},i)
  I.canonical(p,table,out,N.key(N.load(after,i)),N.key(N.load(after,j)),I.word(out,i),I.word(out,j),
    I.linked(p,table,data,after,i,h,id,I.insert_token(data,rows,p,t,i,h,id,valid,issued)),
    I.retained_link(p,table,data,after,S.row_at(rows,j),j,
      I.previous_token(data,rows,p,t,i,h,id,j,N.key(N.load(rows,j)),apart,prior)))

def writable(+row: List<&2,Nat>, valid: I.Writable(row)) -> I.Writable(row) & I.Writable(row):
  match row:
    case a <> b <> c <> d <> tail: (Unit{},Unit{})
    case Nil{}:
      match valid:
    case a <> Nil{}:
      match valid:
    case a <> b <> Nil{}:
      match valid:
    case a <> b <> c <> Nil{}:
      match valid:

def IssuedKeys(+grow: Bool, +k: Nat, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
           +i: Nat, +j: Nat, +n: Nat, +move: I.Search) -> Type:
  +c : I.Corpus = I.Source{data,rows}
  +after = written_rows(data,rows,i,move)
  +table = I.add(D.plan(grow,k),D.table(grow,k,t,c),c,i)
  U.Success(move,i) & ({O.updated(move,n) == D.used(O.level(grow,k),table) : Nat} &
    (I.Stored(S.row_at(after,i),I.digest(I.word(c,i)),U.assigned(move,i)) &
    ({S.row_at(after,j) == S.row_at(rows,j) : List<&2,Nat>} & EqualKeys(data,after,i,j))))

def conclude(+grow: Bool, +k: Nat, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
             +i: Nat, +j: Nat, +n: Nat, valid: I.Writable(S.row_at(rows,i)), apart: A.Truth(Bool.not(Nat.is_eq(i,j))),
             ready: D.Ready(grow,k,t,I.Source{data,rows},i,j,N.key(N.load(rows,j))),
             count: {O.next(grow,k,t,I.Source{data,rows},i,n) ==
               D.used(O.level(grow,k),I.add(D.plan(grow,k),D.table(grow,k,t,I.Source{data,rows}),I.Source{data,rows},i)) : Nat}) ->
  IssuedKeys(grow,k,t,data,rows,i,j,n,I.lookup(D.plan(grow,k),D.table(grow,k,t,I.Source{data,rows}),I.Source{data,rows},I.word(I.Source{data,rows},i))):
  (done,prior) = ready
  +c : I.Corpus = I.Source{data,rows}
  +w = I.word(c,i)
  +p = D.plan(grow,k)
  +before = D.table(grow,k,t,c)
  +move = I.lookup(p,before,c,w)
  +id = U.assigned(move,i)
  +h = I.digest(w)
  +row = S.row_at(rows,i)
  +diff = Bool.not(Nat.is_eq(i,j))
  L.twice(U.Success(move,i),IssuedKeys(grow,k,t,data,rows,i,j,n,move),L.duplicate(I.issued(move,i,id),done),ok => issued =>
    L.twice(I.Writable(row),IssuedKeys(grow,k,t,data,rows,i,j,n,move),writable(row,valid),a => b =>
      L.twice(A.Truth(diff),IssuedKeys(grow,k,t,data,rows,i,j,n,move),L.duplicate(diff,apart),x => y =>
        (ok,(count,(I.stored(rows,i,h,id,a),(I.untouched(rows,i,j,h,id,x),
          keys(data,rows,i,j,p,before,h,id,b,y,issued,prior))))))))

def growth(k: Nat, n: Nat) -> Bool:
  D.resize(Z.weight(k),n)

def Contract(+k: Nat, +m: Memory, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
             +i: Nat, +j: Nat, +n: Nat) -> Type:
  +grow = growth(k,n)
  +move = pending(grow,k,m,data,rows,i)
  Published(grow,k,m,t,data,rows,i,move) & IssuedKeys(grow,k,t,data,rows,i,j,n,move)

# The guard depends on the stored count even if the request is a hit.
# The same bucket and token images supply all loads and receive all stores.
law intern:
  for +k: Nat
  for +m: Memory
  for +t: I.Table
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +n: Nat
  for image: Represents(H.buckets(Z.weight(k)),m,t,I.Source{data,rows})
  for stored: {n == D.used(k,t) : Nat}
  for valid: I.Writable(S.row_at(rows,i))
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for prior: I.Index(U.plan(k),t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),I.Source{data,rows}))
  Contract(k,m,t,data,rows,i,j,n)

def intern(k,m,t,data,rows,i,j,n,image,stored,valid,apart,prior,capacity,names):
  +k = k
  +m = m
  +t = t
  +data = data
  +rows = rows
  +i = i
  +j = j
  +n = n
  +c : I.Corpus = I.Source{data,rows}
  +grow = growth(k,n)
  +xs = H.buckets(Z.weight(k))
  +row = S.row_at(rows,i)
  +move = pending(grow,k,m,data,rows,i)
  +abstract = I.lookup(D.plan(grow,k),D.table(grow,k,t,c),c,I.word(c,i))
  +separate = U.separate(H.moves(Z.weight(k),t),c)
  L.twice(Represents(xs,m,t,c),Contract(k,m,t,data,rows,i,j,n),duplicate(xs,m,t,c,image),a => b =>
    L.twice(I.Writable(row),Contract(k,m,t,data,rows,i,j,n),writable(row,valid),x => y =>
      (published(grow,k,m,t,data,rows,i,a,x),
       %Equal.sym(I.Search,move,abstract,found(grow,k,m,t,c,i,b)) : IssuedKeys(grow,k,t,data,rows,i,j,n,_)
       L.twice(Z.Below(k,62n),IssuedKeys(grow,k,t,data,rows,i,j,n,abstract),J.twice(k,62n,capacity),p => q =>
         L.twice(A.Truth(separate),IssuedKeys(grow,k,t,data,rows,i,j,n,abstract),L.duplicate(separate,names),r => s =>
           L.twice({n == D.used(k,t) : Nat},IssuedKeys(grow,k,t,data,rows,i,j,n,abstract),
             twice(n,D.used(k,t),stored),u => v =>
             conclude(grow,k,t,data,rows,i,j,n,y,apart,
               D.branch(grow,k,t,c,i,j,N.key(N.load(rows,j)),%u : {D.resize(Z.weight(k),_) == grow : Bool} {==},p,r,prior),
               O.counter(grow,k,t,c,i,n,v,q,s))))))))
