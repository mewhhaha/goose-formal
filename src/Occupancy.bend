import Base
import ./Bounds.bend as A
import ./Capacity.bend as D
import ./Intern.bend as I
import ./Links.bend as L
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Vacancy.bend as V

# The producer increments ident_count only when publishing a new key.
# Scanning for relocation retains exactly one representative per used slot.
def updated(move: I.Search, count: Nat) -> Nat:
  match move:
    case I.Hole{at}: 1n+count
    case I.Hit{rep}: count
    case I.Full{}: count

def saved(old: Nat, +ids: List<&2,Nat>) ->
  {S.count(H.push(old,ids)) == V.add(old,S.count(ids)) : Nat}:
  match old:
    case 0n: {==}
    case 1n+i: {==}

def scanned(+slots: List<&2,Nat>, +t: I.Table) ->
  {S.count(H.collect(slots,t)) == V.occupied(slots,t) : Nat}:
  match slots:
    case Nil{}: {==}
    case +x <> +xs:
      %scanned(xs,t) : {S.count(H.collect(x <> xs,t)) == V.add(I.entry(t,x),_) : Nat}
      saved(I.entry(t,x),H.collect(xs,t))

def no_write(+old: Nat, +at: Nat, +move: I.Search, +i: Nat,
             miss: {0n == I.write(at,move,i) : Nat}) ->
  {old == I.fill(old,at,move,i) : Nat}:
  match old:
    case 0n: miss
    case 1n+n: {==}

def missed(+test: Bool, +i: Nat, p: A.Truth(Bool.not(test))) ->
  {0n == Bool.pick(Nat,test,1n+i,0n) : Nat}:
  match test:
    case True{}: match p:
    case False{}: {==}

def idle(+xs: List<&2,Nat>, +t: I.Table, +slot: Nat, +i: Nat, absent: A.Truth(V.absent(xs,slot))) ->
  {V.occupied(xs,t) == V.occupied(xs,I.More{t,I.Hole{slot},i}) : Nat}:
  match xs:
    case Nil{}: {==}
    case +at <> +rest:
      +op : I.Search = I.Hole{slot}
      +test = Nat.is_eq(slot,at)
      V.use(Bool.not(test),V.absent(rest,slot),
        {V.occupied(at <> rest,t) == V.occupied(at <> rest,I.More{t,op,i}) : Nat},
        L.split(Bool.not(test),V.absent(rest,slot),absent),
        here => later =>
          %no_write(I.entry(t,at),at,op,i,missed(test,i,here)) :
            {V.occupied(at <> rest,t) == V.add(_,V.occupied(rest,I.More{t,op,i})) : Nat}
          %idle(rest,t,slot,i,later) : {V.occupied(at <> rest,t) == V.add(I.entry(t,at),_) : Nat}
          {==})

def reverse(+x: Nat, +y: Nat) -> {Nat.is_eq(x,y) == Nat.is_eq(y,x) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+n 0n: {==}
    case 1n+i 1n+j: reverse(i,j)

def bump(+old: Nat, +n: Nat) -> {1n+V.add(old,n) == V.add(old,1n+n) : Nat}:
  match old:
    case 0n: {==}
    case 1n+i: {==}

def Gain(+xs: List<&2,Nat>, +t: I.Table, +slot: Nat, i: Nat) -> Type:
  {1n+V.occupied(xs,t) == V.occupied(xs,I.More{t,I.Hole{slot},i}) : Nat}

def first(+xs: List<&2,Nat>, +t: I.Table, +slot: Nat, +i: Nat,
          free: {0n == I.entry(t,slot) : Nat}, rest: A.Truth(V.absent(xs,slot))) ->
  Gain(slot <> xs,t,slot,i):
  +op : I.Search = I.Hole{slot}
  %free :
    {1n+V.add(_,V.occupied(xs,t)) == V.add(I.fill(_,slot,op,i),V.occupied(xs,I.More{t,op,i})) : Nat}
  %Equal.sym(Bool,Nat.is_eq(slot,slot),True{},Q.reflexive(slot)) :
    {1n+V.occupied(xs,t) == V.add(Bool.pick(Nat,_,1n+i,0n),V.occupied(xs,I.More{t,op,i})) : Nat}
  %idle(xs,t,slot,i,rest) : {1n+V.occupied(xs,t) == 1n+_ : Nat}
  {==}

def gain_step(+same: Bool, +at: Nat, +xs: List<&2,Nat>, +t: I.Table, +slot: Nat, +i: Nat,
              test: {same == Nat.is_eq(at,slot) : Bool},
              free: {0n == I.entry(t,slot) : Nat}, rest: A.Truth(V.absent(xs,at)),
              found: A.Truth(Bool.or(same,L.contains(xs,slot))),
              later: A.Truth(L.contains(xs,slot)) -> {0n == I.entry(t,slot) : Nat} -> Gain(xs,t,slot,i)) ->
  Gain(at <> xs,t,slot,i):
  match same:
    case True{}:
      proof : A.Truth(Nat.is_eq(at,slot)) = %test : A.Truth(_) Unit{}
      +same = Q.identical(at,slot,proof)
      %Equal.sym(Nat,at,slot,same) : Gain(_ <> xs,t,slot,i)
      first(xs,t,slot,i,free,%same : A.Truth(V.absent(xs,_)) rest)
    case False{}:
      +op : I.Search = I.Hole{slot}
      +absent = Equal.trans(Bool,False{},Nat.is_eq(at,slot),Nat.is_eq(slot,at),test,reverse(at,slot))
      no : A.Truth(Bool.not(Nat.is_eq(slot,at))) = %absent : A.Truth(Bool.not(_)) Unit{}
      %no_write(I.entry(t,at),at,op,i,missed(Nat.is_eq(slot,at),i,no)) :
        {1n+V.occupied(at <> xs,t) == V.add(_,V.occupied(xs,I.More{t,op,i})) : Nat}
      %later(found,free) : {1n+V.occupied(at <> xs,t) == V.add(I.entry(t,at),_) : Nat}
      bump(I.entry(t,at),V.occupied(xs,t))

def gain(+xs: List<&2,Nat>, +t: I.Table, +slot: Nat, +i: Nat,
         distinct: A.Truth(V.distinct(xs)), found: A.Truth(L.contains(xs,slot)),
         free: {0n == I.entry(t,slot) : Nat}) -> Gain(xs,t,slot,i):
  match xs:
    case Nil{}: match found:
    case +at <> +rest:
      V.use(V.absent(rest,at),V.distinct(rest),Gain(at <> rest,t,slot,i),
        L.split(V.absent(rest,at),V.distinct(rest),distinct),
        fresh => more => gain_step(Nat.is_eq(at,slot),at,rest,t,slot,i,{==},free,fresh,found,
          inside => empty => gain(rest,t,slot,i,more,inside,empty)))

def impossible(T: Type, bad: A.Truth(False{})) -> T:
  match bad:

def silent(+move: I.Search, at: Nat, i: Nat, skip: {False{} == H.room(move) : Bool}) ->
  {0n == I.write(at,move,i) : Nat}:
  match move:
    case I.Hole{x}:
      bad : A.Truth(False{}) = %Equal.sym(Bool,False{},True{},skip) : A.Truth(_) Unit{}
      impossible({0n == I.write(at,I.Hole{x},i) : Nat},bad)
    case I.Hit{rep}: {==}
    case I.Full{}: {==}

def quiet(+xs: List<&2,Nat>, +t: I.Table, +move: I.Search, +i: Nat,
          skip: {False{} == H.room(move) : Bool}) ->
  {V.occupied(xs,t) == V.occupied(xs,I.More{t,move,i}) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      +skip = skip
      %no_write(I.entry(t,x),x,move,i,silent(move,x,i,skip)) :
        {V.occupied(x <> rest,t) == V.add(_,V.occupied(rest,I.More{t,move,i})) : Nat}
      %quiet(rest,t,move,i,skip) :
        {V.occupied(x <> rest,t) == V.add(I.entry(t,x),_) : Nat}
      {==}

def Valid(move: I.Search, xs: List<&2,Nat>, t: I.Table) -> Type:
  match move:
    case I.Hole{+at}: A.Truth(L.contains(xs,at)) & {0n == I.entry(t,at) : Nat}
    case _: Unit

def exact(+move: I.Search, +xs: List<&2,Nat>, +t: I.Table, +i: Nat,
          unique: A.Truth(V.distinct(xs)), valid: Valid(move,xs,t)) ->
  {updated(move,V.occupied(xs,t)) == V.occupied(xs,I.More{t,move,i}) : Nat}:
  match move:
    case I.Hit{rep}: quiet(xs,t,I.Hit{rep},i,{==})
    case I.Full{}: quiet(xs,t,I.Full{},i,{==})
    case I.Hole{+at}:
      (here,free) = valid
      gain(xs,t,at,i,unique,here,free)

def vacancy(+old: Nat, +at: Nat, +xs: List<&2,Nat>, +t: I.Table, +rest: I.Search,
            current: {old == I.entry(t,at) : Nat},
            here: A.Truth(L.contains(xs,at)), later: Valid(rest,xs,t)) ->
  Valid(H.vacant(old,at,rest),xs,t):
  match old:
    case 0n: (here,current)
    case 1n+n: later

def seek(+path: List<&2,Nat>, +xs: List<&2,Nat>, +t: I.Table, bounded: A.Truth(H.covered(path,xs))) ->
  Valid(H.seek(path,t),xs,t):
  match path:
    case Nil{}: Unit{}
    case +at <> +rest:
      V.use(L.contains(xs,at),H.covered(rest,xs),Valid(H.seek(at <> rest,t),xs,t),
        L.split(L.contains(xs,at),H.covered(rest,xs),bounded),
        here => later => vacancy(I.entry(t,at),at,xs,t,H.seek(rest,t),{==},here,seek(rest,xs,t,later)))

def prefer(+same: Bool, rep: Nat, +xs: List<&2,Nat>, +t: I.Table, +rest: I.Search,
           later: Valid(rest,xs,t)) -> Valid(I.prefer(same,rep,rest),xs,t):
  match same:
    case True{}: Unit{}
    case False{}: later

def inspect(+old: Nat, +at: Nat, +xs: List<&2,Nat>, +t: I.Table, +rest: I.Search,
            +c: I.Corpus, +w: List<&2,Nat>, current: {old == I.entry(t,at) : Nat},
            here: A.Truth(L.contains(xs,at)), later: Valid(rest,xs,t)) ->
  Valid(I.inspect(old,at,c,w,rest),xs,t):
  match old:
    case 0n: (here,current)
    case 1n+ +rep: prefer(Q.equal(w,I.word(c,rep)),rep,xs,t,rest,later)

def find(+path: List<&2,Nat>, +xs: List<&2,Nat>, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>,
         bounded: A.Truth(H.covered(path,xs))) ->
  Valid(I.find(path,t,c,w),xs,t):
  match path:
    case Nil{}: Unit{}
    case +at <> +rest:
      V.use(L.contains(xs,at),H.covered(rest,xs),Valid(I.find(at <> rest,t,c,w),xs,t),
        L.split(L.contains(xs,at),H.covered(rest,xs),bounded),
        here => later => inspect(I.entry(t,at),at,xs,t,I.find(rest,t,c,w),c,w,{==},here,
          find(rest,xs,t,c,w,later)))

def occupied(+move: I.Search, +n: Nat, ok: A.Truth(H.room(move))) ->
  {1n+n == updated(move,n) : Nat}:
  match move:
    case I.Hole{x}: {==}
    case I.Full{}: match ok:
    case I.Hit{rep}: match ok:

def rebuilt(+ids: List<&2,Nat>, +k: Nat, +c: I.Corpus, ready: A.Truth(H.ready(ids,U.plan(k),c))) ->
  {S.count(ids) == D.used(k,H.rebuild(ids,U.plan(k),c)) : Nat}:
  match ids:
    case Nil{}:
      Equal.sym(Nat,D.used(k,I.Blank{}),0n,V.empty(H.buckets(Z.weight(k))))
    case +i <> +rest:
      +p = U.plan(k)
      +t = H.rebuild(rest,p,c)
      +move = H.place(p,t,c,i)
      +size = Z.weight(k)
      +ok = H.ready(rest,p,c)
      V.use(H.room(move),ok,{1n+S.count(rest) == D.used(k,I.More{t,move,i}) : Nat},
        L.split(H.room(move),ok,I.tail_span(H.fresh(rest,c,I.word(c,i)),Bool.and(H.room(move),ok),ready)),
        room => later =>
          %exact(move,H.buckets(size),t,i,U.once(size),
            seek(I.path(p,I.word(c,i)),H.buckets(size),t,H.masked_path(size,Z.mask(k),I.word(c,i)))) :
            {1n+S.count(rest) == _ : Nat}
          %occupied(move,D.used(k,t),room) : {1n+S.count(rest) == _ : Nat}
          %rebuilt(rest,k,c,later) : {1n+S.count(rest) == 1n+_ : Nat}
          {==})

def level(grow: Bool, k: Nat) -> Nat:
  match grow:
    case False{}: k
    case True{}: 1n+k

def preserved(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus,
              capacity: Z.Below(k,62n), names: A.Truth(U.separate(H.moves(Z.weight(k),t),c))) ->
  {D.used(k,t) == D.used(level(grow,k),D.table(grow,k,t,c)) : Nat}:
  match grow:
    case False{}: {==}
    case True{}:
      +n = Z.weight(k)
      %rebuilt(H.moves(n,t),1n+k,c,Pair.fst(
        A.Truth(H.ready(H.moves(n,t),U.plan(1n+k),c)),
        U.EmptySlot(Z.weight(1n+k),H.rebuild(H.moves(n,t),U.plan(1n+k),c)),
        U.growth(n,t,1n+k,c,capacity,D.doubled(k),names))) :
        {D.used(k,t) == _ : Nat}
      Equal.sym(Nat,S.count(H.moves(n,t)),D.used(k,t),scanned(H.buckets(n),t))

def next(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, n: Nat) -> Nat:
  updated(I.lookup(D.plan(grow,k),D.table(grow,k,t,c),c,I.word(c,i)),n)

def step(+k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat) ->
  {updated(I.lookup(U.plan(k),t,c,I.word(c,i)),D.used(k,t)) == D.used(k,I.add(U.plan(k),t,c,i)) : Nat}:
  +n = Z.weight(k)
  +w = I.word(c,i)
  exact(I.lookup(U.plan(k),t,c,w),H.buckets(n),t,i,U.once(n),
    find(I.path(U.plan(k),w),H.buckets(n),t,c,w,H.masked_path(n,Z.mask(k),w)))

def after(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat) ->
  {next(grow,k,t,c,i,D.used(level(grow,k),D.table(grow,k,t,c))) ==
   D.used(level(grow,k),I.add(D.plan(grow,k),D.table(grow,k,t,c),c,i)) : Nat}:
  match grow:
    case False{}: step(k,t,c,i)
    case True{}: step(1n+k,D.table(True{},k,t,c),c,i)

law counter:
  for +grow: Bool
  for +k: Nat
  for +t: I.Table
  for +c: I.Corpus
  for +i: Nat
  for +n: Nat
  for stored: {n == D.used(k,t) : Nat}
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),c))
  {next(grow,k,t,c,i,n) == D.used(level(grow,k),I.add(D.plan(grow,k),D.table(grow,k,t,c),c,i)) : Nat}

def counter(grow,k,t,c,i,n,stored,capacity,names):
  +grow = grow
  +k = k
  +t = t
  +c = c
  +i = i
  +n = n
  %after(grow,k,t,c,i) : {next(grow,k,t,c,i,n) == _ : Nat}
  %preserved(grow,k,t,c,capacity,names) : {next(grow,k,t,c,i,n) == next(grow,k,t,c,i,_) : Nat}
  %stored : {next(grow,k,t,c,i,n) == next(grow,k,t,c,i,_) : Nat}
  {==}

# The first probe of a blank power-of-two table always writes.
law start:
  for +k: Nat
  for +c: I.Corpus
  for +i: Nat
  {1n == D.used(k,I.add(U.plan(k),I.Blank{},c,i)) : Nat}

def start(k,c,i):
  +k = k
  +c = c
  +i = i
  %step(k,I.Blank{},c,i) : {1n == _ : Nat}
  %Equal.sym(Nat,D.used(k,I.Blank{}),0n,V.empty(H.buckets(Z.weight(k)))) : {1n == 1n+_ : Nat}
  {==}
