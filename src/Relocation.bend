import Base
import ./Sequence.bend as Q
import ./Bits.bend as B
import ./Bounds.bend as A
import ./BucketIndex.bend as D
import ./Complement.bend as C
import ./Intern.bend as I
import ./Links.bend as L
import ./ProbeStep.bend as P
import ./Rehash.bend as H
import ./Residue.bend as N
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Vacancy.bend as V

# Count the entire new table once, independently of any spelling.
def unequal(+x: Nat, +y: Nat, smaller: Z.Below(x,y)) -> A.Truth(Bool.not(Nat.is_eq(y,x))):
  match x y:
    case 0n 0n:
      match smaller:
    case 0n 1n+n: Unit{}
    case 1n+i 0n:
      match smaller:
    case 1n+i 1n+j: unequal(i,j,smaller)

def absent(+n: Nat, +at: Nat, later: Z.Below(n,1n+at)) -> A.Truth(V.absent(H.buckets(n),at)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +at = at
      L.twice(Z.Below(k,at),A.Truth(V.absent(H.buckets(1n+k),at)),C.twice(k,at,later),p => q =>
        H.together(Bool.not(Nat.is_eq(at,k)),V.absent(H.buckets(k),at),
          unequal(k,at,p),absent(k,at,A.weaken(k,at,q))))

def self(+n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n: Unit{}
    case 1n+m: self(m)

def once(+n: Nat) -> A.Truth(V.distinct(H.buckets(n))):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      H.together(V.absent(H.buckets(k),k),V.distinct(H.buckets(k)),absent(k,k,self(k)),once(k))

def EmptySlot(+n: Nat, +t: I.Table) -> Type:
  &at:Nat -> Z.Below(at,n) & {I.entry(t,at) == 0n : Nat}

def lift(+n: Nat, +t: I.Table, free: EmptySlot(n,t)) -> EmptySlot(1n+n,t):
  (+i,ok,eq) = free
  (i,A.weaken(i,n,ok),eq)

def inspect(+old: Nat, +n: Nat, +t: I.Table, eq: {I.entry(t,n) == old : Nat},
            enough: Z.Below(V.add(old,V.occupied(H.buckets(n),t)),1n+n),
            later: Z.Below(V.occupied(H.buckets(n),t),n) -> EmptySlot(n,t)) ->
  EmptySlot(1n+n,t):
  match old:
    case 0n: (n,self(n),eq)
    case 1n+i: lift(n,t,later(enough))

def find(+n: Nat, +t: I.Table, enough: Z.Below(V.occupied(H.buckets(n),t),n)) -> EmptySlot(n,t):
  match n:
    case 0n:
      match enough:
    case 1n+ +k:
      +t = t
      inspect(I.entry(t,k),k,t,{==},enough,p => find(k,t,p))

def empty(+ids: List<&2,Nat>, +n: Nat, +plan: I.Plan, +c: I.Corpus, small: Z.Below(S.count(ids),n)) ->
  EmptySlot(n,H.rebuild(ids,plan,c)):
  find(n,H.rebuild(ids,plan,c),V.under(V.occupied(H.buckets(n),H.rebuild(ids,plan,c)),S.count(ids),n,
    V.bound(ids,plan,c,H.buckets(n),once(n)),small))

# A full circuit reaches the chosen empty slot, unless an earlier
# vacancy terminates the search. Use the actual 64-bit masked step.
def earlier(+old: Nat, at: Nat, +rest: I.Search, ok: A.Truth(H.room(rest))) ->
  A.Truth(H.room(H.vacant(old,at,rest))):
  match old:
    case 0n: Unit{}
    case 1n+n: ok

def circuit(+fuel: Nat, +d: Nat, +k: Nat, +t: I.Table, +i: Nat, +h: Nat,
            capacity: Z.Below(k,63n), budget: Z.Below(d,fuel),
            moves: F.Reach(d,Z.mask(k),i,h), free: {I.entry(t,h) == 0n : Nat}) ->
  A.Truth(H.room(H.seek(I.orbit(fuel,i,Z.mask(k)),t))):
  match fuel d:
    case 0n _:
      Empty.absurd(A.Truth(H.room(H.seek(Nil{},t))),B.impossible(d,budget))
    case 1n+ +n 0n:
      (inside,last) = moves
      +k = k
      +i = i
      +t = t
      +tail = H.seek(I.orbit(n,B.masked(64n,1n+i,Z.mask(k)),Z.mask(k)),t)
      %Equal.sym(Nat,i,h,last) : A.Truth(H.room(H.vacant(I.entry(t,_),i,tail)))
      %Equal.sym(Nat,I.entry(t,h),0n,free) : A.Truth(H.room(H.vacant(_,i,tail)))
      Unit{}
    case 1n+ +n 1n+ +j:
      (inside,path) = moves
      +k = k
      +i = i
      +t = t
      +m = Z.mask(k)
      L.twice(Z.Below(k,63n),A.Truth(H.room(H.seek(I.orbit(1n+n,i,m),t))),
        C.twice(k,63n,capacity),p => q =>
        earlier(I.entry(t,i),i,H.seek(I.orbit(n,B.masked(64n,1n+i,m),m),t),
          %Equal.sym(Nat,B.masked(64n,1n+i,m),N.tick(m,i),
            P.masked(k,64n,i,inside,F.gap(k,64n,A.weaken(k,64n,A.weaken(k,63n,p))))) :
            A.Truth(H.room(H.seek(I.orbit(n,_,m),t)))
          circuit(n,j,k,t,N.tick(m,i),h,q,budget,path,free)))

def reach(+k: Nat, +t: I.Table, +i: Nat, +h: Nat, capacity: Z.Below(k,63n),
          route: F.Route(Z.mask(k),i,h), free: {I.entry(t,h) == 0n : Nat}) ->
  A.Truth(H.room(H.seek(I.orbit(Z.weight(k),i,Z.mask(k)),t))):
  (+d,limit,path) = route
  circuit(Z.weight(k),d,k,t,i,h,capacity,limit,path,free)

def plan(+k: Nat) -> I.Plan:
  I.Masked{Z.weight(k),Z.mask(k)}

def place(+k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, capacity: Z.Below(k,63n),
          hole: EmptySlot(Z.weight(k),t)) ->
  A.Truth(H.room(H.place(plan(k),t,c,i))):
  (+h,inside,free) = hole
  +hash = I.digest(I.word(c,i))
  +m = Z.mask(k)
  +start = B.masked(64n,hash,m)
  reach(k,t,start,h,capacity,F.circuit(m,start,h,D.at_most(64n,hash,m),inside),free)

def separate(ids: List<&2,Nat>, +c: I.Corpus) -> Bool:
  match ids:
    case Nil{}: True{}
    case i <> +rest: Bool.and(H.fresh(rest,c,I.word(c,i)),separate(rest,c))

law relocate:
  for +ids: List<&2,Nat>
  for +k: Nat
  for +c: I.Corpus
  for capacity: Z.Below(k,63n)
  for size: Z.Below(S.count(ids),1n+Z.weight(k))
  for names: A.Truth(separate(ids,c))
  A.Truth(H.ready(ids,plan(k),c))

def relocate(ids,k,c,capacity,size,names):
  match ids:
    case Nil{}: Unit{}
    case +i <> +rest:
      +k = k
      +c = c
      +p = plan(k)
      +t = H.rebuild(rest,p,c)
      +n = Z.weight(k)
      +different = H.fresh(rest,c,I.word(c,i))
      +later = separate(rest,c)
      +ok = H.ready(i <> rest,p,c)
      +room = H.room(H.place(p,t,c,i))
      V.use(different,later,A.Truth(ok),L.split(different,later,names),now => tail =>
        L.twice(Z.Below(k,63n),A.Truth(ok),C.twice(k,63n,capacity),a => b =>
        L.twice(Z.Below(S.count(rest),n),A.Truth(ok),C.twice(S.count(rest),n,size),x => y =>
          H.together(different,Bool.and(room,H.ready(rest,p,c)),now,
            H.together(room,H.ready(rest,p,c),place(k,t,c,i,a,empty(rest,n,p,c,x)),
              relocate(rest,k,c,b,A.weaken(S.count(rest),n,y),tail))))))

def pushed(+old: Nat, +ids: List<&2,Nat>, +n: Nat, before: Z.Below(S.count(ids),1n+n)) ->
  Z.Below(S.count(H.push(old,ids)),2n+n):
  match old:
    case 0n: A.weaken(S.count(ids),1n+n,before)
    case 1n+i: before

def collected(+n: Nat, +t: I.Table) -> Z.Below(S.count(H.moves(n,t)),1n+n):
  match n:
    case 0n: Unit{}
    case 1n+ +m:
      +t = t
      pushed(I.entry(t,m),H.moves(m,t),m,collected(m,t))

# Even if every old slot was occupied, a strictly larger table
# accommodates the scan and has space for the pending insertion.
law growth:
  for +n: Nat
  for +t: I.Table
  for +k: Nat
  for +c: I.Corpus
  for capacity: Z.Below(k,63n)
  for larger: Z.Below(n,Z.weight(k))
  for names: A.Truth(separate(H.moves(n,t),c))
  A.Truth(H.ready(H.moves(n,t),plan(k),c)) &
    EmptySlot(Z.weight(k),H.rebuild(H.moves(n,t),plan(k),c))

def growth(n,t,k,c,capacity,larger,names):
  +n = n
  +t = t
  +k = k
  +c = c
  +ids = H.moves(n,t)
  +size = Z.weight(k)
  L.twice(Z.Below(S.count(ids),size),
    A.Truth(H.ready(ids,plan(k),c)) & EmptySlot(size,H.rebuild(ids,plan(k),c)),
    C.twice(S.count(ids),size,V.under(S.count(ids),n,size,collected(n,t),larger)),x => y =>
      (relocate(ids,k,c,capacity,A.weaken(S.count(ids),size,x),names),empty(ids,size,plan(k),c,y)))

# The pending identifier either reuses a spelling already encountered
# or claims the first empty slot. Full has no valid one-based ID.
def assigned(r: I.Search, i: Nat) -> Nat:
  match r:
    case I.Hit{rep}: 1n+rep
    case I.Hole{at}: 1n+i
    case I.Full{}: 0n

def Success(+r: I.Search, +i: Nat) -> Type:
  I.Issued(r,i,assigned(r,i))

def hit(+same: Bool, +rep: Nat, +r: I.Search, +i: Nat, rest: Success(r,i)) ->
  Success(I.prefer(same,rep,r),i):
  match same:
    case True{}:
      %Equal.sym(Bool,Nat.is_eq(1n+rep,1n+rep),True{},Q.reflexive(1n+rep)) : A.Truth(_) Unit{}
    case False{}: rest

def inspect_key(+old: Nat, +at: Nat, +c: I.Corpus, +w: List<&2,Nat>, +i: Nat,
                +seek: I.Search, +find: I.Search, ok: A.Truth(H.room(H.vacant(old,at,seek))),
                later: A.Truth(H.room(seek)) -> Success(find,i)) ->
  Success(I.inspect(old,at,c,w,find),i):
  match old:
    case 0n:
      %Equal.sym(Bool,Nat.is_eq(1n+i,1n+i),True{},Q.reflexive(1n+i)) : A.Truth(_) Unit{}
    case 1n+ +rep:
      hit(Q.equal(w,I.word(c,rep)),rep,find,i,later(ok))

def issue(+path: List<&2,Nat>, +t: I.Table, +c: I.Corpus, +w: List<&2,Nat>, +i: Nat,
          ok: A.Truth(H.room(H.seek(path,t)))) -> Success(I.find(path,t,c,w),i):
  match path:
    case Nil{}:
      match ok:
    case +at <> +rest:
      +t = t
      +c = c
      +w = w
      +i = i
      inspect_key(I.entry(t,at),at,c,w,i,H.seek(rest,t),I.find(rest,t,c,w),ok,
        p => issue(rest,t,c,w,i,p))

def result(+ids: List<&2,Nat>, +k: Nat, +c: I.Corpus, +i: Nat) -> I.Search:
  I.lookup(plan(k),H.rebuild(ids,plan(k),c),c,I.word(c,i))

def both(+ids: List<&2,Nat>, +k: Nat, +c: I.Corpus, +i: Nat, capacity: Z.Below(k,63n),
         moved: A.Truth(H.ready(ids,plan(k),c)) & EmptySlot(Z.weight(k),H.rebuild(ids,plan(k),c))) ->
  A.Truth(H.ready(ids,plan(k),c)) & Success(result(ids,k,c,i),i):
  (ready,hole) = moved
  +t = H.rebuild(ids,plan(k),c)
  +w = I.word(c,i)
  (ready,issue(I.path(plan(k),w),t,c,w,i,place(k,t,c,i,capacity,hole)))

law pending:
  for +n: Nat
  for +t: I.Table
  for +k: Nat
  for +c: I.Corpus
  for +i: Nat
  for capacity: Z.Below(k,63n)
  for larger: Z.Below(n,Z.weight(k))
  for names: A.Truth(separate(H.moves(n,t),c))
  A.Truth(H.ready(H.moves(n,t),plan(k),c)) & Success(result(H.moves(n,t),k,c,i),i)

def pending(n,t,k,c,i,capacity,larger,names):
  +n = n
  +t = t
  +k = k
  +c = c
  +i = i
  +ids = H.moves(n,t)
  L.twice(Z.Below(k,63n),A.Truth(H.ready(ids,plan(k),c)) & Success(result(ids,k,c,i),i),
    C.twice(k,63n,capacity),a => b => both(ids,k,c,i,a,growth(n,t,k,c,b,larger,names)))
