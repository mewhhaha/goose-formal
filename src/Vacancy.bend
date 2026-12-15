import Base
import ./Links.bend as L
import ./Sequence.bend as Q
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Intern.bend as I
import ./Rehash.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z

# An arbitrary probe order works if each possible write touches at
# most one position along it. Ignore entries that are already occupied
# when charging a write, so even a failed attempt costs at most one.
def add(old: Nat, n: Nat) -> Nat:
  match old:
    case 0n: n
    case 1n+i: 1n+n

def occupied(xs: List<&2,Nat>, +t: I.Table) -> Nat:
  match xs:
    case Nil{}: 0n
    case at <> rest: add(I.entry(t,at),occupied(rest,t))

def reserve(b: Bool, n: Nat) -> Nat:
  match b:
    case False{}: n
    case True{}: 1n+n

def allowed(w: Nat, b: Bool) -> Type:
  match w b:
    case 0n _: Unit
    case 1n+i True{}: Unit
    case 1n+i False{}: Empty

def left(w: Nat, b: Bool) -> Bool:
  match w:
    case 0n: b
    case 1n+i: False{}

def Budget(xs: List<&2,Nat>, +move: I.Search, +id: Nat, +b: Bool) -> Type:
  match xs:
    case Nil{}: Unit
    case at <> rest:
      +w = I.write(at,move,id)
      allowed(w,b) & Budget(rest,move,id,left(w,b))

def absent(xs: List<&2,Nat>, +slot: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case at <> rest: Bool.and(Bool.not(Nat.is_eq(slot,at)),absent(rest,slot))

def distinct(xs: List<&2,Nat>) -> Bool:
  match xs:
    case Nil{}: True{}
    case at <> +rest: Bool.and(absent(rest,at),distinct(rest))

def next(+w: Nat, +rest: List<&2,Nat>, +slot: Nat, +id: Nat, +b: Bool) -> Type:
  allowed(w,b) & Budget(rest,I.Hole{slot},id,left(w,b))

def missed(+eq: Bool, +rest: List<&2,Nat>, +slot: Nat, +id: Nat, p: A.Truth(Bool.not(eq)),
           later: Budget(rest,I.Hole{slot},id,False{})) ->
  next(Bool.pick(Nat,eq,1n+id,0n),rest,slot,id,False{}):
  match eq:
    case True{}:
      match p:
    case False{}:
      (Unit{},later)

def use(+a: Bool, +b: Bool, -R: Type, pair: A.Truth(a) & A.Truth(b),
        body: A.Truth(a) -> A.Truth(b) -> R) -> R:
  (now,later) = pair
  body(now,later)

def none(+xs: List<&2,Nat>, +slot: Nat, +id: Nat, ok: A.Truth(absent(xs,slot))) ->
  Budget(xs,I.Hole{slot},id,False{}):
  match xs:
    case Nil{}: Unit{}
    case +at <> +rest:
      +slot = slot
      +id = id
      +eq = Nat.is_eq(slot,at)
      use(Bool.not(eq),absent(rest,slot),Budget(at <> rest,I.Hole{slot},id,False{}),
        L.split(Bool.not(eq),absent(rest,slot),ok),
        now => later => missed(eq,rest,slot,id,now,none(rest,slot,id,later)))

def head(+eq: Bool, +at: Nat, +rest: List<&2,Nat>, +slot: Nat, +id: Nat,
         same: {Nat.is_eq(slot,at) == eq : Bool}, fresh: A.Truth(absent(rest,at)),
         later: Budget(rest,I.Hole{slot},id,True{})) ->
  next(Bool.pick(Nat,eq,1n+id,0n),rest,slot,id,True{}):
  match eq:
    case True{}:
      valid : A.Truth(Nat.is_eq(slot,at)) = %Equal.sym(Bool,Nat.is_eq(slot,at),True{},same) : A.Truth(_) Unit{}
      (Unit{},none(rest,slot,id,%Equal.sym(Nat,slot,at,Q.identical(slot,at,valid)) : A.Truth(absent(rest,_)) fresh))
    case False{}:
      (Unit{},later)

def unique(+xs: List<&2,Nat>, +move: I.Search, +id: Nat, ok: A.Truth(distinct(xs))) ->
  Budget(xs,move,id,True{}):
  match xs move:
    case Nil{} _: Unit{}
    case +at <> +rest I.Hole{+slot}:
      +id = id
      use(absent(rest,at),distinct(rest),Budget(at <> rest,I.Hole{slot},id,True{}),
        L.split(absent(rest,at),distinct(rest),ok),
        now => later => head(Nat.is_eq(slot,at),at,rest,slot,id,{==},now,unique(rest,I.Hole{slot},id,later)))
    case +at <> +rest I.Full{}:
      later = Pair.snd(A.Truth(absent(rest,at)),A.Truth(distinct(rest)),L.split(absent(rest,at),distinct(rest),ok))
      (Unit{},unique(rest,I.Full{},id,later))
    case +at <> +rest I.Hit{rep}:
      later = Pair.snd(A.Truth(absent(rest,at)),A.Truth(distinct(rest)),L.split(absent(rest,at),distinct(rest),ok))
      (Unit{},unique(rest,I.Hit{rep},id,later))

def pushed(old: Nat, w: Nat) -> Nat:
  match old:
    case 0n: w
    case 1n+n: 1n+n

def update(+old: Nat, +at: Nat, +move: I.Search, +id: Nat) ->
  {pushed(old,I.write(at,move,id)) == I.fill(old,at,move,id) : Nat}:
  match old:
    case 0n: {==}
    case 1n+n: {==}

def step(+old: Nat, +w: Nat, +b: Bool, +after: Nat, +before: Nat,
         ok: allowed(w,b), rest: Z.Below(after,1n+reserve(left(w,b),before))) ->
  Z.Below(add(pushed(old,w),after),1n+reserve(b,add(old,before))):
  match old w b:
    case 0n 0n _: rest
    case 0n 1n+i True{}: rest
    case 0n 1n+i False{}:
      match ok:
    case 1n+k 0n True{}: rest
    case 1n+k 0n False{}: rest
    case 1n+k 1n+i True{}: A.weaken(after,1n+before,rest)
    case 1n+k 1n+i False{}:
      match ok:

def charge(+xs: List<&2,Nat>, +t: I.Table, +move: I.Search, +id: Nat, +b: Bool,
           ok: Budget(xs,move,id,b)) ->
  Z.Below(occupied(xs,I.More{t,move,id}),1n+reserve(b,occupied(xs,t))):
  match xs:
    case Nil{}: Unit{}
    case +at <> +rest:
      (now,later) = ok
      +move = move
      +id = id
      +t = t
      +b = b
      +w = I.write(at,move,id)
      %update(I.entry(t,at),at,move,id) :
        Z.Below(add(_,occupied(rest,I.More{t,move,id})),1n+reserve(b,occupied(at <> rest,t)))
      step(I.entry(t,at),w,b,occupied(rest,I.More{t,move,id}),occupied(rest,t),now,
        charge(rest,t,move,id,left(w,b),later))

def under(a: Nat, b: Nat, c: Nat, ab: Z.Below(a,1n+b), bc: Z.Below(b,c)) -> Z.Below(a,c):
  match a b c:
    case 0n 0n 0n:
      match bc:
    case 0n 1n+j 0n:
      match bc:
    case 0n _ 1n+k: Unit{}
    case 1n+i 0n _:
      Empty.absurd(Z.Below(1n+i,c),B.impossible(i,ab))
    case 1n+i 1n+j 0n:
      match bc:
    case 1n+i 1n+j 1n+k: under(i,j,k,ab,bc)

def empty(xs: List<&2,Nat>) -> {occupied(xs,I.Blank{}) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case at <> rest: empty(rest)

# Rebuilding a table from n IDs can occupy at most n distinct probes.
def bound(+ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus, +xs: List<&2,Nat>, ok: A.Truth(distinct(xs))) ->
  Z.Below(occupied(xs,H.rebuild(ids,plan,c)),1n+S.count(ids)):
  match ids:
    case Nil{}:
      %Equal.sym(Nat,occupied(xs,I.Blank{}),0n,empty(xs)) : Z.Below(_,1n)
      Unit{}
    case +i <> +rest:
      +plan = plan
      +c = c
      +xs = xs
      +t = H.rebuild(rest,plan,c)
      +move = H.place(plan,t,c,i)
      use(distinct(xs),distinct(xs),Z.Below(occupied(xs,I.More{t,move,i}),2n+S.count(rest)),
        L.duplicate(distinct(xs),ok),now => later =>
      under(occupied(xs,I.More{t,move,i}),1n+occupied(xs,t),2n+S.count(rest),
        charge(xs,t,move,i,True{},unique(xs,move,i,now)),bound(rest,plan,c,xs,later)))

def visit(+old: Nat, at: Nat, +used: Nat, +size: Nat, +result: I.Search,
          enough: Z.Below(add(old,used),1n+size),
          later: Z.Below(used,size) -> A.Truth(H.room(result))) ->
  A.Truth(H.room(H.vacant(old,at,result))):
  match old:
    case 0n: Unit{}
    case 1n+n: later(enough)

def vacant(+xs: List<&2,Nat>, +t: I.Table, enough: Z.Below(occupied(xs,t),S.count(xs))) ->
  A.Truth(H.room(H.seek(xs,t))):
  match xs:
    case Nil{}:
      match enough:
    case +at <> +rest:
      +t = t
      visit(I.entry(t,at),at,occupied(rest,t),S.count(rest),H.seek(rest,t),enough,
        p => vacant(rest,t,p))

law space:
  for +xs: List<&2,Nat>
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for +c: I.Corpus
  for order: A.Truth(distinct(xs))
  for enough: Z.Below(S.count(ids),S.count(xs))
  A.Truth(H.room(H.seek(xs,H.rebuild(ids,plan,c))))

def space(xs,ids,plan,c,order,enough):
  +xs = xs
  +ids = ids
  +plan = plan
  +c = c
  +t = H.rebuild(ids,plan,c)
  vacant(xs,t,under(occupied(xs,t),S.count(ids),S.count(xs),bound(ids,plan,c,xs,order),enough))

# These premises refer only to the list of representatives, spellings
# and proposed paths. They never inspect a partially rebuilt table.
def Capacity(+ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus) -> Type:
  match ids:
    case Nil{}: Unit
    case +i <> +rest:
      +xs = I.path(plan,I.word(c,i))
      A.Truth(H.fresh(rest,c,I.word(c,i))) &
        (A.Truth(distinct(xs)) & (Z.Below(S.count(rest),S.count(xs)) & Capacity(rest,plan,c)))

law prepared:
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for +c: I.Corpus
  for ok: Capacity(ids,plan,c)
  A.Truth(H.ready(ids,plan,c))

def prepared(ids,plan,c,ok):
  match ids:
    case Nil{}: Unit{}
    case +i <> +rest:
      (fresh,(order,(enough,later))) = ok
      +plan = plan
      +c = c
      +xs = I.path(plan,I.word(c,i))
      +room = H.room(H.seek(xs,H.rebuild(rest,plan,c)))
      +ready = H.ready(rest,plan,c)
      H.together(H.fresh(rest,c,I.word(c,i)),Bool.and(room,ready),fresh,
        H.together(room,ready,space(xs,rest,plan,c,order,enough),prepared(rest,plan,c,later)))

# A wraparound collision with two distinct representatives can be
# certified before relocation. Repeating the same slot cannot.
law collision:
  A.Truth(H.ready([0n,1n],I.Common{[3n,0n]},H.sample())) &
  {distinct([3n,3n]) == False{} : Bool}

def collision():
  (prepared([0n,1n],I.Common{[3n,0n]},H.sample(),
    (Unit{},(Unit{},(Unit{},(Unit{},(Unit{},(Unit{},Unit{}))))))),{==})
