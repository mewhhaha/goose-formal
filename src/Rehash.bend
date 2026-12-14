import Base
import ./Bits.bend as B
import ./BucketIndex.bend as D
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Intern.bend as I
import ./Links.bend as L
import ./Names.bend as N
import ./Sequence.bend as Q

# intern_ident evacuates one representative per spelling. The resize
# loop sees only occupied/vacant and never compares the stored bytes.
def vacant(old: Nat, slot: Nat, rest: I.Search) -> I.Search:
  match old:
    case 0n:
      I.Hole{slot}
    case 1n+n:
      rest

def seek(path: List<&2,Nat>, +t: I.Table) -> I.Search:
  match path:
    case Nil{}:
      I.Full{}
    case +slot <> more:
      vacant(I.entry(t,slot),slot,seek(more,t))

def place(plan: I.Plan, t: I.Table, c: I.Corpus, i: Nat) -> I.Search:
  seek(I.path(plan,I.word(c,i)),t)

# Token IDs are zero based, in reverse order of relocation. As in the
# compiler, a successful write stores the representative plus one.
def rebuild(ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus) -> I.Table:
  match ids:
    case Nil{}:
      I.Blank{}
    case +i <> rest:
      +t = rebuild(rest,plan,c)
      I.More{t,place(plan,t,c,i),i}

def fresh(ids: List<&2,Nat>, +c: I.Corpus, +w: List<&2,Nat>) -> Bool:
  match ids:
    case Nil{}:
      True{}
    case i <> rest:
      Bool.and(Bool.not(Q.equal(w,I.word(c,i))),fresh(rest,c,w))

def different(old: Nat, c: I.Corpus, w: List<&2,Nat>) -> Bool:
  match old:
    case 0n:
      True{}
    case 1n+rep:
      Bool.not(Q.equal(w,I.word(c,rep)))

def written(+yes: Bool, +c: I.Corpus, +w: List<&2,Nat>, +i: Nat,
            p: A.Truth(Bool.not(Q.equal(w,I.word(c,i))))) ->
  A.Truth(different(Bool.pick(Nat,yes,1n+i,0n),c,w)):
  match yes:
    case False{}:
      Unit{}
    case True{}:
      p

def retain(+old: Nat, +at: Nat, +move: I.Search, +i: Nat, +c: I.Corpus, +w: List<&2,Nat>,
           before: A.Truth(different(old,c,w)), next: A.Truth(Bool.not(Q.equal(w,I.word(c,i))))) ->
  A.Truth(different(I.fill(old,at,move,i),c,w)):
  match old:
    case 0n:
      match move:
        case I.Hole{slot}:
          written(Nat.is_eq(slot,at),c,w,i,next)
        case I.Full{}:
          Unit{}
        case I.Hit{rep}:
          Unit{}
    case 1n+n:
      before

def newly(+at: Nat, +t: I.Table, +plan: I.Plan, +c: I.Corpus, +i: Nat, +w: List<&2,Nat>, +ok: Bool,
          recur: A.Truth(ok) -> A.Truth(different(I.entry(t,at),c,w)),
          pair: A.Truth(Bool.not(Q.equal(w,I.word(c,i)))) & A.Truth(ok)) ->
  A.Truth(different(I.entry(I.More{t,place(plan,t,c,i),i},at),c,w)):
  (next,before) = pair
  retain(I.entry(t,at),at,place(plan,t,c,i),i,c,w,recur(before),next)

def absent(ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus, +w: List<&2,Nat>, +at: Nat,
           p: A.Truth(fresh(ids,c,w))) ->
  A.Truth(different(I.entry(rebuild(ids,plan,c),at),c,w)):
  match ids:
    case Nil{}:
      Unit{}
    case +i <> +rest:
      newly(at,rebuild(rest,plan,c),plan,c,i,w,fresh(rest,c,w),
        q => absent(rest,plan,c,w,at,q),L.split(Bool.not(Q.equal(w,I.word(c,i))),fresh(rest,c,w),p))

def miss(+same: Bool, +rep: Nat, +x: I.Search, +y: I.Search,
         p: A.Truth(Bool.not(same)), q: {x == y : I.Search}) ->
  {x == I.prefer(same,rep,y) : I.Search}:
  match same:
    case True{}:
      match p:
    case False{}:
      q

def pass(+old: Nat, +at: Nat, +x: I.Search, +y: I.Search, +c: I.Corpus, +w: List<&2,Nat>,
         p: A.Truth(different(old,c,w)), q: {x == y : I.Search}) ->
  {vacant(old,at,x) == I.inspect(old,at,c,w,y) : I.Search}:
  match old:
    case 0n:
      {==}
    case 1n+ +rep:
      miss(Q.equal(w,I.word(c,rep)),rep,x,y,p,q)

def across(+at: Nat, +more: List<&2,Nat>, +ids: List<&2,Nat>, +plan: I.Plan,
           +c: I.Corpus, +w: List<&2,Nat>,
           recur: A.Truth(fresh(ids,c,w)) ->
             {seek(more,rebuild(ids,plan,c)) == I.find(more,rebuild(ids,plan,c),c,w) : I.Search},
           pair: A.Truth(fresh(ids,c,w)) & A.Truth(fresh(ids,c,w))) ->
  {seek(at <> more,rebuild(ids,plan,c)) == I.find(at <> more,rebuild(ids,plan,c),c,w) : I.Search}:
  (here,rest) = pair
  +t = rebuild(ids,plan,c)
  pass(I.entry(t,at),at,seek(more,t),I.find(more,t,c,w),c,w,absent(ids,plan,c,w,at,here),recur(rest))

law relocation:
  for +path: List<&2,Nat>
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for +c: I.Corpus
  for +w: List<&2,Nat>
  for p: A.Truth(fresh(ids,c,w))
  {seek(path,rebuild(ids,plan,c)) == I.find(path,rebuild(ids,plan,c),c,w) : I.Search}

def relocation(path,ids,plan,c,w,p):
  match path:
    case Nil{}:
      {==}
    case +at <> +more:
      +ids = ids
      +plan = plan
      +c = c
      +w = w
      across(at,more,ids,plan,c,w,q => relocation(more,ids,plan,c,w,q),L.duplicate(fresh(ids,c,w),p))

def room(move: I.Search) -> Bool:
  match move:
    case I.Hole{slot}:
      True{}
    case _:
      False{}

# An executable precondition: distinct spellings and a reachable
# vacancy at each move. No assumption about the result of a lookup.
def ready(ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus) -> Bool:
  match ids:
    case Nil{}:
      True{}
    case +i <> +rest:
      Bool.and(fresh(rest,c,I.word(c,i)),
        Bool.and(room(place(plan,rebuild(rest,plan,c),c,i)),ready(rest,plan,c)))

def member(ids: List<&2,Nat>, +k: Nat) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case i <> rest:
      Bool.pick(Bool,Nat.is_eq(k,1n+i),True{},member(rest,k))

def issued(+move: I.Search, +i: Nat, p: A.Truth(room(move))) -> I.Issued(move,i,1n+i):
  match move:
    case I.Hole{slot}:
      %Equal.sym(Bool,Nat.is_eq(1n+i,1n+i),True{},Q.reflexive(1n+i)) : A.Truth(_)
      Unit{}
    case I.Full{}:
      match p:
    case I.Hit{rep}:
      match p:

def placed(+plan: I.Plan, +t: I.Table, +c: I.Corpus, +i: Nat, +move: I.Search,
           eq: {move == I.lookup(plan,t,c,I.word(c,i)) : I.Search}) ->
  A.Truth(room(move)) -> I.Index(plan,I.More{t,move,i},c,I.word(c,i),1n+i):
  %Equal.sym(I.Search,move,I.lookup(plan,t,c,I.word(c,i)),eq) :
    A.Truth(room(_)) -> I.Index(plan,I.More{t,_,i},c,I.word(c,i),1n+i)
  p => I.insert(I.path(plan,I.word(c,i)),t,c,i,1n+i,issued(I.lookup(plan,t,c,I.word(c,i)),i,p))

def choose(+same: Bool, +plan: I.Plan, +t: I.Table, +c: I.Corpus, +i: Nat, +k: Nat, +prior: Bool,
           eq: A.Truth(same) -> {k == 1n+i : Nat},
           head: I.Index(plan,I.More{t,place(plan,t,c,i),i},c,I.word(c,i),1n+i),
           tail: A.Truth(prior) -> I.Index(plan,t,c,I.spelling(c,k),k),
           found: A.Truth(Bool.pick(Bool,same,True{},prior))) ->
  I.Index(plan,I.More{t,place(plan,t,c,i),i},c,I.spelling(c,k),k):
  match same:
    case True{}:
      %Equal.sym(Nat,k,1n+i,eq(Unit{})) :
        I.Index(plan,I.More{t,place(plan,t,c,i),i},c,I.spelling(c,_),_)
      head
    case False{}:
      I.preserve(I.path(plan,I.spelling(c,k)),t,place(plan,t,c,i),i,c,I.spelling(c,k),k,tail(found))

def step(+plan: I.Plan, +t: I.Table, +c: I.Corpus, +i: Nat, +k: Nat, +prior: Bool, +ok: Bool,
         same: {place(plan,t,c,i) == I.lookup(plan,t,c,I.word(c,i)) : I.Search},
         before: A.Truth(ok) -> A.Truth(prior) -> I.Index(plan,t,c,I.spelling(c,k),k),
         found: A.Truth(Bool.pick(Bool,Nat.is_eq(k,1n+i),True{},prior)),
         pair: A.Truth(room(place(plan,t,c,i))) & A.Truth(ok)) ->
  I.Index(plan,I.More{t,place(plan,t,c,i),i},c,I.spelling(c,k),k):
  (hole,rest) = pair
  choose(Nat.is_eq(k,1n+i),plan,t,c,i,k,prior,p => Q.identical(k,1n+i,p),
    placed(plan,t,c,i,place(plan,t,c,i),same)(hole),before(rest),found)

def advance(+ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus, +i: Nat, +k: Nat,
            before: A.Truth(ready(ids,plan,c)) -> A.Truth(member(ids,k)) ->
              I.Index(plan,rebuild(ids,plan,c),c,I.spelling(c,k),k),
            found: A.Truth(member(i <> ids,k)),
            pair: A.Truth(fresh(ids,c,I.word(c,i))) &
              A.Truth(Bool.and(room(place(plan,rebuild(ids,plan,c),c,i)),ready(ids,plan,c)))) ->
  I.Index(plan,rebuild(i <> ids,plan,c),c,I.spelling(c,k),k):
  (distinct,rest) = pair
  +t = rebuild(ids,plan,c)
  step(plan,t,c,i,k,member(ids,k),ready(ids,plan,c),
    relocation(I.path(plan,I.word(c,i)),ids,plan,c,I.word(c,i),distinct),before,found,
    L.split(room(place(plan,t,c,i)),ready(ids,plan,c),rest))

law stable:
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for +c: I.Corpus
  for +k: Nat
  for ok: A.Truth(ready(ids,plan,c))
  for included: A.Truth(member(ids,k))
  I.Index(plan,rebuild(ids,plan,c),c,I.spelling(c,k),k)

def stable(ids,plan,c,k,ok,included):
  match ids:
    case Nil{}:
      match included:
    case +i <> +rest:
      +plan = plan
      +c = c
      +k = k
      advance(rest,plan,c,i,k,p => q => stable(rest,plan,c,k,p,q),included,
        L.split(fresh(rest,c,I.word(c,i)),Bool.and(room(place(plan,rebuild(rest,plan,c),c,i)),
          ready(rest,plan,c)),ok))

# A token may be a duplicate. Its original representative must have
# been copied and must still spell this token's bytes.
def Points(ids: List<&2,Nat>, +c: I.Corpus, w: List<&2,Nat>, +k: Nat) -> Type:
  A.Truth(member(ids,k)) & {w == I.spelling(c,k) : List<&2,Nat>}

def reference(ids: List<&2,Nat>, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  +c : I.Corpus = I.Source{data,rows}
  Points(ids,c,I.word(c,i),N.key(N.load(rows,i)))

def located(+ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus, +w: List<&2,Nat>, +k: Nat,
            ok: A.Truth(ready(ids,plan,c)), prior: Points(ids,c,w,k)) ->
  I.Index(plan,rebuild(ids,plan,c),c,w,k):
  (included,text) = prior
  %Equal.sym(List<&2,Nat>,w,I.spelling(c,k),text) : I.Index(plan,rebuild(ids,plan,c),c,_,k)
  stable(ids,plan,c,k,ok,included)

def keys(+ids: List<&2,Nat>, +plan: I.Plan, +c: I.Corpus, +w: List<&2,Nat>, +v: List<&2,Nat>,
         +x: Nat, +y: Nat, ok: A.Truth(ready(ids,plan,c)) & A.Truth(ready(ids,plan,c)),
         a: Points(ids,c,w,x), b: Points(ids,c,v,y)) ->
  {Nat.is_eq(x,y) == Q.equal(w,v) : Bool}:
  (p,q) = ok
  I.canonical(plan,rebuild(ids,plan,c),c,x,y,w,v,
    located(ids,plan,c,w,x,p,a),located(ids,plan,c,v,y,q,b))

def compare(+ids: List<&2,Nat>, +plan: I.Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +i: Nat, +j: Nat, ok: A.Truth(ready(ids,plan,I.Source{data,rows})),
            a: reference(ids,data,rows,i), b: reference(ids,data,rows,j)) ->
  {Nat.is_eq(N.key(N.load(rows,i)),N.key(N.load(rows,j))) == N.bytes(data,N.load(rows,i),N.load(rows,j)) : Bool}:
  +c : I.Corpus = I.Source{data,rows}
  keys(ids,plan,c,I.word(c,i),I.word(c,j),N.key(N.load(rows,i)),N.key(N.load(rows,j)),
    L.duplicate(ready(ids,plan,c),ok),a,b)

# Reinsert b, a in reverse bucket order after a collision. A duplicate
# representative for a, a missing slot and a repeated probe must fail.
def sample() -> I.Corpus:
  I.Source{[97n,98n,97n],I.sample(2n,1n)}

law collisions:
  {[ready([0n,1n],I.Common{[3n,0n]},sample()),ready([2n,0n],I.Common{[3n,0n]},sample()),
    ready([0n,1n],I.Common{[3n]},sample()),ready([0n,1n],I.Common{[3n,3n]},sample())] ==
    [True{},False{},False{},False{}] : List<&2,Bool>}

def collisions():
  {==}

# Connect the original insertion ledger to the new table. The order of
# the representatives can be unrelated to the order of the old log.
law retained:
  for +log: List<&2,Nat>
  for +prior: I.Plan
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for +c: I.Corpus
  for +i: Nat
  for +k: Nat
  for past: I.Assigned(log,prior,c,i,k)
  for ok: A.Truth(ready(ids,plan,c))
  for included: A.Truth(member(ids,k))
  I.Index(plan,rebuild(ids,plan,c),c,I.word(c,i),k)

def retained(log,prior,ids,plan,c,i,k,past,ok,included):
  +log = log
  +prior = prior
  +c = c
  +i = i
  +k = k
  +w = I.word(c,i)
  +r = I.lookup(prior,I.replay(log,prior,c),c,w)
  text = Pair.snd({k == I.key(r) : Nat},{w == I.spelling(c,k) : List<&2,Nat>},
    I.evidence(r,c,w,k,I.indexed(log,prior,c,i,k,past)))
  located(ids,plan,c,w,k,ok,(included,text))

# intern_ident scans slots from zero up, pushing only positive entries.
# rebuild processes the tail first, so record the scan in reverse order.
def buckets(n: Nat) -> List<&2,Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+ +i:
      i <> buckets(i)

def push(old: Nat, ids: List<&2,Nat>) -> List<&2,Nat>:
  match old:
    case 0n:
      ids
    case 1n+i:
      i <> ids

def collect(slots: List<&2,Nat>, +t: I.Table) -> List<&2,Nat>:
  match slots:
    case Nil{}:
      Nil{}
    case at <> rest:
      push(I.entry(t,at),collect(rest,t))

def saved(old: Nat, ids: List<&2,Nat>) -> Bool:
  match old:
    case 0n:
      True{}
    case 1n+i:
      member(ids,1n+i)

def copied(+old: Nat, +ids: List<&2,Nat>) -> A.Truth(saved(old,push(old,ids))):
  match old:
    case 0n:
      Unit{}
    case 1n+ +i:
      %Equal.sym(Bool,Nat.is_eq(1n+i,1n+i),True{},Q.reflexive(1n+i)) :
        A.Truth(Bool.pick(Bool,_,True{},member(ids,1n+i)))
      Unit{}

def keep_member(b: Bool, +prior: Bool, ok: A.Truth(prior)) ->
  A.Truth(Bool.pick(Bool,b,True{},prior)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      ok

def keep_saved(+old: Nat, at: Nat, +ids: List<&2,Nat>, ok: A.Truth(saved(old,ids))) ->
  A.Truth(saved(old,push(at,ids))):
  match old at:
    case 0n _:
      Unit{}
    case 1n+i 0n:
      ok
    case 1n+ +i 1n+j:
      keep_member(Nat.is_eq(1n+i,1n+j),member(ids,1n+i),ok)

def scan_step(+eq: Bool, +at: Nat, +slot: Nat, +t: I.Table, +ids: List<&2,Nat>, +later: Bool,
              equal: A.Truth(eq) -> {at == slot : Nat},
              rest: A.Truth(later) -> A.Truth(saved(I.entry(t,slot),ids)),
              ok: A.Truth(Bool.or(eq,later))) ->
  A.Truth(saved(I.entry(t,slot),push(I.entry(t,at),ids))):
  match eq:
    case True{}:
      %Equal.sym(Nat,at,slot,equal(Unit{})) : A.Truth(saved(I.entry(t,slot),push(I.entry(t,_),ids)))
      copied(I.entry(t,slot),ids)
    case False{}:
      keep_saved(I.entry(t,slot),I.entry(t,at),ids,rest(ok))

law scanned:
  for +slots: List<&2,Nat>
  for +t: I.Table
  for +slot: Nat
  for ok: A.Truth(L.contains(slots,slot))
  A.Truth(saved(I.entry(t,slot),collect(slots,t)))

def scanned(slots,t,slot,ok):
  match slots:
    case Nil{}:
      match ok:
    case +at <> +rest:
      +t = t
      +slot = slot
      scan_step(Nat.is_eq(at,slot),at,slot,t,collect(rest,t),L.contains(rest,slot),
        p => Q.identical(at,slot,p),p => scanned(rest,t,slot,p),ok)

# A probe plan may wrap and revisit slots. Only require that it stays
# within the scanned table. No assumption about the collected IDs.
def covered(path: List<&2,Nat>, +slots: List<&2,Nat>) -> Bool:
  match path:
    case Nil{}:
      True{}
    case slot <> rest:
      Bool.and(L.contains(slots,slot),covered(rest,slots))

def take_hit(+same: Bool, +rep: Nat, +ids: List<&2,Nat>, +r: I.Search,
             +c: I.Corpus, +w: List<&2,Nat>, +k: Nat,
             here: A.Truth(member(ids,1n+rep)),
             next: I.Located(r,c,w,k) -> Points(ids,c,w,k),
             found: I.Located(I.prefer(same,rep,r),c,w,k)) ->
  Points(ids,c,w,k):
  match same:
    case True{}:
      (id,text) = found
      %Equal.sym(Nat,k,1n+rep,id) : Points(ids,c,w,_)
      (here,text)
    case False{}:
      next(found)

def visit(+old: Nat, +slot: Nat, +ids: List<&2,Nat>, +r: I.Search,
          +c: I.Corpus, +w: List<&2,Nat>, +k: Nat,
          here: A.Truth(saved(old,ids)),
          next: I.Located(r,c,w,k) -> Points(ids,c,w,k),
          found: I.Located(I.inspect(old,slot,c,w,r),c,w,k)) ->
  Points(ids,c,w,k):
  match old:
    case 0n:
      match found:
    case 1n+ +rep:
      take_hit(Q.equal(w,I.word(c,rep)),rep,ids,r,c,w,k,here,next,found)

def use_slot(+slot: Nat, +rest: List<&2,Nat>, +slots: List<&2,Nat>, +t: I.Table,
             +c: I.Corpus, +w: List<&2,Nat>, +k: Nat,
             next: A.Truth(covered(rest,slots)) -> I.Located(I.find(rest,t,c,w),c,w,k) ->
               Points(collect(slots,t),c,w,k),
             pair: A.Truth(L.contains(slots,slot)) & A.Truth(covered(rest,slots)),
             found: I.Located(I.find(slot <> rest,t,c,w),c,w,k)) ->
  Points(collect(slots,t),c,w,k):
  (here,later) = pair
  visit(I.entry(t,slot),slot,collect(slots,t),I.find(rest,t,c,w),c,w,k,
    scanned(slots,t,slot,here),next(later),found)

law gathered:
  for +path: List<&2,Nat>
  for +slots: List<&2,Nat>
  for +t: I.Table
  for +c: I.Corpus
  for +w: List<&2,Nat>
  for +k: Nat
  for inside: A.Truth(covered(path,slots))
  for found: I.Located(I.find(path,t,c,w),c,w,k)
  Points(collect(slots,t),c,w,k)

def gathered(path,slots,t,c,w,k,inside,found):
  match path:
    case Nil{}:
      match found:
    case +slot <> +rest:
      +slots = slots
      +t = t
      +c = c
      +w = w
      +k = k
      use_slot(slot,rest,slots,t,c,w,k,p => q => gathered(rest,slots,t,c,w,k,p,q),
        L.split(L.contains(slots,slot),covered(rest,slots),inside),found)

def moves(+n: Nat, t: I.Table) -> List<&2,Nat>:
  collect(buckets(n),t)

def inside(+n: Nat, prior: I.Plan, c: I.Corpus, i: Nat) -> Bool:
  covered(I.path(prior,I.word(c,i)),buckets(n))

# Applies again after prior resizes, since it accepts any old table
# with a successful lookup, including the output of rebuild.
law resized:
  for +n: Nat
  for +t: I.Table
  for +prior: I.Plan
  for +plan: I.Plan
  for +c: I.Corpus
  for +i: Nat
  for +k: Nat
  for found: I.Index(prior,t,c,I.word(c,i),k)
  for bounded: A.Truth(inside(n,prior,c,i))
  for ok: A.Truth(ready(moves(n,t),plan,c))
  I.Index(plan,rebuild(moves(n,t),plan,c),c,I.word(c,i),k)

def resized(n,t,prior,plan,c,i,k,found,bounded,ok):
  +n = n
  +t = t
  +prior = prior
  +c = c
  +w = I.word(c,i)
  +k = k
  located(moves(n,t),plan,c,w,k,ok,
    gathered(I.path(prior,w),buckets(n),t,c,w,k,bounded,found))

# The old table contains a collision and a duplicate. The scan omits
# empty slots and the duplicate. A truncated scan misses a probe.
law scan_example:
  {[moves(4n,I.replay([2n,1n,0n],I.Common{[3n,0n]},sample())),
    moves(0n,I.Blank{})] == [[0n,1n],[]] : List<&2,List<&2,Nat>>} &
  {covered([3n,0n],buckets(3n)) == False{} : Bool}

def scan_example():
  ({==},{==})

# A mask cannot set a bit missing from the mask itself. This bounds
# every read, including the first hash and every increment after it.
def final_or_earlier(slot: Nat, last: Nat, +earlier: Bool, ok: Z.Below(slot,1n+last),
                     prior: Z.Below(slot,last) -> A.Truth(earlier)) ->
  A.Truth(Bool.or(Nat.is_eq(last,slot),earlier)):
  match slot last:
    case 0n 0n:
      Unit{}
    case 0n 1n+n:
      prior(Unit{})
    case 1n+ +i 0n:
      Empty.absurd(A.Truth(Bool.or(Nat.is_eq(0n,1n+i),earlier)),B.impossible(i,ok))
    case 1n+i 1n+n:
      final_or_earlier(i,n,earlier,ok,prior)

def scanned_slot(n: Nat, +slot: Nat, ok: Z.Below(slot,n)) ->
  A.Truth(L.contains(buckets(n),slot)):
  match n:
    case 0n:
      Empty.absurd(A.Truth(L.contains(buckets(0n),slot)),B.impossible(slot,ok))
    case 1n+ +m:
      +slot = slot
      final_or_earlier(slot,m,L.contains(buckets(m),slot),ok,p => scanned_slot(m,slot,p))

def together(a: Bool, +b: Bool, left: A.Truth(a), right: A.Truth(b)) ->
  A.Truth(Bool.and(a,b)):
  match a:
    case False{}:
      match left:
    case True{}:
      right

law masked:
  for +steps: Nat
  for +x: Nat
  for +mask: Nat
  A.Truth(covered(I.orbit(steps,B.masked(64n,x,mask),mask),buckets(1n+mask)))

def masked(steps,x,mask):
  match steps:
    case 0n:
      Unit{}
    case 1n+ +more:
      +x = x
      +mask = mask
      +slot = B.masked(64n,x,mask)
      +slots = buckets(1n+mask)
      together(L.contains(slots,slot),covered(I.orbit(more,B.masked(64n,1n+slot,mask),mask),slots),
        scanned_slot(1n+mask,slot,D.at_most(64n,x,mask)),masked(more,1n+slot,mask))

def masked_path(+steps: Nat, +mask: Nat, +w: List<&2,Nat>) ->
  A.Truth(covered(I.path(I.Masked{steps,mask},w),buckets(1n+mask))):
  masked(steps,I.digest(w),mask)
