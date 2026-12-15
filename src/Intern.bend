import Base
import ./Complement.bend as C
import ./SignedOrder.bend as O
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Hash.bend as H
import ./Names.bend as N
import ./Links.bend as L
import ./PathBound.bend as D
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Sequence.bend as Q
import ./Token.bend as T
import ./Window.bend as V

# Token spellings must remain stable during interning. The two fields
# updated by the producer (integer and text_start) do not select bytes.
type Corpus is Data:
  Source{data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>}

def word(c: Corpus, i: Nat) -> List<&2,Nat>:
  match c:
    case Source{data,rows}:
      V.content(N.part(data,N.load(rows,i)))

# Probe positions may collide or repeat. Even a completely full table
# must never manufacture a key for a new spelling.
type Search is Data:
  Full{}
  Hole{slot: Nat}
  Hit{rep: Nat}

# A sparse table after a sequence of insertion attempts, newest first.
# Slots contain a one-based representative ID, with zero for vacant.
type Table is Data:
  Blank{}
  More{before: Table, result: Search, id: Nat}

def write(at: Nat, action: Search, i: Nat) -> Nat:
  match action:
    case Hole{slot}:
      Bool.pick(Nat,Nat.is_eq(slot,at),1n+i,0n)
    case _:
      0n

def fill(old: Nat, at: Nat, action: Search, i: Nat) -> Nat:
  match old:
    case 0n:
      write(at,action,i)
    case 1n+n:
      1n+n

def entry(t: Table, +slot: Nat) -> Nat:
  match t:
    case Blank{}:
      0n
    case More{before,action,i}:
      fill(entry(before,slot),slot,action,i)

def prefer(same: Bool, rep: Nat, rest: Search) -> Search:
  match same:
    case True{}:
      Hit{rep}
    case False{}:
      rest

def inspect(old: Nat, slot: Nat, c: Corpus, w: List<&2,Nat>, rest: Search) -> Search:
  match old:
    case 0n:
      Hole{slot}
    case 1n+ +rep:
      prefer(Q.equal(w,word(c,rep)),rep,rest)

def find(path: List<&2,Nat>, +t: Table, +c: Corpus, +w: List<&2,Nat>) -> Search:
  match path:
    case Nil{}:
      Full{}
    case +slot <> more:
      inspect(entry(t,slot),slot,c,w,find(more,t,c,w))

# A successful issuance at an insertion step. Full is excluded, and
# the first vacancy issues a new key even when hashes collide.
def issued(r: Search, i: Nat, k: Nat) -> Bool:
  match r:
    case Full{}:
      False{}
    case Hole{slot}:
      Nat.is_eq(k,1n+i)
    case Hit{rep}:
      Nat.is_eq(k,1n+rep)

def Issued(r: Search, i: Nat, k: Nat) -> Type:
  A.Truth(issued(r,i,k))

# A later lookup still has to find the key AND the same spelling.
def Located(r: Search, c: Corpus, w: List<&2,Nat>, k: Nat) -> Type:
  match r:
    case Hit{+rep}:
      {k == 1n+rep : Nat} & {w == word(c,rep) : List<&2,Nat>}
    case _:
      Empty

def skip(+same: Bool, +rep: Nat, +x: Search, +y: Search, +c: Corpus, +w: List<&2,Nat>, +k: Nat,
         recur: Located(x,c,w,k) -> Located(y,c,w,k),
         p: Located(prefer(same,rep,x),c,w,k)) ->
  Located(prefer(same,rep,y),c,w,k):
  match same:
    case True{}:
      p
    case False{}:
      recur(p)

def protect(+old: Nat, +slot: Nat, +action: Search, +i: Nat, +x: Search, +y: Search,
            +c: Corpus, +w: List<&2,Nat>, +k: Nat,
            recur: Located(x,c,w,k) -> Located(y,c,w,k),
            p: Located(inspect(old,slot,c,w,x),c,w,k)) ->
  Located(inspect(fill(old,slot,action,i),slot,c,w,y),c,w,k):
  match old:
    case 0n:
      match p:
    case 1n+ +rep:
      skip(Q.equal(w,word(c,rep)),rep,x,y,c,w,k,recur,p)

law preserve:
  for +path: List<&2,Nat>
  for +t: Table
  for +action: Search
  for +i: Nat
  for +c: Corpus
  for +w: List<&2,Nat>
  for +k: Nat
  for p: Located(find(path,t,c,w),c,w,k)
  Located(find(path,More{t,action,i},c,w),c,w,k)

def preserve(path,t,action,i,c,w,k,p):
  match path:
    case Nil{}:
      match p:
    case +slot <> +more:
      +t = t
      +action = action
      +i = i
      +c = c
      +w = w
      +k = k
      protect(entry(t,slot),slot,action,i,find(more,t,c,w),find(more,More{t,action,i},c,w),
        c,w,k,q => preserve(more,t,action,i,c,w,k,q),p)

def installed(+slot: Nat, +i: Nat, +c: Corpus, +rest: Search, +k: Nat,
              p: {k == 1n+i : Nat}) ->
  Located(inspect(write(slot,Hole{slot},i),slot,c,word(c,i),rest),c,word(c,i),k):
  +w = word(c,i)
  %Equal.sym(Bool,Nat.is_eq(slot,slot),True{},Q.reflexive(slot)) :
    Located(inspect(Bool.pick(Nat,_,1n+i,0n),slot,c,w,rest),c,w,k)
  %Equal.sym(Bool,Q.equal(w,w),True{},Q.same(w)) :
    Located(prefer(_,i,rest),c,w,k)
  (p,{==})

def occupied(+same: Bool, +rep: Nat, +x: Search, +path: List<&2,Nat>, +t: Table,
             +c: Corpus, +i: Nat, +k: Nat,
             equal: A.Truth(same) -> {word(c,i) == word(c,rep) : List<&2,Nat>},
             recur: Issued(x,i,k) -> Located(find(path,More{t,x,i},c,word(c,i)),c,word(c,i),k),
             p: Issued(prefer(same,rep,x),i,k)) ->
  Located(prefer(same,rep,find(path,More{t,prefer(same,rep,x),i},c,word(c,i))),c,word(c,i),k):
  match same:
    case True{}:
      (Q.identical(k,1n+rep,p),equal(Unit{}))
    case False{}:
      recur(p)

def issue(+old: Nat, +slot: Nat, +x: Search, +path: List<&2,Nat>, +t: Table,
          +c: Corpus, +i: Nat, +k: Nat,
          recur: Issued(x,i,k) -> Located(find(path,More{t,x,i},c,word(c,i)),c,word(c,i),k),
          p: Issued(inspect(old,slot,c,word(c,i),x),i,k)) ->
  Located(inspect(fill(old,slot,inspect(old,slot,c,word(c,i),x),i),slot,c,word(c,i),
    find(path,More{t,inspect(old,slot,c,word(c,i),x),i},c,word(c,i))),c,word(c,i),k):
  match old:
    case 0n:
      installed(slot,i,c,find(path,More{t,Hole{slot},i},c,word(c,i)),k,Q.identical(k,1n+i,p))
    case 1n+ +rep:
      occupied(Q.equal(word(c,i),word(c,rep)),rep,x,path,t,c,i,k,
        q => Q.reflect(word(c,i),word(c,rep),q),recur,p)

law insert:
  for +path: List<&2,Nat>
  for +t: Table
  for +c: Corpus
  for +i: Nat
  for +k: Nat
  for p: Issued(find(path,t,c,word(c,i)),i,k)
  Located(find(path,More{t,find(path,t,c,word(c,i)),i},c,word(c,i)),c,word(c,i),k)

def insert(path,t,c,i,k,p):
  match path:
    case Nil{}:
      match p:
    case +slot <> +more:
      +t = t
      +c = c
      +i = i
      +k = k
      issue(entry(t,slot),slot,find(more,t,c,word(c,i)),more,t,c,i,k,q => insert(more,t,c,i,k,q),p)

# Newest token first. A common path models the worst case of every
# spelling landing in one bucket. Masked uses the compiler's FNV-1a
# seed, multiplier and one-slot linear probe with a bounded budget.
type Plan is Data:
  Common{path: List<&2,Nat>}
  Masked{steps: Nat, mask: Nat}

def orbit(n: Nat, +slot: Nat, +mask: Nat) -> List<&2,Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      slot <> orbit(k,B.masked(64n,1n+slot,mask),mask)

# Keep the seed symbolic until the spelling is known. Eager expansion
# during conversion would construct the FNV offset as a unary Nat.
def digest(w: List<&2,Nat>) -> Nat:
  match w:
    case Nil{}:
      B.value(H.seed_bits())
    case b <> rest:
      H.fold(b <> rest,32n,B.value(H.prime_bits()),B.value(H.seed_bits()))

# intern_ident first checks the saved hash and the byte count. If the
# saved hashes are correct, the two filters preserve exact equality.
def filters(+w: List<&2,Nat>, +v: List<&2,Nat>, +k: Nat, +seed: Nat) -> Bool:
  Bool.and(Nat.is_eq(H.fold(w,32n,k,seed),H.fold(v,32n,k,seed)),Nat.is_eq(S.count(w),S.count(v)))

def reflexive(+h: Nat, +n: Nat) ->
  {Bool.and(Nat.is_eq(h,h),Nat.is_eq(n,n)) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(h,h),True{},Q.reflexive(h)) :
    {Bool.and(_,Nat.is_eq(n,n)) == True{} : Bool}
  Q.reflexive(n)

def identical(+w: List<&2,Nat>, +v: List<&2,Nat>, +k: Nat, +seed: Nat, p: A.Truth(Q.equal(w,v))) ->
  {filters(w,v,k,seed) == True{} : Bool}:
  %Q.reflect(w,v,p) : {filters(w,_,k,seed) == True{} : Bool}
  reflexive(H.fold(w,32n,k,seed),S.count(w))

def keep(+pass: Bool, +same: Bool, ok: A.Truth(same) -> {pass == True{} : Bool}) ->
  {Bool.and(pass,same) == same : Bool}:
  match pass same:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      ok(Unit{})

law filtered:
  for +w: List<&2,Nat>
  for +v: List<&2,Nat>
  for +k: Nat
  for +seed: Nat
  {Bool.and(filters(w,v,k,seed),Q.equal(w,v)) == Q.equal(w,v) : Bool}

def filtered(w,v,k,seed):
  +k = k
  +seed = seed
  +w = w
  +v = v
  keep(filters(w,v,k,seed),Q.equal(w,v),p => identical(w,v,k,seed,p))

def path(plan: Plan, w: List<&2,Nat>) -> List<&2,Nat>:
  match plan:
    case Common{slots}:
      slots
    case Masked{n,+mask}:
      orbit(n,B.masked(64n,digest(w),mask),mask)

def lookup(plan: Plan, t: Table, c: Corpus, +w: List<&2,Nat>) -> Search:
  find(path(plan,w),t,c,w)

def add(+plan: Plan, +t: Table, +c: Corpus, +i: Nat) -> Table:
  More{t,lookup(plan,t,c,word(c,i)),i}

def replay(log: List<&2,Nat>, +plan: Plan, +c: Corpus) -> Table:
  match log:
    case Nil{}:
      Blank{}
    case i <> rest:
      add(plan,replay(rest,plan,c),c,i)

# Check a key against the result at the time of its latest issuance.
# Missing tokens and failed insertions have no such record.
def recorded(log: List<&2,Nat>, +plan: Plan, +c: Corpus, +i: Nat, +k: Nat) -> Bool:
  match log:
    case Nil{}:
      False{}
    case +j <> +rest:
      Bool.pick(Bool,Nat.is_eq(i,j),issued(lookup(plan,replay(rest,plan,c),c,word(c,j)),j,k),
        recorded(rest,plan,c,i,k))

def Assigned(log: List<&2,Nat>, plan: Plan, c: Corpus, i: Nat, k: Nat) -> Type:
  A.Truth(recorded(log,plan,c,i,k))

def Index(+plan: Plan, t: Table, +c: Corpus, +w: List<&2,Nat>, k: Nat) -> Type:
  Located(lookup(plan,t,c,w),c,w,k)

def step(+eq: Bool, +plan: Plan, +t: Table, +c: Corpus, +i: Nat, +j: Nat, +k: Nat, +past: Bool,
         same: A.Truth(eq) -> {i == j : Nat},
         recur: A.Truth(past) -> Index(plan,t,c,word(c,i),k),
         p: A.Truth(Bool.pick(Bool,eq,issued(lookup(plan,t,c,word(c,j)),j,k),past))) ->
  Index(plan,add(plan,t,c,j),c,word(c,i),k):
  match eq:
    case True{}:
      %Equal.sym(Nat,i,j,same(Unit{})) : Index(plan,add(plan,t,c,j),c,word(c,_),k)
      insert(path(plan,word(c,j)),t,c,j,k,p)
    case False{}:
      preserve(path(plan,word(c,i)),t,lookup(plan,t,c,word(c,j)),j,c,word(c,i),k,recur(p))

law indexed:
  for +log: List<&2,Nat>
  for +plan: Plan
  for +c: Corpus
  for +i: Nat
  for +k: Nat
  for p: Assigned(log,plan,c,i,k)
  Index(plan,replay(log,plan,c),c,word(c,i),k)

def indexed(log,plan,c,i,k,p):
  match log:
    case Nil{}:
      match p:
    case +j <> +rest:
      +plan = plan
      +c = c
      +i = i
      +k = k
      step(Nat.is_eq(i,j),plan,replay(rest,plan,c),c,i,j,k,recorded(rest,plan,c,i,k),
        q => Q.identical(i,j,q),q => indexed(rest,plan,c,i,k,q),p)

def key(r: Search) -> Nat:
  match r:
    case Hit{rep}:
      1n+rep
    case _:
      0n

def spelling(c: Corpus, k: Nat) -> List<&2,Nat>:
  match k:
    case 0n:
      Nil{}
    case 1n+n:
      word(c,n)

def evidence(+r: Search, +c: Corpus, +w: List<&2,Nat>, +k: Nat, p: Located(r,c,w,k)) ->
  {k == key(r) : Nat} & {w == spelling(c,k) : List<&2,Nat>}:
  match r:
    case Full{}:
      match p:
    case Hole{slot}:
      match p:
    case Hit{+rep}:
      (id,text) = p
      %Equal.sym(Nat,k,1n+rep,id) :
        {_ == 1n+rep : Nat} & {w == spelling(c,_) : List<&2,Nat>}
      ({==},text)

def equivalent(+x: Bool, +y: Bool,
               forward: A.Truth(x) -> {y == True{} : Bool},
               backward: A.Truth(y) -> {x == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} b:
      Equal.sym(Bool,b,True{},forward(Unit{}))
    case False{} False{}:
      {==}
    case False{} True{}:
      backward(Unit{})

def text_same(+c: Corpus, +i: Nat, +j: Nat, +w: List<&2,Nat>, +v: List<&2,Nat>,
              a: {w == spelling(c,i) : List<&2,Nat>}, b: {v == spelling(c,j) : List<&2,Nat>},
              p: A.Truth(Nat.is_eq(i,j))) -> {Q.equal(w,v) == True{} : Bool}:
  %Equal.sym(List<&2,Nat>,w,spelling(c,i),a) : {Q.equal(_,v) == True{} : Bool}
  %Equal.sym(List<&2,Nat>,v,spelling(c,j),b) : {Q.equal(spelling(c,i),_) == True{} : Bool}
  %Q.identical(i,j,p) : {Q.equal(spelling(c,i),spelling(c,_)) == True{} : Bool}
  Q.same(spelling(c,i))

def key_same(+plan: Plan, +t: Table, +c: Corpus, +i: Nat, +j: Nat, +w: List<&2,Nat>, +v: List<&2,Nat>,
             a: {i == key(lookup(plan,t,c,w)) : Nat}, b: {j == key(lookup(plan,t,c,v)) : Nat},
             p: A.Truth(Q.equal(w,v))) -> {Nat.is_eq(i,j) == True{} : Bool}:
  +x = key(lookup(plan,t,c,w))
  %Equal.sym(Nat,i,x,a) : {Nat.is_eq(_,j) == True{} : Bool}
  %Equal.sym(Nat,j,key(lookup(plan,t,c,v)),b) : {Nat.is_eq(x,_) == True{} : Bool}
  %Q.reflect(w,v,p) : {Nat.is_eq(x,key(lookup(plan,t,c,_))) == True{} : Bool}
  Q.reflexive(x)

def both(+plan: Plan, +t: Table, +c: Corpus, +i: Nat, +j: Nat, +w: List<&2,Nat>, +v: List<&2,Nat>,
         left: {i == key(lookup(plan,t,c,w)) : Nat} & {w == spelling(c,i) : List<&2,Nat>},
         right: {j == key(lookup(plan,t,c,v)) : Nat} & {v == spelling(c,j) : List<&2,Nat>}) ->
  {Nat.is_eq(i,j) == Q.equal(w,v) : Bool}:
  (a,b) = left
  (d,e) = right
  equivalent(Nat.is_eq(i,j),Q.equal(w,v),x => text_same(c,i,j,w,v,b,e,x),
    y => key_same(plan,t,c,i,j,w,v,a,d,y))

def canonical(+plan: Plan, +t: Table, +c: Corpus, +i: Nat, +j: Nat, +w: List<&2,Nat>, +v: List<&2,Nat>,
              left: Index(plan,t,c,w,i), right: Index(plan,t,c,v,j)) ->
  {Nat.is_eq(i,j) == Q.equal(w,v) : Bool}:
  both(plan,t,c,i,j,w,v,evidence(lookup(plan,t,c,w),c,w,i,left),evidence(lookup(plan,t,c,v),c,v,j,right))

def Recorded(+log: List<&2,Nat>, plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  Assigned(log,plan,Source{data,rows},i,N.key(N.load(rows,i)))

# The hypothesis is two independent insertion receipts from one
# history. In particular there is no hypothesis about pairs of keys.
def Produced(+log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>) -> Type:
  @+i:Nat -> @+j:Nat -> A.Truth(N.shortcut(N.load(rows,i),N.load(rows,j))) ->
    Recorded(log,plan,data,rows,i) & Recorded(log,plan,data,rows,j)

def compare(+log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
            +i: Nat, +j: Nat, receipts: Recorded(log,plan,data,rows,i) & Recorded(log,plan,data,rows,j)) ->
  {Nat.is_eq(N.key(N.load(rows,i)),N.key(N.load(rows,j))) == N.bytes(data,N.load(rows,i),N.load(rows,j)) : Bool}:
  (p,q) = receipts
  +c : Corpus = Source{data,rows}
  +x = N.key(N.load(rows,i))
  +y = N.key(N.load(rows,j))
  canonical(plan,replay(log,plan,c),c,x,y,word(c,i),word(c,j),
    indexed(log,plan,c,i,x,p),indexed(log,plan,c,j,y,q))

law derive:
  for +log: List<&2,Nat>
  for +plan: Plan
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for produced: Produced(log,plan,data,rows)
  N.Interned(data,rows)

def derive(log,plan,data,rows,produced):
  +i => +j => ok => compare(log,plan,data,rows,i,j,produced(i)(j)(ok))

# Executable certificate for all rows. Ignore non-identifiers and
# identifiers without a positive key, just as same_name does.
def positive(+t: N.Ref) -> Bool:
  Bool.and(Nat.is_eq(N.kind(t),1n),Cmp.is_gt(Z.compare32(N.key(t),0n)))

def check(log: List<&2,Nat>, plan: Plan, data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  +t = N.load(rows,i)
  Bool.pick(Bool,positive(t),recorded(log,plan,Source{data,rows},i,N.key(t)),True{})

def prefix(n: Nat, +log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+ +k:
      Bool.and(check(log,plan,data,rows,k),prefix(k,log,plan,data,rows))

def audit(log: List<&2,Nat>, plan: Plan, data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>) -> Bool:
  prefix(S.rows(rows),log,plan,data,rows)

def reduce(+n: Nat, +log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
           bound: Z.Below(i,1n+n),
           checked: A.Truth(check(log,plan,data,rows,n)) & A.Truth(prefix(n,log,plan,data,rows)),
           recur: Z.Below(i,n) -> A.Truth(prefix(n,log,plan,data,rows)) -> A.Truth(check(log,plan,data,rows,i))) ->
  A.Truth(check(log,plan,data,rows,i)):
  (now,past) = checked
  D.prefix(A.Truth(check(log,plan,data,rows,i)),i,n,bound,
    eq => %Equal.sym(Nat,i,n,eq) : A.Truth(check(log,plan,data,rows,_)) now,
    earlier => recur(earlier)(past))

def extract(n: Nat, +log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
            bound: Z.Below(i,n), all: A.Truth(prefix(n,log,plan,data,rows))) ->
  A.Truth(check(log,plan,data,rows,i)):
  match n:
    case 0n:
      Empty.absurd(A.Truth(check(log,plan,data,rows,i)),B.impossible(i,bound))
    case 1n+ +k:
      reduce(k,log,plan,data,rows,i,bound,
        Q.split(check(log,plan,data,rows,k),prefix(k,log,plan,data,rows),all),
        earlier => pass => extract(k,log,plan,data,rows,i,earlier,pass))

def accept(+active: Bool, +b: Bool, present: A.Truth(active), ok: A.Truth(Bool.pick(Bool,active,b,True{}))) ->
  A.Truth(b):
  match active:
    case True{}:
      ok
    case False{}:
      match present:

def Eligible(+t: N.Ref) -> Type:
  A.Truth(Bool.not(N.missing(t))) & A.Truth(positive(t))

def receipt(+log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
            eligible: Eligible(N.load(rows,i)), passed: A.Truth(audit(log,plan,data,rows))) ->
  Recorded(log,plan,data,rows,i):
  (present,active) = eligible
  +t = N.load(rows,i)
  +n = S.rows(rows)
  inside = R.below(i,n,%Equal.sym(Bool,Nat.is_lt(i,n),True{},N.ready(rows,i)(present)) : A.Truth(_) Unit{})
  accept(positive(t),recorded(log,plan,Source{data,rows},i,N.key(t)),active,
    extract(n,log,plan,data,rows,i,inside,passed))

def split(+u: Bool, +v: Bool, +a: Bool, +b: Bool, +x: Bool, +y: Bool,
          p: A.Truth(Bool.pick(Bool,Bool.or(u,v),False{},N.both(a,b,x,y)))) ->
  (A.Truth(Bool.not(u)) & A.Truth(Bool.and(a,x))) & (A.Truth(Bool.not(v)) & A.Truth(Bool.and(b,y))):
  match u v a b x:
    case True{} _ _ _ _:
      match p:
    case False{} True{} _ _ _:
      match p:
    case False{} False{} False{} _ _:
      match p:
    case False{} False{} True{} False{} _:
      match p:
    case False{} False{} True{} True{} False{}:
      match p:
    case False{} False{} True{} True{} True{}:
      ((Unit{},Unit{}),(Unit{},p))

def eligible(+a: N.Ref, +b: N.Ref, fast: A.Truth(N.shortcut(a,b))) -> Eligible(a) & Eligible(b):
  split(N.missing(a),N.missing(b),Nat.is_eq(N.kind(a),1n),Nat.is_eq(N.kind(b),1n),
    Cmp.is_gt(Z.compare32(N.key(a),0n)),Cmp.is_gt(Z.compare32(N.key(b),0n)),fast)

def receipts(+log: List<&2,Nat>, +plan: Plan, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
             pair: Eligible(N.load(rows,i)) & Eligible(N.load(rows,j)),
             valid: A.Truth(audit(log,plan,data,rows)) & A.Truth(audit(log,plan,data,rows))) ->
  Recorded(log,plan,data,rows,i) & Recorded(log,plan,data,rows,j):
  (left,right) = pair
  (p,q) = valid
  (receipt(log,plan,data,rows,i,left,p),receipt(log,plan,data,rows,j,right,q))

law certified:
  for +log: List<&2,Nat>
  for +plan: Plan
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for checked: A.Truth(audit(log,plan,data,rows))
  N.Interned(data,rows)

def certified(log,plan,data,rows,checked):
  +data = data
  +rows = rows
  +plan = plan
  +log = log
  derive(log,plan,data,rows,+i => +j => fast =>
    receipts(log,plan,data,rows,i,j,eligible(N.load(rows,i),N.load(rows,j),fast),
      L.duplicate(audit(log,plan,data,rows),checked)))

# All three tokens start at slot one. The second collides and takes
# slot zero. Reusing the first ID succeeds even in the full table.
# The other three audits reject changed IDs and a missing vacancy.
def sample(y: Nat, z: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,1n,1n,0n,0n,0n,1n],[0n,1n,2n,y,0n,0n,0n,1n],[0n,2n,3n,z,0n,0n,0n,1n]]

def collision(slots: List<&2,Nat>, y: Nat, z: Nat) -> Bool:
  audit([2n,1n,0n],Common{slots},[97n,98n,97n],sample(y,z))

law collisions:
  {[collision([1n,0n],2n,1n),collision([1n,0n],2n,3n),collision([1n,0n],1n,1n),collision([1n],2n,1n)] ==
   [True{},False{},False{},False{}] : List<&2,Bool>}

def collisions():
  {==}

# The two successful branches of intern_ident store Token.integer
# (column 0) and Token.text_start (column 3). Short rows and missing
# tokens have no write permission. They remain unchanged in this model.
def stamp(row: List<&2,Nat>, h: Nat, k: Nat) -> List<&2,Nat>:
  match row:
    case Nil{}:
      Nil{}
    case a <> Nil{}:
      [a]
    case a <> b <> Nil{}:
      [a,b]
    case a <> b <> c <> Nil{}:
      [a,b,c]
    case a <> b <> c <> d <> tail:
      h <> b <> c <> k <> tail

def Writable(row: List<&2,Nat>) -> Type:
  match row:
    case a <> b <> c <> d <> tail:
      Unit
    case _:
      Empty

def update(rows: List<&2,List<&2,Nat>>, i: Nat, h: Nat, k: Nat) -> List<&2,List<&2,Nat>>:
  match rows i:
    case Nil{} _:
      Nil{}
    case row <> rest 0n:
      stamp(row,h,k) <> rest
    case row <> rest 1n+j:
      row <> update(rest,j,h,k)

def Stored(+row: List<&2,Nat>, h: Nat, k: Nat) -> Type:
  {S.cell(row,0n) == h : Nat} & {S.cell(row,3n) == k : Nat}

def store(+row: List<&2,Nat>, +h: Nat, +k: Nat, valid: Writable(row)) ->
  Stored(stamp(row,h,k),h,k):
  match row:
    case Nil{}:
      match valid:
    case a <> Nil{}:
      match valid:
    case a <> b <> Nil{}:
      match valid:
    case a <> b <> c <> Nil{}:
      match valid:
    case a <> b <> c <> d <> tail:
      ({==},{==})

law stored:
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +h: Nat
  for +k: Nat
  for valid: Writable(S.row_at(rows,i))
  Stored(S.row_at(update(rows,i,h,k),i),h,k)

def stored(rows,i,h,k,valid):
  match rows i:
    case Nil{} _:
      match valid:
    case +row <> rest 0n:
      store(row,h,k,valid)
    case row <> rest 1n+j:
      stored(rest,j,h,k,valid)

def height(+rows: List<&2,List<&2,Nat>>, i: Nat, +h: Nat, +k: Nat) ->
  {S.rows(update(rows,i,h,k)) == S.rows(rows) : Nat}:
  match rows i:
    case Nil{} _:
      {==}
    case row <> rest 0n:
      {==}
    case row <> +rest 1n+ +j:
      %height(rest,j,h,k) : {1n+S.rows(update(rest,j,h,k)) == 1n+_ : Nat}
      {==}

def read_text(data: List<&2,Nat>, +size: Nat, +j: Nat, row: List<&2,Nat>) -> List<&2,Nat>:
  V.content(N.part(data,N.At{Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,size)),Nat.is_lt(j,size),row}))

def offsets(+row: List<&2,Nat>, h: Nat, k: Nat, +data: List<&2,Nat>, +size: Nat, +j: Nat) ->
  {read_text(data,size,j,stamp(row,h,k)) == read_text(data,size,j,row) : List<&2,Nat>}:
  match row:
    case Nil{}:
      {==}
    case a <> Nil{}:
      {==}
    case a <> b <> Nil{}:
      {==}
    case a <> b <> c <> Nil{}:
      {==}
    case a <> b <> c <> d <> tail:
      {==}

def unchanged(+rows: List<&2,List<&2,Nat>>, i: Nat, +at: Nat, h: Nat, k: Nat,
              +data: List<&2,Nat>, +size: Nat, +j: Nat) ->
  {read_text(data,size,j,S.row_at(update(rows,i,h,k),at)) ==
   read_text(data,size,j,S.row_at(rows,at)) : List<&2,Nat>}:
  match rows i at:
    case Nil{} _ _:
      {==}
    case row <> rest 0n 0n:
      offsets(row,h,k,data,size,j)
    case row <> rest 0n 1n+y:
      {==}
    case row <> rest 1n+x 0n:
      {==}
    case row <> rest 1n+x 1n+y:
      unchanged(rest,x,y,h,k,data,size,j)

# j may be the updated token, a different token or a missing token.
law spelling_frame:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +h: Nat
  for +k: Nat
  for +j: Nat
  {word(Source{data,update(rows,i,h,k)},j) == word(Source{data,rows},j) : List<&2,Nat>}

def spelling_frame(data,rows,i,h,k,j):
  +data = data
  +rows = rows
  +i = i
  +h = h
  +k = k
  +j = j
  %Equal.sym(Nat,S.rows(update(rows,i,h,k)),S.rows(rows),height(rows,i,h,k)) :
    {read_text(data,_,j,S.row_at(update(rows,i,h,k),j)) == word(Source{data,rows},j) : List<&2,Nat>}
  unchanged(rows,i,j,h,k,data,S.rows(rows),j)

# A probe compares only spellings. Transfer a successful lookup across
# a metadata update or text extension, including the representative.
def Frame(+old: Corpus, +new: Corpus) -> Type:
  @+j:Nat -> {word(new,j) == word(old,j) : List<&2,Nat>}

def inspect_frame(+v: Nat, +slot: Nat, +old: Corpus, +new: Corpus, +w: List<&2,Nat>,
                  +r: Search, frame: Frame(old,new)) ->
  {inspect(v,slot,new,w,r) == inspect(v,slot,old,w,r) : Search}:
  match v:
    case 0n:
      {==}
    case 1n+ +rep:
      %frame(rep) : {prefer(Q.equal(w,word(new,rep)),rep,r) == prefer(Q.equal(w,_),rep,r) : Search}
      {==}

# Offsets belong to the old allocation. Check every row once, including
# possible representatives that do not appear in the insertion log.
def spans(+size: Nat, rows: List<&2,List<&2,Nat>>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case r <> rest:
      Bool.and(T.fits(r,size),spans(size,rest))

def head_span(x: Bool, y: Bool, ok: A.Truth(Bool.and(x,y))) -> A.Truth(x):
  match x:
    case True{}:
      Unit{}
    case False{}:
      match ok:

def tail_span(x: Bool, y: Bool, ok: A.Truth(Bool.and(x,y))) -> A.Truth(y):
  match x:
    case True{}:
      ok
    case False{}:
      match ok:

def row_span(+size: Nat, +rows: List<&2,List<&2,Nat>>, +j: Nat, checked: A.Truth(spans(size,rows)),
             inside: A.Truth(Nat.is_lt(j,S.rows(rows)))) -> A.Truth(T.fits(S.row_at(rows,j),size)):
  match rows j:
    case Nil{} 0n:
      match inside:
    case Nil{} 1n+i:
      match inside:
    case r <> tail 0n:
      head_span(T.fits(r,size),spans(size,tail),checked)
    case r <> tail 1n+i:
      row_span(size,tail,i,tail_span(T.fits(r,size),spans(size,tail),checked),inside)

def valid_at(missing: Bool, +inside: Bool, +fits: Bool,
             present: A.Truth(Bool.not(missing)) -> {inside == True{} : Bool},
             read: A.Truth(inside) -> A.Truth(fits)) ->
  A.Truth(Bool.or(missing,Bool.and(inside,fits))):
  match missing inside:
    case True{} _:
      Unit{}
    case False{} True{}:
      read(Unit{})
    case False{} False{}:
      %Equal.sym(Bool,False{},True{},present(Unit{})) : A.Truth(_) Unit{}

def readable(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +j: Nat, ok: A.Truth(spans(S.count(data),rows))) ->
  A.Truth(N.valid(S.count(data),N.load(rows,j))):
  valid_at(N.missing(N.load(rows,j)),Nat.is_lt(j,S.rows(rows)),T.fits(S.row_at(rows,j),S.count(data)),
    N.ready(rows,j),row_span(S.count(data),rows,j,ok))

type Change is Data:
  Stamp{data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, i: Nat, h: Nat, k: Nat}
  Extend{data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, extra: List<&2,Nat>}

def allowed(change: Change) -> Bool:
  match change:
    case Stamp{data,rows,i,h,k}:
      True{}
    case Extend{data,rows,extra}:
      spans(S.count(data),rows)

def before(change: Change) -> Corpus:
  match change:
    case Stamp{data,rows,i,h,k}:
      Source{data,rows}
    case Extend{data,rows,extra}:
      Source{data,rows}

def after(change: Change) -> Corpus:
  match change:
    case Stamp{data,rows,i,h,k}:
      Source{data,update(rows,i,h,k)}
    case Extend{data,rows,extra}:
      Source{S.concat(data,extra),rows}

def frame(+change: Change, ok: A.Truth(allowed(change))) -> Frame(before(change),after(change)):
  match change:
    case Stamp{+data,+rows,+i,+h,+k}:
      +j => spelling_frame(data,rows,i,h,k,j)
    case Extend{+data,+rows,+extra}:
      +j => N.spelling_stable(data,extra,N.load(rows,j),readable(data,rows,j,ok))

def find_frame(+slots: List<&2,Nat>, +t: Table, +change: Change, +w: List<&2,Nat>,
               ok: A.Truth(allowed(change))) ->
  {find(slots,t,after(change),w) == find(slots,t,before(change),w) : Search}:
  match slots:
    case Nil{}:
      {==}
    case +slot <> +rest:
      +old = before(change)
      +new = after(change)
      V.again(allowed(change),{find(slot <> rest,t,new,w) == find(slot <> rest,t,old,w) : Search},ok,
        tail => head =>
        %Equal.sym(Search,find(rest,t,new,w),find(rest,t,old,w),find_frame(rest,t,change,w,tail)) :
          {inspect(entry(t,slot),slot,new,w,_) == find(slot <> rest,t,old,w) : Search}
        inspect_frame(entry(t,slot),slot,old,new,w,find(rest,t,old,w),frame(change,head)))

def still_found(+r: Search, +old: Corpus, +new: Corpus, +w: List<&2,Nat>, +k: Nat,
                frame: Frame(old,new), ok: Located(r,old,w,k)) ->
  Located(r,new,w,k):
  match r:
    case Hit{+rep}:
      %Equal.sym(List<&2,Nat>,word(new,rep),word(old,rep),frame(rep)) :
        {k == 1n+rep : Nat} & {w == _ : List<&2,Nat>}
      ok
    case Hole{slot}:
      match ok:
    case Full{}:
      match ok:

def transfer(+plan: Plan, +t: Table, +change: Change, +j: Nat, +k: Nat, valid: A.Truth(allowed(change)),
             ok: Index(plan,t,before(change),word(before(change),j),k)) ->
  Index(plan,t,after(change),word(after(change),j),k):
  +old = before(change)
  +new = after(change)
  +w = word(old,j)
  +slots = path(plan,w)
  V.again(allowed(change),Index(plan,t,new,word(new,j),k),valid,
    token => rest =>
    %Equal.sym(List<&2,Nat>,word(new,j),w,frame(change,token)(j)) : Index(plan,t,new,_,k)
    V.again(allowed(change),Index(plan,t,new,w,k),rest,
      path_ok => rep =>
      %Equal.sym(Search,find(slots,t,new,w),find(slots,t,old,w),find_frame(slots,t,change,w,path_ok)) :
        Located(_,new,w,k)
      still_found(find(slots,t,old,w),old,new,w,k,frame(change,rep),ok)))

law extend_text:
  for +data: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +plan: Plan
  for +t: Table
  for +j: Nat
  for +k: Nat
  for checked: A.Truth(spans(S.count(data),rows))
  for found: Index(plan,t,Source{data,rows},word(Source{data,rows},j),k)
  Index(plan,t,Source{S.concat(data,extra),rows},word(Source{S.concat(data,extra),rows},j),k)

def extend_text(data,extra,rows,plan,t,j,k,checked,found):
  transfer(plan,t,Extend{data,rows,extra},j,k,checked,found)

# For an insertion into a hole or a duplicate hit, the write stores
# the issued ID and a subsequent lookup still returns exactly that ID.
law insert_token:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +plan: Plan
  for +t: Table
  for +i: Nat
  for +h: Nat
  for +k: Nat
  for valid: Writable(S.row_at(rows,i))
  for issued_id: Issued(lookup(plan,t,Source{data,rows},word(Source{data,rows},i)),i,k)
  Stored(S.row_at(update(rows,i,h,k),i),h,k) &
    Index(plan,add(plan,t,Source{data,rows},i),Source{data,update(rows,i,h,k)},
      word(Source{data,update(rows,i,h,k)},i),k)

def insert_token(data,rows,plan,t,i,h,k,valid,issued_id):
  +data = data
  +rows = rows
  +plan = plan
  +t = t
  +i = i
  +h = h
  +k = k
  +c : Corpus = Source{data,rows}
  (stored(rows,i,h,k,valid),
    transfer(plan,add(plan,t,c,i),Stamp{data,rows,i,h,k},i,k,Unit{},
      insert(path(plan,word(c,i)),t,c,i,k,issued_id)))

def untouched(+rows: List<&2,List<&2,Nat>>, i: Nat, +j: Nat, h: Nat, k: Nat,
              apart: A.Truth(Bool.not(Nat.is_eq(i,j)))) ->
  {S.row_at(update(rows,i,h,k),j) == S.row_at(rows,j) : List<&2,Nat>}:
  match rows i j:
    case Nil{} _ _:
      {==}
    case row <> rest 0n 0n:
      match apart:
    case row <> rest 0n 1n+y:
      {==}
    case row <> rest 1n+x 0n:
      {==}
    case row <> rest 1n+x 1n+y:
      untouched(rest,x,y,h,k,apart)

# The new slot and the two metadata stores preserve a different
# token's entire row and its earlier lookup, even for equal spellings.
law previous_token:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +plan: Plan
  for +t: Table
  for +i: Nat
  for +h: Nat
  for +k: Nat
  for +j: Nat
  for +id: Nat
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for past: Index(plan,t,Source{data,rows},word(Source{data,rows},j),id)
  {S.row_at(update(rows,i,h,k),j) == S.row_at(rows,j) : List<&2,Nat>} &
    Index(plan,add(plan,t,Source{data,rows},i),Source{data,update(rows,i,h,k)},
      word(Source{data,update(rows,i,h,k)},j),id)

def previous_token(data,rows,plan,t,i,h,k,j,id,apart,past):
  +data = data
  +rows = rows
  +plan = plan
  +t = t
  +i = i
  +h = h
  +k = k
  +j = j
  +id = id
  +c : Corpus = Source{data,rows}
  +w = word(c,j)
  (untouched(rows,i,j,h,k,apart),
    transfer(plan,add(plan,t,c,i),Stamp{data,rows,i,h,k},j,id,Unit{},
      preserve(path(plan,w),t,lookup(plan,t,c,word(c,i)),i,c,w,id,past)))

def linked(+plan: Plan, +t: Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
           +h: Nat, +k: Nat,
           pair: Stored(S.row_at(rows,i),h,k) & Index(plan,t,Source{data,rows},word(Source{data,rows},i),k)) ->
  Index(plan,t,Source{data,rows},word(Source{data,rows},i),N.key(N.load(rows,i))):
  ((hash,id),found) = pair
  %Equal.sym(Nat,S.cell(S.row_at(rows,i),3n),k,id) :
    Index(plan,t,Source{data,rows},word(Source{data,rows},i),_)
  found

def retained_link(+plan: Plan, +t: Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
                  +old: List<&2,Nat>, +j: Nat,
                  pair: {S.row_at(rows,j) == old : List<&2,Nat>} &
                    Index(plan,t,Source{data,rows},word(Source{data,rows},j),S.cell(old,3n))) ->
  Index(plan,t,Source{data,rows},word(Source{data,rows},j),N.key(N.load(rows,j))):
  (eq,found) = pair
  %Equal.sym(List<&2,Nat>,S.row_at(rows,j),old,eq) :
    Index(plan,t,Source{data,rows},word(Source{data,rows},j),S.cell(_,3n))
  found

# A vacant slot receives the new one-based token number. A hit keeps
# the existing representative. No key is issued for a full table.
def representative(result: Search, i: Nat) -> Nat:
  match result:
    case Hit{rep}:
      rep
    case _:
      i

def identity(+result: Search, +i: Nat, +key: Nat, ok: Issued(result,i,key)) ->
  {key == 1n+representative(result,i) : Nat}:
  match result:
    case Full{}:
      match ok:
    case Hole{slot}:
      Q.identical(key,1n+i,ok)
    case Hit{rep}:
      Q.identical(key,1n+rep,ok)

# Bound the row count from the size of the packed Wasm32 token array.
# Discard four factors of two, leaving two bytes per one-based ID.
def discard(pad: Nat, +n: Nat, +limit: Nat, fits: Z.Below(Nat.add(pad,n),limit)) ->
  Z.Below(n,limit):
  match pad:
    case 0n:
      fits
    case 1n+ +p:
      discard(p,n,limit,B.lower(Nat.add(p,n),limit,fits))

def reduce_stride(k: Nat, +n: Nat, +limit: Nat, fits: Z.Below(B.shift(k,n),limit)) ->
  Z.Below(n,limit):
  match k:
    case 0n:
      fits
    case 1n+ +j:
      +x = B.shift(j,n)
      reduce_stride(j,n,limit,discard(x,x,limit,%Equal.sym(Nat,Nat.add(x,x),Z.twice(x),O.double(x)) : Z.Below(_,limit) fits))

def row_limit(+n: Nat, +k: Nat, fits: Z.Below(Z.twice(n),Z.weight(1n+k))) ->
  Z.Below(n,Z.weight(k)):
  %B.halve(n) : Z.Below(_,Z.weight(k))
  B.halves(Z.twice(n),Z.weight(k),fits)

def packed_limit(+n: Nat, +k: Nat, fits: Z.Below(B.shift(5n,n),Z.weight(1n+k))) ->
  Z.Below(n,Z.weight(k)):
  row_limit(n,k,reduce_stride(4n,Z.twice(n),Z.weight(1n+k),fits))

def least(n: Nat, limit: Nat, fits: Z.Below(n,limit)) -> Z.Below(0n,limit):
  match limit:
    case 0n:
      B.impossible(n,fits)
    case 1n+k:
      Unit{}

def live_key(rows: List<&2,List<&2,Nat>>, +i: Nat, limit: Nat,
             valid: Writable(S.row_at(rows,i)), fits: Z.Below(S.rows(rows),limit)) ->
  Z.Below(1n+i,limit):
  match rows i limit:
    case Nil{} _ _:
      match valid:
    case r <> rest _ 0n:
      match fits:
    case r <> rest 0n 1n+k:
      least(S.rows(rest),k,fits)
    case r <> rest 1n+j 1n+k:
      live_key(rest,j,k,valid,fits)

def ExactKey(+k: Nat, +extra: Nat, +id: Nat) -> Type:
  {B.low(1n+k,id) == id : Nat} &
  {Z.order(Z.high(k,id),False{},id,0n) == GT{} : Cmp} &
  {B.extend(k,extra,id) == id : Nat}

def exact_key(+k: Nat, +extra: Nat, +i: Nat,
              bounds: Z.Below(1n+i,Z.weight(k)) & Z.Below(1n+i,Z.weight(k))) ->
  ExactKey(k,extra,1n+i):
  (width,sign) = bounds
  +x : Nat = 1n+i
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,Z.weight(k)),Z.sign_threshold(k,x)) :
    {B.low(1n+k,x) == x : Nat} & {Z.order(_,False{},x,0n) == GT{} : Cmp} &
    {B.fill(_,1n+k,extra,x) == x : Nat}
  %Equal.sym(Cmp,Nat.cmp(x,Z.weight(k)),LT{},O.less(x,Z.weight(k),sign)) :
    {B.low(1n+k,x) == x : Nat} & {Z.order(Cmp.is_ge(_),False{},x,0n) == GT{} : Cmp} &
    {B.fill(Cmp.is_ge(_),1n+k,extra,x) == x : Nat}
  (B.recover(1n+k,x,C.grow(k,x,width)),{==},{==})

law issued_i32:
  for +rows: List<&2,List<&2,Nat>>
  for +result: Search
  for +i: Nat
  for +id: Nat
  for issued_id: Issued(result,i,id)
  for valid: Writable(S.row_at(rows,representative(result,i)))
  for fits: Z.Below(B.shift(5n,S.rows(rows)),Z.weight(32n))
  {B.low(32n,id) == id : Nat} &
  {Z.compare32(id,0n) == GT{} : Cmp} &
  {B.extend(31n,32n,id) == id : Nat}

def issued_i32(rows,result,i,id,issued_id,valid,fits):
  +rows = rows
  +result = result
  +i = i
  +id = id
  +j = representative(result,i)
  %Equal.sym(Nat,id,1n+j,identity(result,i,id,issued_id)) : ExactKey(31n,32n,_)
  exact_key(31n,32n,j,C.twice(1n+j,Z.weight(31n),
    live_key(rows,j,Z.weight(31n),valid,packed_limit(S.rows(rows),31n,fits))))
