import Base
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
import ./Window.bend as V

# Token spellings are immutable during interning. The two fields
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
