import Base
import ./BitmapMask.bend as H
import ./BitmapMath.bend as N
import ./BitmapSpec.bend as F
import ./BitmapSummary.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Complement.bend as J
import ./Goose.bend as G
import ./Model.bend as M
import ./Positive.bend as P
import ./Residue.bend as R
import ./RowRange.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as U
import ./Trailing.bend as T

# Extract the two table bounds and the exact relation from the entry check.
def small(n: Nat) -> Bool:
  Bool.not(Z.high(32n,n))

def valid(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Bool:
  Bool.and(small(S.rows(xs)),Bool.and(small(S.rows(ys)),Bool.and(S.bitmap_words(xs),S.bitmap_groups(xs,ys,0n))))

def data(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {valid(xs,ys) == True{} : Bool}) ->
  {small(S.rows(xs)) == True{} : Bool}:
  +b = small(S.rows(xs))
  D.yes(b,D.head(b,Bool.and(small(S.rows(ys)),Bool.and(S.bitmap_words(xs),S.bitmap_groups(xs,ys,0n))),
    D.truth(valid(xs,ys),ok)))

def other(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {valid(xs,ys) == True{} : Bool}) ->
  A.Truth(Bool.and(small(S.rows(ys)),Bool.and(S.bitmap_words(xs),S.bitmap_groups(xs,ys,0n)))):
  D.tail(small(S.rows(xs)),Bool.and(small(S.rows(ys)),Bool.and(S.bitmap_words(xs),S.bitmap_groups(xs,ys,0n))),
    D.truth(valid(xs,ys),ok))

def directory(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {valid(xs,ys) == True{} : Bool}) ->
  {small(S.rows(ys)) == True{} : Bool}:
  +b = small(S.rows(ys))
  D.yes(b,D.head(b,Bool.and(S.bitmap_words(xs),S.bitmap_groups(xs,ys,0n)),other(xs,ys,ok)))

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {valid(xs,ys) == True{} : Bool}) ->
  {S.bitmap_words(xs) == True{} : Bool}:
  +a = S.bitmap_words(xs)
  +b = S.bitmap_groups(xs,ys,0n)
  D.yes(a,D.head(a,b,D.tail(small(S.rows(ys)),Bool.and(a,b),other(xs,ys,ok))))

def summary(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ok: {valid(xs,ys) == True{} : Bool}) ->
  {S.bitmap_groups(xs,ys,0n) == True{} : Bool}:
  +a = S.bitmap_words(xs)
  +b = S.bitmap_groups(xs,ys,0n)
  D.yes(b,D.tail(a,b,D.tail(small(S.rows(ys)),Bool.and(a,b),other(xs,ys,ok))))

def bound(+n: Nat,ok: {small(n) == True{} : Bool}) -> Z.Below(n,Z.weight(32n)):
  R.below(n,Z.weight(32n),%Z.within(32n,n) : A.Truth(_) D.truth(small(n),ok))

def fits(+i: Nat,+n: Nat,lt: {Nat.is_lt(i,n) == True{} : Bool},ok: {small(n) == True{} : Bool}) ->
  Z.Below(i,Z.weight(32n)):
  U.grow(i,n,Z.weight(32n),D.below(i,n,lt),A.weaken(n,Z.weight(32n),bound(n,ok)))

# An upper-bound guard excludes all out-of-range loads. Convert its
# signed comparison only after establishing that both inputs fit.
def guard(c: Cmp,body: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(c)),S.boundary(True{},0n),body)

def split(+order: Cmp,+body: S.Value,+answer: S.Atom,
          step: {Cmp.is_lt(order) == True{} : Bool} -> {body == S.Good{answer} : S.Value}) ->
  {guard(order,body) == S.Good{Bool.pick(S.Atom,Cmp.is_lt(order),answer,F.missing())} : S.Value}:
  match order:
    case LT{}: step({==})
    case EQ{}: {==}
    case GT{}: {==}

def check(+i: Nat,+n: Nat,+body: S.Value,+answer: S.Atom,nonneg: Z.Below(i,Z.weight(63n)),
          ok: {small(n) == True{} : Bool},
          step: {Nat.is_lt(i,n) == True{} : Bool} -> {body == S.Good{answer} : S.Value}) ->
  {guard(Z.compare(i,n),body) == S.Good{F.in_table(i,n,answer)} : S.Value}:
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),
    L.same(True{},i,n,nonneg,B.lower(n,Z.weight(63n),N.room(n,bound(n,ok))))) :
    {guard(_,body) == S.Good{F.in_table(i,n,answer)} : S.Value}
  split(Nat.cmp(i,n),body,answer,step)

# The directory test is equivalent to checking the starting data word
# of the group. In particular the exhausted case cannot hide a later hit.
def check_group(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
                +body: S.Value,+answer: S.Atom,fit: Z.Below(g,Z.weight(63n)),
                +ok: {valid(xs,ys) == True{} : Bool},
                step: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool} -> {body == S.Good{answer} : S.Value}) ->
  {guard(Z.compare(g,S.rows(ys)),body) == S.Good{F.available(xs,g,answer)} : S.Value}:
  %D.coverage(xs,ys,g,summary(xs,ys,ok)) :
    {guard(Z.compare(g,S.rows(ys)),body) == S.Good{Bool.pick(S.Atom,_,answer,F.missing())} : S.Value}
  check(g,S.rows(ys),body,answer,fit,directory(xs,ys,ok),step)

def load(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(D.word(xs,i)))

def read(+xs: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {load(xs,i) == S.word(D.word(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {S.within(_,S.word(D.word(xs,i))) == S.word(D.word(xs,i)) : S.Value}
  {==}

def combine(i: S.Value,v: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.binary(S.ShiftLeft{64n},S.Exact{},i,S.word(6n)),S.ctz64(v))

def found(+i: Nat,+v: Nat,a: Z.Below(i,Z.weight(32n)),b: Z.Below(S.trailing(64n,v),64n)) ->
  {combine(S.word(i),S.word(v)) == S.word(D.found(i,v)) : S.Value}:
  N.combine(i,S.trailing(64n,v),a,b)

def leaf(xs: List<&2,List<&2,Nat>>,+i: S.Value) -> S.Value:
  combine(i,S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(0n))))

# Both CTZ results are strictly below 64. The second call uses the
# nonempty data word identified by the first, with its own bounds check.
def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ok: {valid(xs,ys) == True{} : Bool},
             hit: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} & {Nat.is_eq(D.word(xs,i),0n) == False{} : Bool}) ->
  {leaf(xs,S.word(i)) == S.Good{F.leaf(xs,i)} : S.Value}:
  (+inside,nz) = hit
  +n = S.rows(xs)
  +x = D.word(xs,i)
  %Equal.sym(S.Value,load(xs,i),S.word(x),read(xs,i,inside)) :
    {combine(S.word(i),_) == S.Good{F.leaf(xs,i)} : S.Value}
  %T.scan(64n,x) : {combine(S.word(i),S.word(x)) == S.Good{F.at(i,_)} : S.Value}
  found(i,x,fits(i,n,inside,data(xs,ys,ok)),H.bound(64n,x,D.data_fits(xs,i,words(xs,ys,ok),D.below(i,n,inside)),nz))

def hit(+xs: List<&2,List<&2,Nat>>,g: Nat,v: Nat) -> S.Value:
  S.bind(combine(S.word(g),S.word(v)),+i => leaf(xs,i))

def success(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+v: Nat,
            +ok: {valid(xs,ys) == True{} : Bool},inside: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool},
            +offset: {S.trailing(64n,v) == Nat.add(k,T.first(B.skip(k,D.flags(xs,g)))) : Nat},
            zero: {Nat.is_eq(v,0n) == B.uniform(False{},B.skip(k,D.flags(xs,g))) : Bool},
            bit: Z.Below(S.trailing(64n,v),64n),nz: {Nat.is_eq(v,0n) == False{} : Bool}) ->
  {hit(xs,g,v) == S.Good{F.leaf(xs,Nat.add(D.base(g),Nat.add(k,T.first(B.skip(k,D.flags(xs,g))))))} : S.Value}:
  +lt = R.smaller(S.trailing(64n,v),64n,bit)
  +i = D.found(g,v)
  %offset : {hit(xs,g,v) == S.Good{F.leaf(xs,Nat.add(D.base(g),_))} : S.Value}
  %Equal.sym(S.Value,combine(S.word(g),S.word(v)),S.word(i),found(g,v,fits(g,S.rows(ys),inside,directory(xs,ys,ok)),D.below(S.trailing(64n,v),64n,lt))) :
    {S.bind(_,+j => leaf(xs,j)) == S.Good{F.leaf(xs,i)} : S.Value}
  selected(xs,ys,i,ok,D.decompose(xs,i,D.select(xs,g,k,v,offset,zero,D.below(S.trailing(64n,v),64n,lt),nz)))

def choice(+empty: Bool,+yes: S.Value,+no: S.Value,+found: S.Atom,+next: S.Atom,
           on_hit: {empty == False{} : Bool} -> {yes == S.Good{found} : S.Value},
           on_miss: {no == S.Good{next} : S.Value}) ->
  {S.choose(S.bit(Bool.not(empty)),yes,no) == S.Good{Bool.pick(S.Atom,empty,next,found)} : S.Value}:
  match empty:
    case True{}: on_miss
    case False{}: on_hit({==})

def decide(+empty: Bool,+test: Bool,+yes: S.Value,+no: S.Value,+found: S.Atom,+next: S.Atom,
           same: {empty == test : Bool},
           on_hit: {empty == False{} : Bool} -> {yes == S.Good{found} : S.Value},
           on_miss: {no == S.Good{next} : S.Value}) ->
  {S.choose(S.bit(Bool.not(empty)),yes,no) == S.Good{Bool.pick(S.Atom,test,next,found)} : S.Value}:
  %same : {S.choose(S.bit(Bool.not(empty)),yes,no) == S.Good{Bool.pick(S.Atom,_,next,found)} : S.Value}
  choice(empty,yes,no,found,next,on_hit,on_miss)

# Obtain the Lifetimes record from the checked inputs. The loop proof
# reduces the concrete reads in Model.walk with these same field numbers.
def owner(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  G.lookup(C.inputs(xs,ys,0n),0n)

def reload(n: Nat,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: S.Value) -> S.Value:
  S.bind(S.apply(~S.column,S.table(ys),S.apply(~S.pair,g,S.word(0n))),
    +v => M.walk(n,owner(xs,ys),g,v))

def forward(n: Nat,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},g,S.word(S.rows(ys))),S.boundary(True{},0n),reload(n,xs,ys,g))

def advance(n: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,g: Nat) -> S.Value:
  S.bind(L.increment(S.Exact{},g),+i => forward(n,xs,ys,i))

def again(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
          inside: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool},
          rec: {M.walk(n,owner(xs,ys),S.word(g),S.word(D.word(ys,g))) ==
                S.Good{F.scan(n,xs,g,0n)} : S.Value}) ->
  {reload(n,xs,ys,S.word(g)) == S.Good{F.scan(n,xs,g,0n)} : S.Value}:
  %Equal.sym(S.Value,load(ys,g),S.word(D.word(ys,g)),read(ys,g,inside)) :
    {S.bind(_,+v => M.walk(n,owner(xs,ys),S.word(g),v)) == S.Good{F.scan(n,xs,g,0n)} : S.Value}
  rec

def progress(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
             +inside: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool},+ok: {valid(xs,ys) == True{} : Bool},
             rec: {Nat.is_lt(1n+g,S.rows(ys)) == True{} : Bool} ->
               {M.walk(n,owner(xs,ys),S.word(1n+g),S.word(D.word(ys,1n+g))) ==
                S.Good{F.scan(n,xs,1n+g,0n)} : S.Value}) ->
  {advance(n,xs,ys,g) == S.Good{F.available(xs,1n+g,F.scan(n,xs,1n+g,0n))} : S.Value}:
  +limit = S.rows(ys)
  +i : Nat = 1n+g
  +answer = F.scan(n,xs,i,0n)
  %Equal.sym(S.Value,L.increment(S.Exact{},g),S.word(i),N.increment(g,fits(g,limit,inside,directory(xs,ys,ok)))) :
    {S.bind(_,+j => forward(n,xs,ys,j)) == S.Good{F.available(xs,i,answer)} : S.Value}
  check_group(xs,ys,i,reload(n,xs,ys,S.word(i)),answer,N.room(g,fits(g,limit,inside,directory(xs,ys,ok))),ok,
    +past => again(n,xs,ys,i,past,rec(past)))

# The first value v covers the suffix starting at k. An empty suffix
# advances g and uses the whole next group (k = 0) on the backedge.
# The invariant limit <= fuel + g excludes exhaustion at an in-bounds g.
def scan(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+v: Nat,
         +ok: {valid(xs,ys) == True{} : Bool},+inside: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool},
         offset: {S.trailing(64n,v) == Nat.add(k,T.first(B.skip(k,D.flags(xs,g)))) : Nat},
         +zero: {Nat.is_eq(v,0n) == B.uniform(False{},B.skip(k,D.flags(xs,g))) : Bool},
         fit: Z.Below(v,Z.weight(64n)),room: L.enough(n,g,S.rows(ys))) ->
  {M.walk(n,owner(xs,ys),S.word(g),S.word(v)) == S.Good{F.scan(n,xs,g,k)} : S.Value}:
  match n:
    case 0n:
      Empty.absurd({S.Fault{} == S.Good{F.missing()} : S.Value},
        L.impossible(g,S.rows(ys),D.below(g,S.rows(ys),inside),room))
    case 1n++t:
      +i : Nat = 1n+g
      +limit = S.rows(ys)
      +bits = B.skip(k,D.flags(xs,g))
      +next = F.available(xs,i,F.scan(t,xs,i,0n))
      +rel = summary(xs,ys,ok)
      decide(Nat.is_eq(v,0n),B.uniform(False{},bits),hit(xs,g,v),advance(t,xs,ys,g),
        F.leaf(xs,Nat.add(D.base(g),Nat.add(k,T.first(bits)))),next,zero,
        +nz => success(xs,ys,g,k,v,ok,inside,offset,zero,H.bound(64n,v,fit,nz),nz),
        progress(t,xs,ys,g,inside,ok,
          +there => scan(t,xs,ys,i,0n,D.word(ys,i),ok,there,
            D.plain_first(xs,ys,i,rel,D.below(i,limit,there)),
            D.plain_empty(xs,ys,i,rel,D.below(i,limit,there)),
            D.fits(xs,ys,i,rel,D.below(i,limit,there)),L.forward(t,g,limit,room))))

# In both masked loads the shift count is checked before narrowing.
def shifted(value: S.Value,count: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},value,S.binary(S.ShiftLeft{64n},S.Exact{},
    S.boundary(True{},0n),S.apply(~S.narrow,S.word(6n),count)))

def masked(xs: List<&2,List<&2,Nat>>,at: S.Value,i: S.Value) -> S.Value:
  shifted(S.apply(~S.column,S.table(xs),S.apply(~S.pair,at,S.word(0n))),
    S.checked_signed(S.Exact{},6n,S.binary(S.BitAnd{64n},S.Exact{},i,S.word(63n))))

def applied(i: Nat,x: Nat) ->
  {shifted(S.word(x),S.word(B.masked(64n,i,63n))) == S.word(H.clear(64n,B.low(6n,i),x)) : S.Value}:
  %H.machine(i,x) : {shifted(S.word(x),S.word(B.masked(64n,i,63n))) == S.word(_) : S.Value}
  {==}

def validated(+i: Nat) ->
  {S.checked_signed(S.Exact{},6n,S.binary(S.BitAnd{64n},S.Exact{},S.word(i),S.word(63n))) == S.word(B.masked(64n,i,63n)) : S.Value}:
  +n = B.masked(64n,i,63n)
  %T.count(i) : {S.within(Bool.not(_),S.word(n)) == S.word(n) : S.Value}
  {==}

def mask_pair(+x: S.Value,+i: S.Value,+v: Nat,+k: Nat,
              a: {x == S.word(v) : S.Value}, b: {i == S.word(B.masked(64n,k,63n)) : S.Value}) ->
  {shifted(x,i) == S.word(H.clear(64n,B.low(6n,k),v)) : S.Value}:
  %Equal.sym(S.Value,x,S.word(v),a) : {shifted(_,i) == S.word(H.clear(64n,B.low(6n,k),v)) : S.Value}
  %Equal.sym(S.Value,i,S.word(B.masked(64n,k,63n)),b) :
    {shifted(S.word(v),_) == S.word(H.clear(64n,B.low(6n,k),v)) : S.Value}
  applied(k,v)

def mask_read(+xs: List<&2,List<&2,Nat>>,+at: Nat,+i: Nat,inside: {Nat.is_lt(at,S.rows(xs)) == True{} : Bool}) ->
  {masked(xs,S.word(at),S.word(i)) == S.word(H.clear(64n,B.low(6n,i),D.word(xs,at))) : S.Value}:
  +j = S.checked_signed(S.Exact{},6n,S.binary(S.BitAnd{64n},S.Exact{},S.word(i),S.word(63n)))
  Equal.trans(S.Value,masked(xs,S.word(at),S.word(i)),shifted(load(xs,at),j),S.word(H.clear(64n,B.low(6n,i),D.word(xs,at))),{==},
    mask_pair(load(xs,at),j,D.word(xs,at),i,read(xs,at,inside),validated(i)))

def begin(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: S.Value,+g: S.Value) -> S.Value:
  S.bind(masked(ys,g,i),+v => M.walk(1n+S.rows(ys),owner(xs,ys),g,v))

def entered(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+v: Nat,
            +load: S.Value,eq: {load == S.word(v) : S.Value},
            step: {M.walk(n,owner(xs,ys),S.word(g),S.word(v)) == S.Good{F.scan(n,xs,g,k)} : S.Value}) ->
  {S.bind(load,+x => M.walk(n,owner(xs,ys),S.word(g),x)) == S.Good{F.scan(n,xs,g,k)} : S.Value}:
  %Equal.sym(S.Value,load,S.word(v),eq) :
    {S.bind(_,+x => M.walk(n,owner(xs,ys),S.word(g),x)) == S.Good{F.scan(n,xs,g,k)} : S.Value}
  step

def first_group(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+g: Nat,
                +ok: {valid(xs,ys) == True{} : Bool},+inside: {Nat.is_lt(g,S.rows(ys)) == True{} : Bool}) ->
  {begin(xs,ys,S.word(i),S.word(g)) == S.Good{F.scan(1n+S.rows(ys),xs,g,B.low(6n,i))} : S.Value}:
  +n = S.rows(ys)
  +k = B.low(6n,i)
  +v = H.clear(64n,k,D.word(ys,g))
  +rel = summary(xs,ys,ok)
  entered(1n+n,xs,ys,g,k,v,masked(ys,S.word(g),S.word(i)),mask_read(ys,g,i,inside),
    scan(1n+n,xs,ys,g,k,v,ok,inside,
      D.first(xs,ys,g,k,rel,D.below(g,n,inside),B.low_fits(6n,i)),
      D.empty(xs,ys,g,k,rel,D.below(g,n,inside),B.low_fits(6n,i)),
      H.fits(64n,k,D.word(ys,g),J.twice(k,64n,B.low_fits(6n,i))),A.weaken(n,1n+Nat.add(n,g),L.start(n,g))))

def groups(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: S.Value) -> S.Value:
  S.bind(S.apply(~S.shr_signed,i,S.word(6n)),+g =>
    S.choose(S.binary(S.SignedGe{},S.Exact{},g,S.word(S.rows(ys))),S.boundary(True{},0n),begin(xs,ys,i,g)))

def search(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ok: {valid(xs,ys) == True{} : Bool},room: Z.Below(i,Z.weight(63n)) & Z.Below(i,Z.weight(63n))) ->
  {groups(xs,ys,S.word(i)) == S.Good{F.rest(xs,S.rows(ys),i)} : S.Value}:
  (p,q) = room
  +n = S.rows(ys)
  +g = B.high(6n,i)
  +answer = F.scan(1n+n,xs,g,B.low(6n,i))
  %Equal.sym(Nat,S.signed_shift(i,6n),g,N.down(i,p)) :
    {guard(Z.compare(_,n),begin(xs,ys,S.word(i),S.word(_))) == S.Good{F.rest(xs,n,i)} : S.Value}
  check_group(xs,ys,g,begin(xs,ys,S.word(i),S.word(g)),answer,N.quotient(i,q),ok,
    inside => first_group(xs,ys,i,g,ok,inside))

def miss(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: S.Value) -> S.Value:
  S.bind(S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n)),+j => groups(xs,ys,j))

def following(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +ok: {valid(xs,ys) == True{} : Bool},+inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {miss(xs,ys,S.word(i)) == S.Good{F.rest(xs,S.rows(ys),1n+i)} : S.Value}:
  +size = data(xs,ys,ok)
  %Equal.sym(S.Value,L.increment(S.Exact{},i),S.word(1n+i),N.increment(i,fits(i,S.rows(xs),inside,size))) :
    {S.bind(_,+j => groups(xs,ys,j)) == S.Good{F.rest(xs,S.rows(ys),1n+i)} : S.Value}
  search(xs,ys,1n+i,ok,J.twice(1n+i,Z.weight(63n),N.room(i,fits(i,S.rows(xs),inside,size))))

def immediate(+i: Nat,+k: Nat,+v: Nat,+bits: List<&2,Bool>,fit: Z.Below(i,Z.weight(32n)),
              offset: {S.trailing(64n,v) == Nat.add(k,T.first(bits)) : Nat},bit: Z.Below(S.trailing(64n,v),64n)) ->
  {combine(S.word(i),S.word(v)) == S.Good{F.at(i,Nat.add(k,T.first(bits)))} : S.Value}:
  %offset : {combine(S.word(i),S.word(v)) == S.Good{F.at(i,_)} : S.Value}
  found(i,v,fit,bit)

def inspect(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: S.Value,+v: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),combine(i,v),miss(xs,ys,i))

def first_bit(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+v: Nat,
              +ok: {valid(xs,ys) == True{} : Bool},+inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
              offset: {S.trailing(64n,v) == Nat.add(k,T.first(H.tail(64n,k,D.word(xs,i)))) : Nat},
              zero: {Nat.is_eq(v,0n) == B.uniform(False{},H.tail(64n,k,D.word(xs,i))) : Bool},
              fit: Z.Below(v,Z.weight(64n))) ->
  {inspect(xs,ys,S.word(i),S.word(v)) == S.Good{F.initial(xs,S.rows(ys),i,k)} : S.Value}:
  +bits = H.tail(64n,k,D.word(xs,i))
  decide(Nat.is_eq(v,0n),B.uniform(False{},bits),combine(S.word(i),S.word(v)),miss(xs,ys,S.word(i)),
    F.at(i,Nat.add(k,T.first(bits))),F.rest(xs,S.rows(ys),1n+i),zero,
    nz => immediate(i,k,v,bits,fits(i,S.rows(xs),inside,data(xs,ys,ok)),offset,H.bound(64n,v,fit,nz)),
    following(xs,ys,i,ok,inside))

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+v: Nat,
           +load: S.Value,eq: {load == S.word(v) : S.Value},
           step: {inspect(xs,ys,S.word(i),S.word(v)) == S.Good{F.initial(xs,S.rows(ys),i,k)} : S.Value}) ->
  {S.bind(load,+x => inspect(xs,ys,S.word(i),x)) == S.Good{F.initial(xs,S.rows(ys),i,k)} : S.Value}:
  %Equal.sym(S.Value,load,S.word(v),eq) :
    {S.bind(_,+x => inspect(xs,ys,S.word(i),x)) == S.Good{F.initial(xs,S.rows(ys),i,k)} : S.Value}
  step

def initial(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,cell: S.Value,+i: S.Value) -> S.Value:
  S.bind(masked(xs,i,cell),+x => inspect(xs,ys,i,x))

def first_word(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cell: Nat,+i: Nat,
               +ok: {valid(xs,ys) == True{} : Bool},+inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {initial(xs,ys,S.word(cell),S.word(i)) == S.Good{F.initial(xs,S.rows(ys),i,B.low(6n,cell))} : S.Value}:
  +x = D.word(xs,i)
  +k = B.low(6n,cell)
  +v = H.clear(64n,k,x)
  tested(xs,ys,i,k,v,masked(xs,S.word(i),S.word(cell)),mask_read(xs,i,cell,inside),
    first_bit(xs,ys,i,k,v,ok,inside,H.first(64n,k,x,B.low_fits(6n,cell)),H.empty(64n,k,x,B.low_fits(6n,cell)),
      H.fits(64n,k,x,J.twice(k,64n,B.low_fits(6n,cell)))))

def entry(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+cell: S.Value) -> S.Value:
  S.seq(cell,S.bind(S.apply(~S.shr_signed,cell,S.word(6n)),+i =>
    S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(S.rows(xs))),S.boundary(True{},0n),initial(xs,ys,cell,i))))

def start(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cell: Nat,
          +ok: {valid(xs,ys) == True{} : Bool},fit: Z.Below(cell,Z.weight(63n)) & Z.Below(cell,Z.weight(63n))) ->
  {entry(xs,ys,S.word(cell)) == S.Good{F.from_cell(xs,S.rows(ys),cell)} : S.Value}:
  (p,q) = fit
  +i = B.high(6n,cell)
  +n = S.rows(xs)
  +answer = F.initial(xs,S.rows(ys),i,B.low(6n,cell))
  %Equal.sym(Nat,S.signed_shift(cell,6n),i,N.down(cell,p)) :
    {guard(Z.compare(_,n),initial(xs,ys,S.word(cell),S.word(_))) == S.Good{F.from_cell(xs,S.rows(ys),cell)} : S.Value}
  check(i,n,initial(xs,ys,S.word(cell),S.word(i)),answer,N.quotient(cell,q),data(xs,ys,ok),
    inside => first_word(xs,ys,cell,i,ok,inside))

def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+cell: Nat,
           ok: {valid(xs,ys) == True{} : Bool},
           init: {S.calculate_at(63n,S.Plus{},False{},S.Exact{},S.word(after),S.word(1n)) == S.word(cell) : S.Value} &
             Z.Below(cell,Z.weight(63n))) ->
  {entry(xs,ys,L.increment(S.Exact{},after)) == S.Good{F.from_cell(xs,S.rows(ys),cell)} : S.Value}:
  (inc,fit) = init
  %Equal.sym(S.Value,L.increment(S.Exact{},after),S.word(cell),inc) :
    {entry(xs,ys,_) == S.Good{F.from_cell(xs,S.rows(ys),cell)} : S.Value}
  start(xs,ys,cell,ok,J.twice(cell,Z.weight(63n),fit))

def admitted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+x: Nat,
             +ok: {S.bit(S.bitmap_valid(xs,ys,x)) == S.bit(True{}) : S.Value}) ->
  {entry(xs,ys,L.increment(S.Exact{},x)) == S.Good{F.next(xs,ys,x)} : S.Value}:
  +test = S.bit(S.bitmap_valid(xs,ys,x))
  +left = N.valid(x)
  +right = valid(xs,ys)
  answer(xs,ys,x,Bool.pick(Nat,S.negative_equal(0n,x),0n,1n+x),D.yes(right,D.tail(left,right,%Equal.sym(S.Value,test,S.bit(True{}),ok) : P.Assert(_) Unit{})),
    N.start(x,D.head(left,right,%Equal.sym(S.Value,test,S.bit(True{}),ok) : P.Assert(_) Unit{})))

def projected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat) ->
  {M.run(xs,ys,a) == entry(xs,ys,L.increment(S.Exact{},S.bits64(a))) : S.Value}:
  {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,
          ok: {S.bit(S.bitmap_valid(xs,ys,S.bits64(a))) == S.bit(True{}) : S.Value}) ->
  {M.run(xs,ys,a) == S.Good{F.next(xs,ys,S.bits64(a))} : S.Value}:
  +x = S.bits64(a)
  Equal.trans(S.Value,M.run(xs,ys,a),entry(xs,ys,L.increment(S.Exact{},x)),S.Good{F.next(xs,ys,x)},
    projected(xs,ys,a),admitted(xs,ys,x,ok))
