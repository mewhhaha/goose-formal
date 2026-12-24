import Base
import ./BitmapChange.bend as C
import ./BitmapSummary.bend as D
import ./Bits.bend as B
import ./BitmapMath.bend as N
import ./Bounds.bend as A
import ./PairWrites.bend as P
import ./Positive.bend as H
import ./ProbeTable.bend as T
import ./Residue.bend as O
import ./Hash.bend as K
import ./Shift.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as G

# Two arrays grow in loops before both are written. A loop that runs at
# all is a fault here, so a normal result needs both guards to be false.
# The literal k stays a variable, because reducing a product with 64 would
# expand the 64-bit modulus.
def writes(+v: S.Value, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  S.chain(S.update(P.edit(P.Mark{},S.member(v,0n),i,x),v,0n),+r => S.update(P.edit(P.Mark{},S.member(r,1n),j,y),r,1n))

def short(+k: Nat, +v: S.Value, p: S.Policy) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},p,S.word(k),S.length(S.member(v,1n))),S.length(S.member(v,0n)))

def need(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Cmp:
  Z.compare(S.multiply(64n,k,S.rows(ys)),S.rows(xs))

def growing(+k: Nat, +a: Cmp, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  S.bind(S.choose(S.bit(Cmp.is_le(a)),S.Fault{},S.Good{P.owner(xs,ys,rest)}),+v =>
    S.bind(S.choose(short(k,v,p),S.Fault{},v),+v => writes(v,i,j,x,y)))

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  P.guard(Nat.cmp(i,S.rows(xs)),P.guard(Nat.cmp(j,S.rows(ys)),
    S.Good{P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,j,y),rest)}))

def second(+b: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.choose(S.bit(Cmp.is_ge(b)),machine(xs,ys,i,j,x,y,rest),S.Fault{}) ==
   S.bind(S.choose(S.bit(Cmp.is_lt(b)),S.Fault{},S.Good{P.owner(xs,ys,rest)}),+v => writes(v,i,j,x,y)) : S.Value}:
  match b:
    case LT{}: {==}
    case EQ{}: P.mark_machine(xs,ys,i,j,x,y,rest)
    case GT{}: P.mark_machine(xs,ys,i,j,x,y,rest)

# The compiled loops test their guards once and leave.
def first(+k: Nat, +a: Cmp, +m: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) ->
  {S.choose(S.bit(Cmp.is_gt(a)),S.choose(S.bit(Cmp.is_ge(need(k,xs,ys))),machine(xs,ys,i,j,x,y,rest),S.Fault{}),S.Fault{}) ==
   growing(k,a,S.Modulo{m},xs,ys,i,j,x,y,rest) : S.Value}:
  match a:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: second(need(k,xs,ys),xs,ys,i,j,x,y,rest)

# Without growth the result is that of the two writes.
def tried(ok: Bool, t: Nat, n: Nat, +v: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.checked(ok,t),S.word(n)),S.Fault{},v)

def skipped(+k: Nat, +a: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom,
            large: {Cmp.is_le(a) == False{} : Bool}, fit: {S.product_fits(k,S.rows(ys)) == True{} : Bool},
            wide: {Cmp.is_lt(need(k,xs,ys)) == False{} : Bool}) ->
  {growing(k,a,S.Exact{},xs,ys,i,j,x,y,rest) == P.marking(xs,ys,i,j,x,y,rest) : S.Value}:
  +old : S.Value = S.Good{P.owner(xs,ys,rest)}
  +out = P.marking(xs,ys,i,j,x,y,rest)
  +t = S.multiply(64n,k,S.rows(ys))
  %Equal.sym(Bool,Cmp.is_le(a),False{},large) :
    {S.bind(S.choose(S.bit(_),S.Fault{},old),+v => S.bind(S.choose(short(k,v,S.Exact{}),S.Fault{},v),+v => writes(v,i,j,x,y))) == out : S.Value}
  %Equal.sym(Bool,S.product_fits(k,S.rows(ys)),True{},fit) :
    {S.bind(tried(_,t,S.rows(xs),old),+v => writes(v,i,j,x,y)) == out : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(need(k,xs,ys)),False{},wide) : {S.bind(S.choose(S.bit(_),S.Fault{},old),+v => writes(v,i,j,x,y)) == out : S.Value}
  {==}

# Below 2^63 the signed comparison agrees with that of the magnitudes.
def signed(+a: Nat, +b: Nat, p: Z.Below(a,Z.weight(63n)), q: Z.Below(b,Z.weight(63n))) -> {Z.compare(a,b) == Nat.cmp(a,b) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,a),False{},T.sign(63n,a,p)) : {Z.order(_,Z.high(63n,b),a,b) == Nat.cmp(a,b) : Cmp}
  %Equal.sym(Bool,Z.high(63n,b),False{},T.sign(63n,b,q)) : {Z.order(False{},_,a,b) == Nat.cmp(a,b) : Cmp}
  {==}

def two(+g: Nat) -> {Nat.add(g,g) == Z.twice(g) : Nat}:
  match g:
    case 0n: {==}
    case 1n++n:
      %Equal.sym(Nat,Nat.add(n,1n+n),1n+Nat.add(n,n),A.right_succ(n,n)) : {1n+_ == 2n+Z.twice(n) : Nat}
      %two(n) : {2n+Nat.add(n,n) == 2n+_ : Nat}
      {==}

def doubled(n: Nat, +g: Nat) -> {Nat.mul(Z.twice(n),g) == Z.twice(Nat.mul(n,g)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++i:
      +r = Nat.mul(i,g)
      %Equal.sym(Nat,Nat.mul(Z.twice(i),g),Z.twice(r),doubled(i,g)) : {Nat.add(g,Nat.add(g,_)) == Z.twice(Nat.add(g,r)) : Nat}
      %Equal.sym(Nat,Z.twice(Nat.add(g,r)),Nat.add(Z.twice(g),Z.twice(r)),B.twice_add(g,r)) : {Nat.add(g,Nat.add(g,Z.twice(r))) == _ : Nat}
      %two(g) : {Nat.add(g,Nat.add(g,Z.twice(r))) == Nat.add(_,Z.twice(r)) : Nat}
      Equal.sym(Nat,Nat.add(Nat.add(g,g),Z.twice(r)),Nat.add(g,Nat.add(g,Z.twice(r))),B.associate(g,g,Z.twice(r)))

def times(+g: Nat) -> {Nat.mul(64n,g) == B.shift(6n,g) : Nat}:
  %Equal.sym(Nat,Nat.mul(64n,g),Z.twice(Nat.mul(32n,g)),doubled(32n,g)) : {_ == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.mul(32n,g),Z.twice(Nat.mul(16n,g)),doubled(16n,g)) : {Z.twice(_) == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.mul(16n,g),Z.twice(Nat.mul(8n,g)),doubled(8n,g)) : {Z.twice(Z.twice(_)) == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.mul(8n,g),Z.twice(Nat.mul(4n,g)),doubled(4n,g)) : {Z.twice(Z.twice(Z.twice(_))) == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.mul(4n,g),Z.twice(Nat.mul(2n,g)),doubled(2n,g)) : {Z.twice(Z.twice(Z.twice(Z.twice(_)))) == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.mul(2n,g),Z.twice(Nat.mul(1n,g)),doubled(1n,g)) : {Z.twice(Z.twice(Z.twice(Z.twice(Z.twice(_))))) == B.shift(6n,g) : Nat}
  %Equal.sym(Nat,Nat.add(g,0n),g,A.right_zero(g)) : {Z.twice(Z.twice(Z.twice(Z.twice(Z.twice(Z.twice(_)))))) == B.shift(6n,g) : Nat}
  {==}

# A product below 2^63 is exact.
def exact(+k: Nat, +r: Nat, +t: Nat, same: {Nat.mul(k,r) == t : Nat}, small: Z.Below(t,Z.weight(63n))) -> {S.multiply(64n,k,r) == t : Nat}:
  %Equal.sym(Nat,S.multiply(64n,k,r),Nat.mod(Nat.mul(k,r),Z.weight(64n)),K.product(64n,k,r)) : {_ == t : Nat}
  %Equal.sym(Nat,Nat.mul(k,r),t,same) : {Nat.mod(_,Z.weight(64n)) == t : Nat}
  %Equal.sym(Nat,Nat.mod(t,Z.weight(64n)),B.low(64n,t),L.low(64n,t)) : {_ == t : Nat}
  B.recover(64n,t,H.extend(63n,t,small))

def fits(k: Nat, r: Nat, +t: Nat, same: {Nat.mul(k,r) == t : Nat}, small: Z.Below(t,Z.weight(63n)),
         p: {Z.high(63n,k) == False{} : Bool}, q: {Z.high(63n,r) == False{} : Bool}) -> {S.product_fits(k,r) == True{} : Bool}:
  match k r:
    case 0n _: {==}
    case 1n++x 0n: {==}
    case 1n++x 1n++y:
      +b = Z.high(63n,1n+y)
      %Equal.sym(Bool,Z.high(63n,1n+x),False{},p) :
        {S.product_bound(Bool.xor(_,b),Nat.mul(S.absolute(_,1n+x),S.absolute(b,1n+y))) == True{} : Bool}
      %Equal.sym(Bool,b,False{},q) :
        {S.product_bound(Bool.xor(False{},_),Nat.mul(1n+x,S.absolute(_,1n+y))) == True{} : Bool}
      %Equal.sym(Nat,Nat.mul(1n+x,1n+y),t,same) : {S.product_bound(False{},_) == True{} : Bool}
      %Equal.sym(Bool,Z.high(63n,t),False{},T.sign(63n,t,small)) : {Bool.not(_) == True{} : Bool}
      {==}

def irreflexive(n: Nat) -> {Nat.is_lt(n,n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: irreflexive(i)

def beyond(+i: Nat, +n: Nat, lt: C.Less(i,n)) -> {Nat.is_le(n,i) == False{} : Bool}:
  match i n:
    case _ 0n: Empty.absurd({Nat.is_le(0n,i) == False{} : Bool},C.none(i,lt))
    case 0n 1n+m: {==}
    case 1n+j 1n+m: beyond(j,m,lt)

# A table with fewer than 2^32 rows has a nonnegative length.
def short_table(+n: Nat, ok: A.Truth(Bool.not(Z.high(32n,n)))) -> Z.Below(n,Z.weight(32n)):
  O.below(n,Z.weight(32n),%Z.within(32n,n) : A.Truth(_) ok)

def length(+n: Nat, fit: Z.Below(n,Z.weight(32n))) -> Z.Below(n,Z.weight(63n)):
  N.resize(Nat.add(31n,32n),63n,n,{==},H.widen(31n,32n,n,fit))

def groups(+g: Nat, fit: Z.Below(g,Z.weight(32n))) -> Z.Below(B.shift(6n,g),Z.weight(63n)):
  +t = B.shift(6n,g)
  N.resize(Nat.add(25n,38n),63n,t,{==},H.widen(25n,38n,t,
    %A.right_zero(t) : Z.Below(_,Z.weight(38n))
    N.bound(g,0n,fit,Unit{})))

def extent(+n: Nat, ok: {Bool.not(Z.high(32n,n)) == True{} : Bool}) -> Z.Below(n,Z.weight(63n)):
  length(n,short_table(n,D.truth(Bool.not(Z.high(32n,n)),ok)))

def summit(+g: Nat, ok: {Bool.not(Z.high(32n,g)) == True{} : Bool}) -> Z.Below(B.shift(6n,g),Z.weight(63n)):
  groups(g,short_table(g,D.truth(Bool.not(Z.high(32n,g)),ok)))

# The scans' condition bounds both lengths and ties the tables together.
def Parts(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Type:
  {Bool.not(Z.high(32n,S.rows(xs))) == True{} : Bool} &
    ({Bool.not(Z.high(32n,S.rows(ys))) == True{} : Bool} & {S.bitmap_groups(xs,ys,0n) == True{} : Bool})

def parts(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +after: Nat, +ok: {S.bitmap_valid(xs,ys,after) == True{} : Bool}) -> Parts(xs,ys):
  +a = Bool.or(S.negative_equal(0n,after),Bool.not(Z.high(63n,1n+after)))
  +b = Bool.not(Z.high(32n,S.rows(xs)))
  +c = Bool.not(Z.high(32n,S.rows(ys)))
  +d = S.bitmap_words(xs)
  +e = S.bitmap_groups(xs,ys,0n)
  +de = Bool.and(d,e)
  +cde = Bool.and(c,de)
  +sizes = D.yes(Bool.and(b,cde),D.tail(a,Bool.and(b,cde),D.truth(S.bitmap_valid(xs,ys,after),ok)))
  +others = D.yes(cde,D.tail(b,cde,D.truth(Bool.and(b,cde),sizes)))
  (D.yes(b,D.head(b,cde,D.truth(Bool.and(b,cde),sizes))),
   (D.yes(c,D.head(c,de,D.truth(cde,others))),D.yes(e,D.tail(d,e,D.tail(c,de,D.truth(cde,others))))))

# The summary table also holds the summary of every existing word.
def covered(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
            +inside: C.Less(i,S.rows(xs)), all: Parts(xs,ys)) ->
  {Nat.is_lt(P.group(i),S.rows(ys)) == True{} : Bool}:
  (words,(_,summary)) = all
  %Equal.sym(Nat,P.group(i),B.high(6n,i),N.down(i,C.small(xs,i,D.truth(Bool.not(Z.high(32n,S.rows(xs))),words),inside))) :
    {Nat.is_lt(_,S.rows(ys)) == True{} : Bool}
  C.covered(xs,ys,i,summary,inside)

# A word below the length rules out both loops under that condition:
# the word table already holds that word and the summary covers the table.
def still(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom,
         +times: {Nat.mul(k,S.rows(ys)) == B.shift(6n,S.rows(ys)) : Nat}, +positive: {Z.high(63n,k) == False{} : Bool},
         +inside: C.Less(i,S.rows(xs)), +words: {Bool.not(Z.high(32n,S.rows(xs))) == True{} : Bool},
         +room: {Bool.not(Z.high(32n,S.rows(ys))) == True{} : Bool}, +summary: {S.bitmap_groups(xs,ys,0n) == True{} : Bool}) ->
  {growing(k,Z.compare(S.rows(xs),i),S.Exact{},xs,ys,i,j,x,y,rest) == P.marking(xs,ys,i,j,x,y,rest) : S.Value}:
  +n = S.rows(xs)
  +g = S.rows(ys)
  +t = B.shift(6n,g)
  skipped(k,Z.compare(n,i),xs,ys,i,j,x,y,rest,
    (%Equal.sym(Cmp,Z.compare(n,i),Nat.cmp(n,i),signed(n,i,extent(n,words),C.small(xs,i,D.truth(Bool.not(Z.high(32n,n)),words),inside))) : {Cmp.is_le(_) == False{} : Bool}
     beyond(i,n,inside)),
    fits(k,g,t,times,summit(g,room),positive,T.sign(63n,g,extent(g,room))),
    (%Equal.sym(Nat,S.multiply(64n,k,g),t,exact(k,g,t,times,summit(g,room))) : {Cmp.is_lt(Z.compare(_,n)) == False{} : Bool}
     %Equal.sym(Cmp,Z.compare(t,n),Nat.cmp(t,n),signed(t,n,summit(g,room),extent(n,words))) : {Cmp.is_lt(_) == False{} : Bool}
     %D.coverage(xs,ys,g,summary) : {_ == False{} : Bool}
     irreflexive(g)))

def idle(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom,
         times: {Nat.mul(k,S.rows(ys)) == B.shift(6n,S.rows(ys)) : Nat}, positive: {Z.high(63n,k) == False{} : Bool},
         inside: C.Less(i,S.rows(xs)), all: Parts(xs,ys)) ->
  {growing(k,Z.compare(S.rows(xs),i),S.Exact{},xs,ys,i,j,x,y,rest) == P.marking(xs,ys,i,j,x,y,rest) : S.Value}:
  (words,(room,summary)) = all
  still(k,xs,ys,i,j,x,y,rest,times,positive,inside,words,room,summary)

# A call that needs growth has no normal result in the model.
def grown_words() -> {growing(2n,Z.compare(1n,1n),S.Exact{},[[0n]],[[0n]],1n,0n,1n,1n,S.EmptyRecord{}) == S.Fault{} : S.Value}:
  {==}

def grown_groups() -> {growing(2n,Z.compare(3n,1n),S.Exact{},[[0n],[0n],[0n]],[[0n]],1n,0n,1n,1n,S.EmptyRecord{}) == S.Fault{} : S.Value}:
  {==}
