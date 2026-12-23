import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Decimal.bend as D
import ./Enlarge.bend as E
import ./MemoRows.bend as M
import ./PagedMap.bend as P
import ./Residue.bend as R
import ./Revision.bend as V
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Threshold.bend as H

# The state after the store, in natural numbers. An absent page starts
# at the old end of the pool and an existing one where the entry says.
def absent(xs: List<&2,List<&2,Nat>>, b: Nat) -> Bool:
  Z.high(31n,P.entry(xs,b))

def origin(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +b: Nat) -> Nat:
  Bool.pick(Nat,absent(xs,b),S.rows(ys),P.entry(xs,b))

def directory(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +b: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,absent(xs,b),S.replaced(xs,b,0n,S.rows(ys)),xs)

def pages(+size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,absent(xs,b),S.join_rows(ys,S.repeated_cells(size,T.minus())),ys)

def pool(+size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, o: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(pages(size,xs,ys,b),Nat.add(origin(xs,ys,b),o),0n,v)

def sums(+k: Nat, +n: Nat, +o: Nat, p: Z.Below(n,Z.weight(k)), q: Z.Below(o,Z.weight(k))) ->
  Z.Below(Nat.add(n,o),Z.weight(1n+k)):
  +w = Z.weight(k)
  %O.halves(k) : Z.Below(Nat.add(n,o),_)
  H.grow(Nat.add(n,o),Nat.add(n,w),Nat.add(w,w),A.offset_below(n,o,w,q),
    A.weaken(Nat.add(n,w),Nat.add(w,w),%A.swap(w,n) : Z.Below(_,Nat.add(w,w)) A.offset_below(w,n,w,p)))

def short(n: Nat, k: Nat) -> {S.shortfall(n,Nat.add(n,k)) == k : Nat}:
  match n k:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+m j: short(m,j)

def inside(+n: Nat, +a: Nat, +b: Nat, p: Z.Below(a,b)) -> {Nat.is_lt(Nat.add(n,a),Nat.add(n,b)) == True{} : Bool}:
  R.smaller(Nat.add(n,a),Nat.add(n,b),A.offset_below(n,a,b,p))

def opened(+b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def clear(+k: Nat, +x: Nat, p: Z.Below(x,Z.weight(k))) -> {Z.high(k,x) == False{} : Bool}:
  opened(Z.high(k,x),Equal.trans(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),True{},Z.within(k,x),R.smaller(x,Z.weight(k),p)))

# Two words below 2^k have an exact sum below 2^(k+1).
def plain(+k: Nat, +extra: Nat, +x: Nat, +y: Nat, lx: {Z.high(k,x) == False{} : Bool}, ly: {Z.high(k,y) == False{} : Bool}) ->
  {S.calculate_at(Nat.add(extra,1n+k),S.Plus{},False{},S.Exact{},S.word(x),S.word(y)) == S.word(Nat.add(x,y)) : S.Value}:
  D.add_exact(1n+k,extra,x,y,sums(k,x,y,E.below(k,x,lx),E.below(k,y,ly)))

def room(+k: Nat, +x: Nat, +y: Nat, lx: {Z.high(k,x) == False{} : Bool}, ly: {Z.high(k,y) == False{} : Bool}) ->
  {Z.high(1n+k,Nat.add(x,y)) == False{} : Bool}:
  clear(1n+k,Nat.add(x,y),sums(k,x,y,E.below(k,x,lx),E.below(k,y,ly)))

def fit(+n: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,n)),n)

def narrow(+n: Nat, +small: {Z.high(31n,n) == False{} : Bool}) -> {S.cast32(S.Exact{},S.word(n)) == S.word(n) : S.Value}:
  %Equal.sym(Nat,B.low(32n,n),n,E.bits(32n,n,E.next(31n,n,small))) : {S.within(Bool.or(Bool.not(Z.high(31n,n)),fit(n)),S.word(_)) == S.word(n) : S.Value}
  %Equal.sym(Bool,Z.high(31n,n),False{},small) : {S.within(Bool.or(Bool.not(_),fit(n)),S.word(n)) == S.word(n) : S.Value}
    {==}

def natural(t: Nat) -> {Nat.is_lt(t,0n) == False{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+n: {==}

def signed(+neg: Bool, +x: Nat) -> {Cmp.is_lt(Z.order(neg,False{},x,0n)) == neg : Bool}:
  match neg:
    case True{}: {==}
    case False{}: natural(x)

# The sign test on the widened entry is bit 31 of the stored word.
def negative(+c: Nat) -> {Cmp.is_lt(Z.compare(B.extend(31n,32n,c),0n)) == Z.high(31n,c) : Bool}:
  +off = B.extend(31n,32n,c)
  %A.extension_sign(31n,32n,c) : {Cmp.is_lt(Z.compare(off,0n)) == _ : Bool}
  signed(Z.high(63n,off),off)

def positive(+c: Nat, +small: {Z.high(31n,c) == False{} : Bool}) -> {B.extend(31n,32n,c) == c : Nat}:
  %Equal.sym(Bool,Z.high(31n,c),False{},small) : {B.fill(_,32n,32n,c) == c : Nat}
    {==}

def grows(+n: Nat, +k: Nat) -> {Nat.is_lt(n,Nat.add(n,1n+k)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+m:
      +m = m
      grows(m,k)

def widened(+ys: List<&2,List<&2,Nat>>, +k: Nat) ->
  {S.rows(S.join_rows(ys,S.repeated_cells(k,T.minus()))) == Nat.add(S.rows(ys),k) : Nat}:
  Equal.trans(Nat,S.rows(S.join_rows(ys,S.repeated_cells(k,T.minus()))),Nat.add(S.rows(ys),S.rows(S.repeated_cells(k,T.minus()))),
    Nat.add(S.rows(ys),k),E.joined(ys,S.repeated_cells(k,T.minus())),
    %Equal.sym(Nat,S.rows(S.repeated_cells(k,T.minus())),k,E.repeated(k,T.minus())) : {Nat.add(S.rows(ys),_) == Nat.add(S.rows(ys),k) : Nat}
      {==})

# The first store in a page. The size stays symbolic, so no check has to
# count 1024 slots.
def fresh(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +k: Nat,
          +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
          +size: {Z.high(31n,k) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),k)) == True{} : Bool}, +slot: {Z.high(31n,o) == False{} : Bool},
          +within: {Nat.is_lt(Nat.add(S.rows(ys),o),Nat.add(S.rows(ys),k)) == True{} : Bool}) ->
  {P.allocate(side,xs,ys,b,S.cast32(S.Exact{},S.word(S.rows(ys))),P.plus(S.Exact{},S.word(S.rows(ys)),k),
     P.plus(S.Exact{},S.word(S.rows(ys)),o),S.word(v)) ==
   P.record(side,S.replaced(xs,b,0n,S.rows(ys)),
     S.replaced(S.join_rows(ys,S.repeated_cells(k,T.minus())),Nat.add(S.rows(ys),o),0n,v)) : S.Value}:
  +n = S.rows(ys)
  +t = Nat.add(n,k)
  +at = Nat.add(n,o)
  +zs = S.replaced(xs,b,0n,n)
  +rows = S.join_rows(ys,S.repeated_cells(k,T.minus()))
  +goal = P.record(side,zs,S.replaced(rows,at,0n,v))
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(n)),S.word(n),narrow(n,small)) :
    {P.allocate(side,xs,ys,b,_,P.plus(S.Exact{},S.word(n),k),P.plus(S.Exact{},S.word(n),o),S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,P.plus(S.Exact{},S.word(n),k),S.word(t),plain(31n,31n,n,k,small,size)) :
    {P.allocate(side,xs,ys,b,S.word(n),_,P.plus(S.Exact{},S.word(n),o),S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,P.plus(S.Exact{},S.word(n),o),S.word(at),plain(31n,31n,n,o,small,slot)) :
    {P.allocate(side,xs,ys,b,S.word(n),S.word(t),_,S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,P.allocate(side,xs,ys,b,S.word(n),S.word(t),S.word(at),S.word(v)),
    S.choose(S.bit(S.enlarges(n,t)),P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{}),
    P.allocated(side,xs,ys,b,n,t,S.word(at),S.word(v),ok)) : {_ == goal : S.Value}
  %Equal.sym(Bool,Z.high(32n,t),False{},room(31n,n,k,small,size)) :
    {S.choose(S.bit(Bool.and(Bool.not(_),Nat.is_lt(n,t))),P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{}) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(n,t),True{},more) :
    {S.choose(S.bit(_),P.place(side,P.record(side,zs,P.larger(ys,t)),S.word(at),S.word(v)),S.Fault{}) == goal : S.Value}
  %Equal.sym(Nat,S.shortfall(n,t),k,short(n,k)) :
    {P.place(side,P.record(side,zs,S.join_rows(ys,S.repeated_cells(_,T.minus()))),S.word(at),S.word(v)) == goal : S.Value}
    P.saved(side,zs,rows,at,v,%Equal.sym(Nat,S.rows(rows),t,widened(ys,k)) : {Nat.is_lt(at,_) == True{} : Bool} within)

def Reach(+gone: Bool, +c: Nat, +n: Nat, +o: Nat) -> Data:
  {Bool.or(gone,Nat.is_lt(Nat.add(c,o),n)) == True{} : Bool}

def branch(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +k: Nat, +gone: Bool,
           +same: {absent(xs,b) == gone : Bool},
           +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
           +size: {Z.high(31n,k) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),k)) == True{} : Bool}, +slot: {Z.high(31n,o) == False{} : Bool},
           +within: {Nat.is_lt(Nat.add(S.rows(ys),o),Nat.add(S.rows(ys),k)) == True{} : Bool},
           +reach: Reach(gone,P.entry(xs,b),S.rows(ys),o)) ->
  {S.choose(S.bit(gone),
     P.allocate(side,xs,ys,b,S.cast32(S.Exact{},S.word(S.rows(ys))),P.plus(S.Exact{},S.word(S.rows(ys)),k),
       P.plus(S.Exact{},S.word(S.rows(ys)),o),S.word(v)),
     P.place(side,P.record(side,xs,ys),P.plus(S.Exact{},S.word(P.offset(xs,b)),o),S.word(v))) ==
   P.record(side,Bool.pick(List<&2,List<&2,Nat>>,gone,S.replaced(xs,b,0n,S.rows(ys)),xs),
     S.replaced(Bool.pick(List<&2,List<&2,Nat>>,gone,S.join_rows(ys,S.repeated_cells(k,T.minus())),ys),
       Nat.add(Bool.pick(Nat,gone,S.rows(ys),P.entry(xs,b)),o),0n,v)) : S.Value}:
  match gone:
    case True{}: fresh(side,xs,ys,b,o,v,k,ok,small,size,more,slot,within)
    case False{}:
      +c = P.entry(xs,b)
      +goal = P.record(side,xs,S.replaced(ys,Nat.add(c,o),0n,v))
      %Equal.sym(Nat,P.offset(xs,b),c,positive(c,same)) :
        {P.place(side,P.record(side,xs,ys),P.plus(S.Exact{},S.word(_),o),S.word(v)) == goal : S.Value}
      %Equal.sym(S.Value,P.plus(S.Exact{},S.word(c),o),S.word(Nat.add(c,o)),plain(31n,31n,c,o,same,slot)) :
        {P.place(side,P.record(side,xs,ys),_,S.word(v)) == goal : S.Value}
        P.saved(side,xs,ys,Nat.add(c,o),v,reach)

def under(+o: Nat, +w: Nat, ok: {Nat.is_lt(o,w) == True{} : Bool}) -> Z.Below(o,w):
  R.below(o,w,%Equal.sym(Bool,Nat.is_lt(o,w),True{},ok) : A.Truth(_) Unit{})

# The checked source run stores the value under exactly this key.
def result(+size: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat,
           +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
           +wide: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),size)) == True{} : Bool},
           +low: {Z.high(31n,o) == False{} : Bool}, +slot: {Nat.is_lt(o,size) == True{} : Bool}, +reach: Reach(absent(xs,b),P.entry(xs,b),S.rows(ys),o)) ->
  {P.source(size,S.Exact{},side,xs,ys,b,o,S.word(v)) == P.record(side,directory(xs,ys,b),pool(size,xs,ys,b,o,v)) : S.Value}:
  +goal = P.record(side,directory(xs,ys,b),pool(size,xs,ys,b,o,v))
  +c = P.entry(xs,b)
  %Equal.sym(Bool,Nat.is_lt(b,S.rows(xs)),True{},ok) :
    {S.bind(S.widen32(S.within(_,S.word(c))), +off => P.selected(size,S.Exact{},side,xs,ys,b,o,S.word(v),off)) == goal : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(P.offset(xs,b),0n)),absent(xs,b),negative(c)) :
    {S.choose(S.bit(_),
       P.allocate(side,xs,ys,b,S.cast32(S.Exact{},S.word(S.rows(ys))),P.plus(S.Exact{},S.word(S.rows(ys)),size),
         P.plus(S.Exact{},S.word(S.rows(ys)),o),S.word(v)),
       P.place(side,P.record(side,xs,ys),P.plus(S.Exact{},S.word(P.offset(xs,b)),o),S.word(v))) == goal : S.Value}
    branch(side,xs,ys,b,o,v,size,absent(xs,b),{==},ok,small,wide,more,low,inside(S.rows(ys),o,size,under(o,size,slot)),reach)

# life_paged_get answers none, which is -1, for a key without a page. The
# caller names that value, because a literal -1 cannot be expanded here.
def loaded(+ys: List<&2,List<&2,Nat>>, +at: Nat) -> S.Value:
  S.within(Nat.is_lt(at,S.rows(ys)),S.word(B.extend(31n,32n,S.cell(S.row_at(ys,at),0n))))

def lookup(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat) -> S.Value:
  Bool.pick(S.Value,Nat.is_lt(b,S.rows(xs)),
    Bool.pick(S.Value,absent(xs,b),none,loaded(ys,Nat.add(P.entry(xs,b),o))),none)

def present(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +c: Nat,
            ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +at: {P.entry(xs,b) == c : Nat}, small: {Z.high(31n,c) == False{} : Bool}) ->
  {lookup(none,xs,ys,b,o) == loaded(ys,Nat.add(c,o)) : S.Value}:
  +goal = loaded(ys,Nat.add(c,o))
  %Equal.sym(Bool,Nat.is_lt(b,S.rows(xs)),True{},ok) :
    {Bool.pick(S.Value,_,Bool.pick(S.Value,absent(xs,b),none,loaded(ys,Nat.add(P.entry(xs,b),o))),none) == goal : S.Value}
  %Equal.sym(Nat,P.entry(xs,b),c,at) :
    {Bool.pick(S.Value,Z.high(31n,_),none,loaded(ys,Nat.add(_,o))) == goal : S.Value}
  %Equal.sym(Bool,Z.high(31n,c),False{},small) : {Bool.pick(S.Value,_,none,goal) == goal : S.Value}
    {==}

def written(+ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat, +ok: {Nat.is_lt(at,S.rows(ys)) == True{} : Bool}) ->
  {loaded(S.replaced(ys,at,0n,v),at) == S.word(B.extend(31n,32n,v)) : S.Value}:
  +zs = S.replaced(ys,at,0n,v)
  +x = S.cell(S.row_at(zs,at),0n)
  %Equal.sym(Bool,Nat.is_lt(at,S.rows(zs)),True{},V.length(ys,at,0n,v,ok)) :
    {S.within(_,S.word(B.extend(31n,32n,x))) == S.word(B.extend(31n,32n,v)) : S.Value}
  %Equal.sym(Nat,x,v,V.read(ys,at,0n,v,V.active(Nat.is_lt(at,S.rows(ys)),ok))) :
    {S.word(B.extend(31n,32n,_)) == S.word(B.extend(31n,32n,v)) : S.Value}
    {==}

def linked(+xs: List<&2,List<&2,Nat>>, +b: Nat, +n: Nat, +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}) ->
  {P.entry(S.replaced(xs,b,0n,n),b) == n : Nat}:
  V.read(xs,b,0n,n,V.active(Nat.is_lt(b,S.rows(xs)),ok))

def found_in(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +k: Nat, +gone: Bool,
             +same: {absent(xs,b) == gone : Bool},
             +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
             +within: {Nat.is_lt(Nat.add(S.rows(ys),o),Nat.add(S.rows(ys),k)) == True{} : Bool},
             +reach: Reach(gone,P.entry(xs,b),S.rows(ys),o)) ->
  {lookup(none,Bool.pick(List<&2,List<&2,Nat>>,gone,S.replaced(xs,b,0n,S.rows(ys)),xs),
     S.replaced(Bool.pick(List<&2,List<&2,Nat>>,gone,S.join_rows(ys,S.repeated_cells(k,T.minus())),ys),
       Nat.add(Bool.pick(Nat,gone,S.rows(ys),P.entry(xs,b)),o),0n,v),b,o) == S.word(B.extend(31n,32n,v)) : S.Value}:
  match gone:
    case True{}:
      +n = S.rows(ys)
      +zs = S.replaced(xs,b,0n,n)
      +rows = S.join_rows(ys,S.repeated_cells(k,T.minus()))
      +at = Nat.add(n,o)
      Equal.trans(S.Value,lookup(none,zs,S.replaced(rows,at,0n,v),b,o),loaded(S.replaced(rows,at,0n,v),at),S.word(B.extend(31n,32n,v)),
        present(none,zs,S.replaced(rows,at,0n,v),b,o,n,V.length(xs,b,0n,n,ok),linked(xs,b,n,ok),small),
        written(rows,at,v,%Equal.sym(Nat,S.rows(rows),Nat.add(n,k),widened(ys,k)) : {Nat.is_lt(at,_) == True{} : Bool} within))
    case False{}:
      +c = P.entry(xs,b)
      +at = Nat.add(c,o)
      Equal.trans(S.Value,lookup(none,xs,S.replaced(ys,at,0n,v),b,o),loaded(S.replaced(ys,at,0n,v),at),S.word(B.extend(31n,32n,v)),
        present(none,xs,S.replaced(ys,at,0n,v),b,o,c,ok,{==},same),written(ys,at,v,reach))

# Looking the key up again gives the value that was just stored.
def found(+none: S.Value, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat,
          +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
          +slot: {Nat.is_lt(o,size) == True{} : Bool}, +reach: Reach(absent(xs,b),P.entry(xs,b),S.rows(ys),o)) ->
  {lookup(none,directory(xs,ys,b),pool(size,xs,ys,b,o,v),b,o) == S.word(B.extend(31n,32n,v)) : S.Value}:
  found_in(none,xs,ys,b,o,v,size,absent(xs,b),{==},ok,small,inside(S.rows(ys),o,size,under(o,size,slot)),reach)

# The rest of the file shows that a store leaves the other keys alone.
def untouched(+ys: List<&2,List<&2,Nat>>, +at: Nat, +v: Nat, +j: Nat, apart: {Nat.is_eq(at,j) == False{} : Bool}) ->
  {loaded(S.replaced(ys,at,0n,v),j) == loaded(ys,j) : S.Value}:
  +zs = S.replaced(ys,at,0n,v)
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),M.length(ys,at,0n,v)) :
    {S.within(Nat.is_lt(j,_),S.word(B.extend(31n,32n,S.cell(S.row_at(zs,j),0n)))) == loaded(ys,j) : S.Value}
  %Equal.sym(List<&2,Nat>,S.row_at(zs,j),S.row_at(ys,j),T.other_row(ys,at,j,0n,v,apart)) :
    {S.within(Nat.is_lt(j,S.rows(ys)),S.word(B.extend(31n,32n,S.cell(_,0n)))) == loaded(ys,j) : S.Value}
    {==}

def ahead(j: Nat, n: Nat, k: Nat, ok: {Nat.is_lt(j,n) == True{} : Bool}) -> {Nat.is_lt(j,Nat.add(n,k)) == True{} : Bool}:
  match j n:
    case 0n 0n: Empty.absurd({Nat.is_lt(0n,k) == True{} : Bool},E.conflict(ok))
    case 0n 1n+m: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_lt(1n+i,k) == True{} : Bool},E.conflict(ok))
    case 1n+i 1n+m: ahead(i,m,k,ok)

def past(n: Nat, o: Nat, j: Nat, ok: {Nat.is_lt(j,n) == True{} : Bool}) -> {Nat.is_eq(Nat.add(n,o),j) == False{} : Bool}:
  match n j:
    case 0n 0n: Empty.absurd({Nat.is_eq(o,0n) == False{} : Bool},E.conflict(ok))
    case 0n 1n+i: Empty.absurd({Nat.is_eq(o,1n+i) == False{} : Bool},E.conflict(ok))
    case 1n+m 0n: {==}
    case 1n+m 1n+i: past(m,o,i,ok)

def shared(n: Nat, +o: Nat, +j: Nat) -> {Nat.is_eq(Nat.add(n,o),Nat.add(n,j)) == Nat.is_eq(o,j) : Bool}:
  match n:
    case 0n: {==}
    case 1n+m: shared(m,o,j)

def after(n: Nat, +j: Nat) -> {Nat.is_lt(Nat.add(n,j),n) == False{} : Bool}:
  match n:
    case 0n: natural(j)
    case 1n+m: after(m,j)

# An appended page does not change the old slots.
def appended(+ys: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat, +ok: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}) ->
  {loaded(S.join_rows(ys,S.repeated_cells(k,T.minus())),j) == loaded(ys,j) : S.Value}:
  +rows = S.join_rows(ys,S.repeated_cells(k,T.minus()))
  %Equal.sym(Nat,S.rows(rows),Nat.add(S.rows(ys),k),widened(ys,k)) :
    {S.within(Nat.is_lt(j,_),S.word(B.extend(31n,32n,S.cell(S.row_at(rows,j),0n)))) == loaded(ys,j) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,Nat.add(S.rows(ys),k)),True{},ahead(j,S.rows(ys),k,ok)) :
    {S.within(_,S.word(B.extend(31n,32n,S.cell(S.row_at(rows,j),0n)))) == loaded(ys,j) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},ok) :
    {S.word(B.extend(31n,32n,S.cell(S.row_at(rows,j),0n))) == S.within(_,S.word(B.extend(31n,32n,S.cell(S.row_at(ys,j),0n)))) : S.Value}
  %Equal.sym(List<&2,Nat>,S.row_at(rows,j),S.row_at(ys,j),T.joined_row(ys,S.repeated_cells(k,T.minus()),j,ok)) :
    {S.word(B.extend(31n,32n,S.cell(_,0n))) == S.word(B.extend(31n,32n,S.cell(S.row_at(ys,j),0n))) : S.Value}
    {==}

def blank(+cells: List<&2,S.Cell>) -> S.Value:
  S.word(B.extend(31n,32n,S.cell(S.materialize(cells),0n)))

# Each new slot holds the fill value.
def unused(+cells: List<&2,S.Cell>, +ys: List<&2,List<&2,Nat>>, +k: Nat, +o: Nat, +ok: {Nat.is_lt(Nat.add(S.rows(ys),o),Nat.add(S.rows(ys),k)) == True{} : Bool},
           size: {S.rows(S.join_rows(ys,S.repeated_cells(k,cells))) == Nat.add(S.rows(ys),k) : Nat}) ->
  {loaded(S.join_rows(ys,S.repeated_cells(k,cells)),Nat.add(S.rows(ys),o)) == blank(cells) : S.Value}:
  +n = S.rows(ys)
  +rows = S.join_rows(ys,S.repeated_cells(k,cells))
  +at = Nat.add(n,o)
  +row : {S.row_at(rows,at) == S.materialize(cells) : List<&2,Nat>} =
    %short(n,k) : {S.row_at(S.join_rows(ys,S.repeated_cells(_,cells)),at) == S.materialize(cells) : List<&2,Nat>}
      T.suffix(ys,at,Nat.add(n,k),cells,after(n,o),ok)
  %Equal.sym(Nat,S.rows(rows),Nat.add(n,k),size) :
    {S.within(Nat.is_lt(at,_),S.word(B.extend(31n,32n,S.cell(S.row_at(rows,at),0n)))) == blank(cells) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(at,Nat.add(n,k)),True{},ok) :
    {S.within(_,S.word(B.extend(31n,32n,S.cell(S.row_at(rows,at),0n)))) == blank(cells) : S.Value}
  %Equal.sym(List<&2,Nat>,S.row_at(rows,at),S.materialize(cells),row) :
    {S.word(B.extend(31n,32n,S.cell(_,0n))) == blank(cells) : S.Value}
    {==}

def skipped(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +n: Nat, +c: Nat, +o: Nat,
            +apart: {Nat.is_eq(b,c) == False{} : Bool}) ->
  {lookup(none,S.replaced(xs,b,0n,n),ys,c,o) == lookup(none,xs,ys,c,o) : S.Value}:
  +zs = S.replaced(xs,b,0n,n)
  +goal = lookup(none,xs,ys,c,o)
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),M.length(xs,b,0n,n)) :
    {Bool.pick(S.Value,Nat.is_lt(c,_),Bool.pick(S.Value,absent(zs,c),none,loaded(ys,Nat.add(P.entry(zs,c),o))),none) == goal : S.Value}
  %Equal.sym(List<&2,Nat>,S.row_at(zs,c),S.row_at(xs,c),T.other_row(xs,b,c,0n,n,apart)) :
    {Bool.pick(S.Value,Nat.is_lt(c,S.rows(xs)),Bool.pick(S.Value,Z.high(31n,S.cell(_,0n)),none,loaded(ys,Nat.add(S.cell(_,0n),o))),none) == goal : S.Value}
    {==}

def resolved(+none: S.Value, +here: Bool, +gone: Bool, +x: S.Value, +y: S.Value, same: {gone == False{} : Bool} -> {x == y : S.Value}) ->
  {Bool.pick(S.Value,here,Bool.pick(S.Value,gone,none,x),none) == Bool.pick(S.Value,here,Bool.pick(S.Value,gone,none,y),none) : S.Value}:
  match here gone:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}: same({==})

# Two keys with different pages stay apart when neither page overlaps.
def separate(+gone: Bool, +there: Bool, +at: Nat, +j: Nat, +n: Nat) -> Bool:
  Bool.or(there,Bool.and(Nat.is_lt(j,n),Bool.or(gone,Bool.not(Nat.is_eq(at,j)))))

def pair(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool},E.conflict(ok))
    case False{} True{}: Empty.absurd({False{} == True{} : Bool} & {True{} == True{} : Bool},E.conflict(ok))
    case False{} False{}: Empty.absurd({False{} == True{} : Bool} & {False{} == True{} : Bool},E.conflict(ok))

def fixed_page(+gone: Bool, +there: Bool, +at: Nat, +j: Nat, +n: Nat, here: {there == False{} : Bool},
               ok: {separate(gone,there,at,j,n) == True{} : Bool}) ->
  {Nat.is_lt(j,n) == True{} : Bool} & {Bool.or(gone,Bool.not(Nat.is_eq(at,j))) == True{} : Bool}:
  match there:
    case False{}: pair(Nat.is_lt(j,n),Bool.or(gone,Bool.not(Nat.is_eq(at,j))),ok)
    case True{}: Empty.absurd({Nat.is_lt(j,n) == True{} : Bool} & {Bool.or(gone,Bool.not(Nat.is_eq(at,j))) == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},here)))

def old_at(+gone: Bool, +ys: List<&2,List<&2,Nat>>, +k: Nat, +c: Nat, +o: Nat, +v: Nat, +j: Nat,
           +inside: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}, apart: {Bool.or(gone,Bool.not(Nat.is_eq(Nat.add(c,o),j))) == True{} : Bool}) ->
  {loaded(S.replaced(Bool.pick(List<&2,List<&2,Nat>>,gone,S.join_rows(ys,S.repeated_cells(k,T.minus())),ys),
     Nat.add(Bool.pick(Nat,gone,S.rows(ys),c),o),0n,v),j) == loaded(ys,j) : S.Value}:
  match gone:
    case True{}:
      +n = S.rows(ys)
      +rows = S.join_rows(ys,S.repeated_cells(k,T.minus()))
      Equal.trans(S.Value,loaded(S.replaced(rows,Nat.add(n,o),0n,v),j),loaded(rows,j),loaded(ys,j),
        untouched(rows,Nat.add(n,o),v,j,past(n,o,j,inside)),appended(ys,k,j,inside))
    case False{}: untouched(ys,Nat.add(c,o),v,j,opened(Nat.is_eq(Nat.add(c,o),j),apart))

def old_slot(+gone: Bool, +ys: List<&2,List<&2,Nat>>, +k: Nat, +c: Nat, +o: Nat, +v: Nat, +j: Nat,
             facts: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} & {Bool.or(gone,Bool.not(Nat.is_eq(Nat.add(c,o),j))) == True{} : Bool}) ->
  {loaded(S.replaced(Bool.pick(List<&2,List<&2,Nat>>,gone,S.join_rows(ys,S.repeated_cells(k,T.minus())),ys),
     Nat.add(Bool.pick(Nat,gone,S.rows(ys),c),o),0n,v),j) == loaded(ys,j) : S.Value}:
  (inside,apart) = facts
  old_at(gone,ys,k,c,o,v,j,inside,apart)

def renamed(+none: S.Value, +gone: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +n: Nat, +c: Nat, +o: Nat,
            +apart: {Nat.is_eq(b,c) == False{} : Bool}) ->
  {lookup(none,Bool.pick(List<&2,List<&2,Nat>>,gone,S.replaced(xs,b,0n,n),xs),ys,c,o) == lookup(none,xs,ys,c,o) : S.Value}:
  match gone:
    case True{}: skipped(none,xs,ys,b,n,c,o,apart)
    case False{}: {==}

# A key in another page keeps its answer.
def elsewhere(+none: S.Value, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +c: Nat, +j: Nat,
              +apart: {Nat.is_eq(b,c) == False{} : Bool},
              +ok: {separate(absent(xs,b),absent(xs,c),Nat.add(P.entry(xs,b),o),Nat.add(P.entry(xs,c),j),S.rows(ys)) == True{} : Bool}) ->
  {lookup(none,directory(xs,ys,b),pool(size,xs,ys,b,o,v),c,j) == lookup(none,xs,ys,c,j) : S.Value}:
  +zs = pool(size,xs,ys,b,o,v)
  +at = Nat.add(P.entry(xs,b),o)
  +to = Nat.add(P.entry(xs,c),j)
  Equal.trans(S.Value,lookup(none,directory(xs,ys,b),zs,c,j),lookup(none,xs,zs,c,j),lookup(none,xs,ys,c,j),
    renamed(none,absent(xs,b),xs,zs,b,S.rows(ys),c,j,apart),
    resolved(none,Nat.is_lt(c,S.rows(xs)),absent(xs,c),loaded(zs,to),loaded(ys,to),
      here => old_slot(absent(xs,b),ys,size,P.entry(xs,b),o,v,to,fixed_page(absent(xs,b),absent(xs,c),at,to,S.rows(ys),here,ok))))

def empty(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat,
          ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, gone: {absent(xs,b) == True{} : Bool}) ->
  {lookup(none,xs,ys,b,o) == none : S.Value}:
  +rest = loaded(ys,Nat.add(P.entry(xs,b),o))
  %Equal.sym(Bool,Nat.is_lt(b,S.rows(xs)),True{},ok) :
    {Bool.pick(S.Value,_,Bool.pick(S.Value,absent(xs,b),none,rest),none) == none : S.Value}
  %Equal.sym(Bool,absent(xs,b),True{},gone) : {Bool.pick(S.Value,_,none,rest) == none : S.Value}
    {==}

def sibling_in(+none: S.Value, +cells: List<&2,S.Cell>, +gone: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +j: Nat, +k: Nat,
               +same: {absent(xs,b) == gone : Bool}, +fill: {blank(cells) == none : S.Value},
               +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
               +within: {Nat.is_lt(Nat.add(S.rows(ys),j),Nat.add(S.rows(ys),k)) == True{} : Bool},
               +size: {S.rows(S.join_rows(ys,S.repeated_cells(k,cells))) == Nat.add(S.rows(ys),k) : Nat},
               +apart: {Nat.is_eq(o,j) == False{} : Bool}) ->
  {lookup(none,Bool.pick(List<&2,List<&2,Nat>>,gone,S.replaced(xs,b,0n,S.rows(ys)),xs),
     S.replaced(Bool.pick(List<&2,List<&2,Nat>>,gone,S.join_rows(ys,S.repeated_cells(k,cells)),ys),
       Nat.add(Bool.pick(Nat,gone,S.rows(ys),P.entry(xs,b)),o),0n,v),b,j) == lookup(none,xs,ys,b,j) : S.Value}:
  match gone:
    case True{}:
      +n = S.rows(ys)
      +zs = S.replaced(xs,b,0n,n)
      +rows = S.join_rows(ys,S.repeated_cells(k,cells))
      +last = S.replaced(rows,Nat.add(n,o),0n,v)
      +at = Nat.add(n,j)
      +moved : {Nat.is_eq(Nat.add(n,o),at) == False{} : Bool} = Equal.trans(Bool,Nat.is_eq(Nat.add(n,o),at),Nat.is_eq(o,j),False{},shared(n,o,j),apart)
      %Equal.sym(S.Value,lookup(none,xs,ys,b,j),none,empty(none,xs,ys,b,j,ok,same)) : {lookup(none,zs,last,b,j) == _ : S.Value}
      Equal.trans(S.Value,lookup(none,zs,last,b,j),loaded(last,at),none,
        present(none,zs,last,b,j,n,V.length(xs,b,0n,n,ok),linked(xs,b,n,ok),small),
        Equal.trans(S.Value,loaded(last,at),loaded(rows,at),none,untouched(rows,Nat.add(n,o),v,at,moved),
          Equal.trans(S.Value,loaded(rows,at),blank(cells),none,unused(cells,ys,k,j,within,size),fill)))
    case False{}:
      +c = P.entry(xs,b)
      +last = S.replaced(ys,Nat.add(c,o),0n,v)
      +at = Nat.add(c,j)
      +moved : {Nat.is_eq(Nat.add(c,o),at) == False{} : Bool} = Equal.trans(Bool,Nat.is_eq(Nat.add(c,o),at),Nat.is_eq(o,j),False{},shared(c,o,j),apart)
      %Equal.sym(S.Value,lookup(none,xs,ys,b,j),loaded(ys,at),present(none,xs,ys,b,j,c,ok,{==},same)) : {lookup(none,xs,last,b,j) == _ : S.Value}
      Equal.trans(S.Value,lookup(none,xs,last,b,j),loaded(last,at),loaded(ys,at),
        present(none,xs,last,b,j,c,ok,{==},same),untouched(ys,Nat.add(c,o),v,at,moved))

# Another key of the same page keeps its answer. In a new page that
# answer is the fill value, just as before the page existed.
def sibling(+none: S.Value, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +v: Nat, +j: Nat,
            +fill: {blank(T.minus()) == none : S.Value},
            +ok: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +small: {Z.high(31n,S.rows(ys)) == False{} : Bool},
            +slot: {Nat.is_lt(j,size) == True{} : Bool}, +apart: {Nat.is_eq(o,j) == False{} : Bool}) ->
  {lookup(none,directory(xs,ys,b),pool(size,xs,ys,b,o,v),b,j) == lookup(none,xs,ys,b,j) : S.Value}:
  sibling_in(none,T.minus(),absent(xs,b),xs,ys,b,o,v,j,size,{==},fill,ok,small,
    inside(S.rows(ys),j,size,under(j,size,slot)),widened(ys,size),apart)
