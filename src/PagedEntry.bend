import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Mask.bend as K
import ./PagedLaws.bend as L
import ./PagedMap.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Shift.bend as H
import ./Signed.bend as Z
import ./RootTables.bend as T

# A nonnegative key selects entry k >> 10 and slot k & 1023.
def page(i: Nat) -> Nat:
  B.high(10n,i)

def slot(i: Nat) -> Nat:
  B.low(10n,i)

def both(+b: Bool, +rest: S.Value) -> S.Value:
  S.choose(S.bit(b),rest,S.bit(False{}))

# The entry condition: the value fits i32, the key is nonnegative and has
# a directory entry, the pool length fits i32, and an existing page lies
# within the pool.
def reaches(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat) -> S.Value:
  +cell = S.within(Nat.is_lt(b,S.rows(xs)),S.word(P.entry(xs,b)))
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt32{},S.Exact{},cell,S.word(0n)),
    S.binary(S.Lt{},S.Exact{},P.plus(S.Exact{},S.widen32(cell),o),S.word(S.rows(ys))))

def tested(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat, +i: Nat, +r: Nat) -> S.Value:
  both(L.fit(r),both(Cmp.is_ge(Z.compare(i,0n)),both(Nat.is_lt(b,S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,b,o)))))

def permitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat) -> S.Value:
  tested(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),i,r)

# The store as the source runs it, for a key and value still in 64 bits.
def started(+size: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat) -> S.Value:
  P.source(size,S.Exact{},side,xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n),S.cast32(S.Exact{},S.word(r)))

def shown(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def holds(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  %ok : {b == shown(_) : Bool}
    {==}

def split(+b: Bool, +v: S.Value, ok: {both(b,v) == S.bit(True{}) : S.Value}) ->
  {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}:
  match b:
    case True{}: ({==},ok)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {v == S.bit(True{}) : S.Value},E.conflict(holds(False{},ok)))

def positive(+high: Bool, +n: Nat, ok: {Cmp.is_ge(Z.order(high,False{},n,0n)) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def same(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},E.conflict(ok))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},E.conflict(ok))
    case 1n+i 1n+j:
      %same(i,j,ok) : {1n+i == 1n+_ : Nat}
        {==}

def either(+a: Bool, +v: S.Value) -> {S.within(Bool.or(a,True{}),v) == v : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def casting(+a: Bool, +b: Bool, +v: S.Value, ok: {b == True{} : Bool}) -> {S.within(Bool.or(a,b),v) == v : S.Value}:
  %Equal.sym(Bool,b,True{},ok) : {S.within(Bool.or(a,_),v) == v : S.Value}
    either(a,v)

def cast(+r: Nat, ok: {L.fit(r) == True{} : Bool}) -> {S.cast32(S.Exact{},S.word(r)) == S.word(B.low(32n,r)) : S.Value}:
  casting(Bool.not(Z.high(31n,r)),L.fit(r),S.word(B.low(32n,r)),ok)

def shifted(+i: Nat, sign: {Z.high(63n,i) == False{} : Bool}) -> {S.signed_shift(i,10n) == page(i) : Nat}:
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {B.fill(_,54n,10n,B.high(10n,i)) == page(i) : Nat}
    {==}

def small(+i: Nat) -> {Nat.is_lt(slot(i),1024n) == True{} : Bool}:
  R.smaller(slot(i),1024n,B.low_fits(10n,i))

def low(+i: Nat) -> {Z.high(31n,slot(i)) == False{} : Bool}:
  E.above(21n,10n,slot(i),L.clear(10n,slot(i),B.low_fits(10n,i)))

def placed(+c: Nat, +n: Nat, +o: Nat, +same: {Z.high(31n,c) == False{} : Bool}, +slot: {Z.high(31n,o) == False{} : Bool},
           ok: {S.binary(S.Or{},S.Exact{},S.bit(False{}),
                  S.binary(S.Lt{},S.Exact{},P.plus(S.Exact{},S.word(B.extend(31n,32n,c)),o),S.word(n))) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(Nat.add(c,o),n) == True{} : Bool}:
  +x = P.plus(S.Exact{},S.word(B.extend(31n,32n,c)),o)
  holds(Nat.is_lt(Nat.add(c,o),n),
    %Equal.trans(S.Value,x,P.plus(S.Exact{},S.word(c),o),S.word(Nat.add(c,o)),
       %L.positive(c,same) : {x == P.plus(S.Exact{},S.word(_),o) : S.Value} {==},
       L.plain(31n,31n,c,o,same,slot)) :
      {S.binary(S.Or{},S.Exact{},S.bit(False{}),S.binary(S.Lt{},S.Exact{},_,S.word(n))) == S.bit(True{}) : S.Value}
    ok)

# When the page exists its slot lies within the pool.
def reach(+gone: Bool, +c: Nat, +n: Nat, +o: Nat, +same: {Z.high(31n,c) == gone : Bool}, +slot: {Z.high(31n,o) == False{} : Bool},
          ok: {S.binary(S.Or{},S.Exact{},S.bit(gone),
                 S.binary(S.Lt{},S.Exact{},P.plus(S.Exact{},S.word(B.extend(31n,32n,c)),o),S.word(n))) == S.bit(True{}) : S.Value}) ->
  L.Reach(gone,c,n,o):
  match gone:
    case True{}: {==}
    case False{}: placed(c,n,o,same,slot,ok)

# What the entry condition says about the key, the value and the map.
def Known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat) -> Type:
  {L.fit(r) == True{} : Bool} & {Z.high(63n,i) == False{} : Bool} & {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} &
  {Z.high(31n,S.rows(ys)) == False{} : Bool} & L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i))

def compared(+c: Nat) -> {Cmp.is_lt(Z.compare32(c,0n)) == Z.high(31n,c) : Bool}:
  L.signed(Z.high(31n,c),c)

def reached(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Nat, +o: Nat,
            +inside: {Nat.is_lt(b,S.rows(xs)) == True{} : Bool}, +slot: {Z.high(31n,o) == False{} : Bool},
            ok: {reaches(xs,ys,b,o) == S.bit(True{}) : S.Value}) ->
  L.Reach(L.absent(xs,b),P.entry(xs,b),S.rows(ys),o):
  +c = P.entry(xs,b)
  +n = S.rows(ys)
  reach(Z.high(31n,c),c,n,o,{==},slot,
    %compared(c) : {S.binary(S.Or{},S.Exact{},S.bit(_),
        S.binary(S.Lt{},S.Exact{},P.plus(S.Exact{},S.word(B.extend(31n,32n,c)),o),S.word(n))) == S.bit(True{}) : S.Value}
    %inside : {S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt32{},S.Exact{},S.within(_,S.word(c)),S.word(0n)),
        S.binary(S.Lt{},S.Exact{},P.plus(S.Exact{},S.widen32(S.within(_,S.word(c))),o),S.word(n))) == S.bit(True{}) : S.Value}
    ok)

def fifth(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool},
          both: {Bool.not(Z.high(31n,S.rows(ys))) == True{} : Bool} & {reaches(xs,ys,page(i),slot(i)) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} & {Z.high(31n,S.rows(ys)) == False{} : Bool} &
  L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i)):
  (long,rest) = both
  (inside,L.opened(Z.high(31n,S.rows(ys)),long),reached(xs,ys,page(i),slot(i),inside,low(i),rest))

def fourth(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           parts: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} &
             {both(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,page(i),slot(i))) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} & {Z.high(31n,S.rows(ys)) == False{} : Bool} &
  L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i)):
  (inside,rest) = parts
  fifth(xs,ys,i,inside,split(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,page(i),slot(i)),rest))

def third(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +sign: {Z.high(63n,i) == False{} : Bool},
          rest: {both(Nat.is_lt(S.signed_shift(i,10n),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),
            reaches(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n)))) == S.bit(True{}) : S.Value}) ->
  {Z.high(63n,i) == False{} : Bool} & {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} &
  {Z.high(31n,S.rows(ys)) == False{} : Bool} & L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i)):
  (sign,fourth(xs,ys,i,split(Nat.is_lt(page(i),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,page(i),slot(i))),
    %K.low_mask(10n,54n,i) : {both(Nat.is_lt(page(i),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,page(i),_))) == S.bit(True{}) : S.Value}
    %shifted(i,sign) : {both(Nat.is_lt(_,S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),reaches(xs,ys,_,B.masked(64n,i,1023n)))) == S.bit(True{}) : S.Value}
    rest)))

def second(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
           parts: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool} &
             {both(Nat.is_lt(S.signed_shift(i,10n),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),
               reaches(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n)))) == S.bit(True{}) : S.Value}) ->
  {Z.high(63n,i) == False{} : Bool} & {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool} &
  {Z.high(31n,S.rows(ys)) == False{} : Bool} & L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i)):
  (sign,rest) = parts
  third(xs,ys,i,positive(Z.high(63n,i),i,sign),rest)

def first(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +rest: S.Value,
          same: {rest == both(Cmp.is_ge(Z.compare(i,0n)),both(Nat.is_lt(S.signed_shift(i,10n),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),
            reaches(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n))))) : S.Value},
          parts: {L.fit(r) == True{} : Bool} & {rest == S.bit(True{}) : S.Value}) -> Known(xs,ys,i,r):
  (fits,ok) = parts
  (fits,second(xs,ys,i,split(Cmp.is_ge(Z.compare(i,0n)),both(Nat.is_lt(S.signed_shift(i,10n),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),
      reaches(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n)))),%same : {_ == S.bit(True{}) : S.Value} ok)))

def known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat,
          ok: {permitted(xs,ys,i,r) == S.bit(True{}) : S.Value}) -> Known(xs,ys,i,r):
  +rest = both(Cmp.is_ge(Z.compare(i,0n)),both(Nat.is_lt(S.signed_shift(i,10n),S.rows(xs)),both(Bool.not(Z.high(31n,S.rows(ys))),
    reaches(xs,ys,S.signed_shift(i,10n),B.masked(64n,i,1023n)))))
  first(xs,ys,i,r,rest,{==},split(L.fit(r),rest,ok))

# The reader's answer for key i.
def lookup(+none: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  L.lookup(none,xs,ys,page(i),slot(i))

def directory(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  L.directory(xs,ys,page(i))

def pool(+size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat) -> List<&2,List<&2,Nat>>:
  L.pool(size,xs,ys,page(i),slot(i),B.low(32n,r))

# Another key in a different page needs its page, if there is one, inside
# the pool and away from the slot of the stored key.
def apart(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> Bool:
  +b = page(i)
  +c = page(j)
  Bool.or(Nat.is_eq(b,c),L.separate(L.absent(xs,b),L.absent(xs,c),
    Nat.add(P.entry(xs,b),slot(i)),Nat.add(P.entry(xs,c),slot(j)),S.rows(ys)))

# The run returns the record after the store, and key i reads as value r.
def Answer(+size: Nat, +none: S.Value, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +run: S.Value) -> Type:
  {run == P.record(side,directory(xs,ys,i),pool(size,xs,ys,i,r)) : S.Value} &
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),i) == S.word(r) : S.Value}

# The run returns that record, and key j reads as it did before.
def Kept(+size: Nat, +none: S.Value, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +j: Nat, +run: S.Value) -> Type:
  {run == P.record(side,directory(xs,ys,i),pool(size,xs,ys,i,r)) : S.Value} &
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),j) == lookup(none,xs,ys,j) : S.Value}

def unique(+i: Nat, +j: Nat, +high: {page(i) == page(j) : Nat}, +low: {slot(i) == slot(j) : Nat}) -> {i == j : Nat}:
  %H.restore(10n,i) : {_ == j : Nat}
  %H.restore(10n,j) : {B.join(10n,B.low(10n,i),B.high(10n,i)) == _ : Nat}
  %high : {B.join(10n,B.low(10n,i),B.high(10n,i)) == B.join(10n,B.low(10n,j),_) : Nat}
  %low : {B.join(10n,B.low(10n,i),B.high(10n,i)) == B.join(10n,_,B.high(10n,i)) : Nat}
    {==}

def collide(+i: Nat, +j: Nat, +same: {i == j : Nat}, apart: {Nat.is_eq(i,j) == False{} : Bool}) -> Empty:
  E.conflict(Equal.trans(Bool,False{},Nat.is_eq(i,j),True{},Equal.sym(Bool,Nat.is_eq(i,j),False{},apart),
    %same : {Nat.is_eq(i,_) == True{} : Bool} Q.reflexive(i)))

def differs(+i: Nat, +j: Nat, +b: Bool, +test: {Nat.is_eq(slot(i),slot(j)) == b : Bool}, +page: {page(i) == page(j) : Nat},
            +apart: {Nat.is_eq(i,j) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},collide(i,j,unique(i,j,page,same(slot(i),slot(j),test)),apart))

def sides(+none: S.Value, +fill: {L.blank(T.minus()) == none : S.Value}, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, +room: {Nat.is_lt(slot(j),size) == True{} : Bool}, +b: Bool,
          +test: {Nat.is_eq(page(i),page(j)) == b : Bool},
          +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool}, +short: {Z.high(31n,S.rows(ys)) == False{} : Bool},
          +other: {Nat.is_eq(i,j) == False{} : Bool},
          +clear: {Bool.or(b,L.separate(L.absent(xs,page(i)),L.absent(xs,page(j)),
            Nat.add(P.entry(xs,page(i)),slot(i)),Nat.add(P.entry(xs,page(j)),slot(j)),S.rows(ys))) == True{} : Bool}) ->
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),j) == lookup(none,xs,ys,j) : S.Value}:
  match b:
    case False{}: L.elsewhere(none,size,xs,ys,page(i),slot(i),B.low(32n,r),page(j),slot(j),test,clear)
    case True{}:
      +equal : {page(i) == page(j) : Nat} = same(page(i),page(j),test)
      %equal : {L.lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),_,slot(j)) == L.lookup(none,xs,ys,_,slot(j)) : S.Value}
        L.sibling(none,size,xs,ys,page(i),slot(i),B.low(32n,r),slot(j),fill,inside,short,room,
          differs(i,j,Nat.is_eq(slot(i),slot(j)),{==},equal,other))

# Every other key keeps its answer after the store.
def others(+none: S.Value, +fill: {L.blank(T.minus()) == none : S.Value}, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, +room: {Nat.is_lt(slot(j),size) == True{} : Bool},
           +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool}, +short: {Z.high(31n,S.rows(ys)) == False{} : Bool},
           +other: {Nat.is_eq(i,j) == False{} : Bool}, +clear: {apart(xs,ys,i,j) == True{} : Bool}) ->
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),j) == lookup(none,xs,ys,j) : S.Value}:
  sides(none,fill,size,xs,ys,i,j,r,room,Nat.is_eq(page(i),page(j)),{==},inside,short,other,clear)

# The source run under the entry condition.
def stored(+size: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat,
           +wide: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),size)) == True{} : Bool}, +own: {Nat.is_lt(slot(i),size) == True{} : Bool},
           fits: {L.fit(r) == True{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool},
           +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool}, +short: {Z.high(31n,S.rows(ys)) == False{} : Bool},
           +room: L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i))) ->
  {started(size,side,xs,ys,i,r) == P.record(side,directory(xs,ys,i),pool(size,xs,ys,i,r)) : S.Value}:
  +goal = P.record(side,directory(xs,ys,i),pool(size,xs,ys,i,r))
  %Equal.sym(Nat,S.signed_shift(i,10n),page(i),shifted(i,sign)) :
    {P.source(size,S.Exact{},side,xs,ys,_,B.masked(64n,i,1023n),S.cast32(S.Exact{},S.word(r))) == goal : S.Value}
  %Equal.sym(Nat,B.masked(64n,i,1023n),slot(i),K.low_mask(10n,54n,i)) :
    {P.source(size,S.Exact{},side,xs,ys,page(i),_,S.cast32(S.Exact{},S.word(r))) == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(r)),S.word(B.low(32n,r)),cast(r,fits)) :
    {P.source(size,S.Exact{},side,xs,ys,page(i),slot(i),_) == goal : S.Value}
    L.result(size,side,xs,ys,page(i),slot(i),B.low(32n,r),inside,short,wide,more,low(i),own,room)

def loaded(+none: S.Value, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +own: {Nat.is_lt(slot(i),size) == True{} : Bool}, +fits: {L.fit(r) == True{} : Bool},
           +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool}, +short: {Z.high(31n,S.rows(ys)) == False{} : Bool},
           +room: L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i))) ->
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),i) == S.word(r) : S.Value}:
  +v = B.low(32n,r)
  %same(B.extend(31n,32n,v),r,fits) : {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),i) == S.word(_) : S.Value}
    L.found(none,size,xs,ys,page(i),slot(i),v,inside,short,own,room)

def settled(+none: S.Value, +size: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat,
            +wide: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),size)) == True{} : Bool}, +own: {Nat.is_lt(slot(i),size) == True{} : Bool}, +run: S.Value,
            start: {run == started(size,side,xs,ys,i,r) : S.Value},
            +fits: {L.fit(r) == True{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool},
            +inside: {Nat.is_lt(page(i),S.rows(xs)) == True{} : Bool}, +short: {Z.high(31n,S.rows(ys)) == False{} : Bool},
            +room: L.Reach(L.absent(xs,page(i)),P.entry(xs,page(i)),S.rows(ys),slot(i))) -> Answer(size,none,side,xs,ys,i,r,run):
  (Equal.trans(S.Value,run,started(size,side,xs,ys,i,r),P.record(side,directory(xs,ys,i),pool(size,xs,ys,i,r)),start,
     stored(size,side,xs,ys,i,r,wide,more,own,fits,sign,inside,short,room)),
   loaded(none,size,xs,ys,i,r,own,fits,inside,short,room))

def answer(+none: S.Value, +size: Nat, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat,
            +wide: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(ys),Nat.add(S.rows(ys),size)) == True{} : Bool}, +own: {Nat.is_lt(slot(i),size) == True{} : Bool}, +run: S.Value,
           start: {run == started(size,side,xs,ys,i,r) : S.Value}, facts: Known(xs,ys,i,r)) -> Answer(size,none,side,xs,ys,i,r,run):
  (fits,a) = facts
  (sign,b) = a
  (inside,c) = b
  (short,room) = c
  settled(none,size,side,xs,ys,i,r,wide,more,own,run,start,fits,sign,inside,short,room)

def kept(+none: S.Value, +fill: {L.blank(T.minus()) == none : S.Value}, +size: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, +room: {Nat.is_lt(slot(j),size) == True{} : Bool},
         other: {Nat.is_eq(i,j) == False{} : Bool}, clear: {apart(xs,ys,i,j) == True{} : Bool}, facts: Known(xs,ys,i,r)) ->
  {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),j) == lookup(none,xs,ys,j) : S.Value}:
  (_,a) = facts
  (_,b) = a
  (inside,c) = b
  (short,_) = c
  others(none,fill,size,xs,ys,i,j,r,room,inside,short,other,clear)

def joined(+size: Nat, +none: S.Value, +side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +j: Nat, +run: S.Value,
           done: Answer(size,none,side,xs,ys,i,r,run),
           rest: {lookup(none,directory(xs,ys,i),pool(size,xs,ys,i,r),j) == lookup(none,xs,ys,j) : S.Value}) ->
  Kept(size,none,side,xs,ys,i,r,j,run):
  (start,_) = done
  (start,rest)
