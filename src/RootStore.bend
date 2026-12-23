import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Links.bend as P
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootNumber.bend as N
import ./RootTables.bend as T

# A row of `roots` holds a key, a root, its kind and the next row of the
# same list. The search compares root and kind along those links.
def member(fuel: Nat, +rows: List<&2,List<&2,Nat>>, +root: Nat, +kind: Nat, +at: Nat) -> Bool:
  match fuel:
    case 0n: False{}
    case 1n+n:
      +row = S.row_at(rows,at)
      Bool.pick(Bool,Cmp.is_lt(Z.compare(at,0n)),False{},
        Bool.or(Bool.and(Nat.is_eq(S.cell(row,1n),root),Nat.is_eq(S.cell(row,2n),kind)),
          member(n,rows,root,kind,B.extend(31n,32n,S.cell(row,3n)))))

# A key without a list has the head -1. No list visits a row twice, so
# one visit more than there are rows is enough.
def listed(+rows: List<&2,List<&2,Nat>>, head: S.Atom, +root: Nat, +kind: Nat) -> Bool:
  match head:
    case S.Word{x}: member(1n+S.rows(rows),rows,root,kind,x)
    case _: False{}

def link(head: S.Atom) -> S.Cell:
  match head:
    case S.Word{x}: S.Scalar{B.low(32n,x)}
    case _: S.Ones{32n}

def head(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> S.Atom:
  Bool.pick(S.Atom,neg,T.lookup(ys,j),T.lookup(xs,i))

# The receiver after a new row became the first one of its list.
def prepended(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +id: Nat) -> S.Value:
  Bool.pick(S.Value,neg,L.receiver(rows,xs,T.written(T.minus(),ys,j,id)),L.receiver(rows,T.written(T.minus(),xs,i,id),ys))

def row(+a: Nat, +b: Nat, +c: Nat, +next: S.Cell) -> List<&2,S.Cell>:
  [S.Scalar{a},S.Scalar{b},S.Scalar{c},next]

def after(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +c: Nat) -> S.Value:
  +old = head(neg,xs,ys,i,j)
  Bool.pick(S.Value,listed(rows,old,b,c),L.receiver(rows,xs,ys),
    prepended(neg,S.extend_cells(rows,row(a,b,c,link(old))),xs,ys,i,j,B.low(32n,S.rows(rows))))

# The unchecked search agrees with the source on a path of existing rows.
def ended(+n: Nat, +rows: List<&2,List<&2,Nat>>, +b: Nat, +c: Nat, +at: Nat, stop: {Cmp.is_lt(Z.compare(at,0n)) == True{} : Bool}) ->
  {S.in_list(1n+n,rows,3n,L.wanted(b,c),at) == S.bit(member(1n+n,rows,b,c,at)) : S.Value}:
  +row = S.row_at(rows,at)
  +next = B.extend(31n,32n,S.cell(row,3n))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(at,0n)),True{},stop) :
    {S.choose(S.bit(_),S.bit(False{}),S.choose(S.bit(Nat.is_lt(at,S.rows(rows))),
       S.choose(S.bit(S.selects(row,L.wanted(b,c))),S.bit(True{}),S.in_list(n,rows,3n,L.wanted(b,c),next)),S.Fault{})) ==
     S.bit(Bool.pick(Bool,_,False{},Bool.or(Bool.and(Nat.is_eq(S.cell(row,1n),b),Nat.is_eq(S.cell(row,2n),c)),member(n,rows,b,c,next)))) : S.Value}
    {==}

def choice(+past: Bool, +inside: Bool, +root: Bool, +kind: Bool, +rest: Bool,
           on: {past == False{} : Bool}, here: {inside == True{} : Bool}) ->
  {S.choose(S.bit(past),S.bit(False{}),S.choose(S.bit(inside),
     S.choose(S.bit(Bool.and(root,Bool.and(kind,True{}))),S.bit(True{}),S.bit(rest)),S.Fault{})) ==
   S.bit(Bool.pick(Bool,past,False{},Bool.or(Bool.and(root,kind),rest))) : S.Value}:
  match past inside root kind:
    case True{} _ _ _: {==}
    case False{} False{} _ _: Empty.absurd({S.Fault{} == S.bit(Bool.or(Bool.and(root,kind),rest)) : S.Value},E.conflict(here))
    case False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} False{} _: {==}

def turn(+past: Bool, +inside: Bool, +root: Bool, +kind: Bool, +rest: Bool, +later: S.Value,
         on: {past == False{} : Bool}, here: {inside == True{} : Bool}, same: {later == S.bit(rest) : S.Value}) ->
  {S.choose(S.bit(past),S.bit(False{}),S.choose(S.bit(inside),
     S.choose(S.bit(Bool.and(root,Bool.and(kind,True{}))),S.bit(True{}),later),S.Fault{})) ==
   S.bit(Bool.pick(Bool,past,False{},Bool.or(Bool.and(root,kind),rest))) : S.Value}:
  %Equal.sym(S.Value,later,S.bit(rest),same) :
    {S.choose(S.bit(past),S.bit(False{}),S.choose(S.bit(inside),
       S.choose(S.bit(Bool.and(root,Bool.and(kind,True{}))),S.bit(True{}),_),S.Fault{})) ==
     S.bit(Bool.pick(Bool,past,False{},Bool.or(Bool.and(root,kind),rest))) : S.Value}
    choice(past,inside,root,kind,rest,on,here)

def ahead(order: Cmp, on: {Cmp.is_ge(order) == True{} : Bool}) -> {Cmp.is_lt(order) == False{} : Bool}:
  match order:
    case LT{}: Empty.absurd({True{} == False{} : Bool},E.conflict(on))
    case EQ{}: {==}
    case GT{}: {==}

def walk(ids: List<&2,Nat>, fuel: Nat, +rows: List<&2,List<&2,Nat>>, +b: Nat, +c: Nat, +at: Nat,
         path: P.Path(ids,rows,3n,True{},at), room: Z.Below(S.count(ids),fuel)) ->
  {S.in_list(fuel,rows,3n,L.wanted(b,c),at) == S.bit(member(fuel,rows,b,c,at)) : S.Value}:
  match ids fuel:
    case Nil{} 0n: match room:
    case _ <> _ 0n: match room:
    case Nil{} 1n+n: ended(n,rows,b,c,at,path)
    case x <> tail 1n+ +n:
      (same,active,inside,rest) = path
      +row = S.row_at(rows,at)
      +next = B.extend(31n,32n,S.cell(row,3n))
      turn(Cmp.is_lt(Z.compare(at,0n)),Nat.is_lt(at,S.rows(rows)),Nat.is_eq(S.cell(row,1n),b),Nat.is_eq(S.cell(row,2n),c),
        member(n,rows,b,c,next),S.in_list(n,rows,3n,L.wanted(b,c),next),ahead(Z.compare(at,0n),active),inside,
        walk(tail,n,rows,b,c,next,rest,room))

# The source before any check is discharged.
def cell_at(+xs: List<&2,List<&2,Nat>>, +key: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,key,S.word(0n))))

def read(+xs: List<&2,List<&2,Nat>>, +key: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},key,S.length(S.table(xs))),S.boundary(True{},0n),cell_at(xs,key))

def reads(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),read(xs,S.word(i)),S.bind(K.decoded(i),+v => read(ys,v)))

def cells(+a: S.Value, +b: S.Value, +c: S.Value, +next: S.Value) -> S.Value:
  S.apply(~S.row_cell,a,S.apply(~S.row_cell,b,S.apply(~S.row_cell,c,S.apply(~S.row_cell,next,S.Good{S.PendingRow{Nil{}}}))))

def put(+side: Bool, +owner: S.Value, +next: S.Value, +key: S.Value, +v: S.Value) -> S.Value:
  +at = T.key(side)
  +full = S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(S.member(owner,at)),key),
    S.update(S.apply(~S.resize,S.member(owner,at),S.apply(~S.pair,next,S.Good{S.PendingRow{T.minus()}})),owner,at),owner)
  S.seq(full,S.update(S.apply(~S.revise,S.member(full,at),S.apply(~S.pair,key,S.apply(~S.pair,S.word(0n),v))),full,at))

def index(+owner: S.Value, +i: Nat, +v: S.Value) -> S.Value:
  +key = K.decoded(i)
  S.seq(owner,S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),put(True{},owner,K.next(S.word(i)),S.word(i),v),
    S.seq(key,put(False{},owner,K.next(key),key,v))))

def appended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +row: S.Value) -> S.Value:
  S.chain(S.update(S.apply(~S.push_row,S.table(rows),row),L.receiver(rows,xs,ys),10n),
    +owner => index(owner,i,S.cast32(S.Exact{},S.word(S.rows(rows)))))

def probe(+head: S.Value, +b: S.Value, +c: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.word(3n),head),
    S.apply(~S.pair,S.apply(~S.pair,S.word(1n),b),S.apply(~S.pair,S.apply(~S.pair,S.word(2n),c),S.bit(True{}))))

def model(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          +head: S.Value, +a: S.Value, +b: S.Value, +c: S.Value) -> S.Value:
  S.seq(head,S.seq(head,S.seq(b,S.seq(c,S.choose(S.apply(~S.listed,S.table(rows),probe(head,b,c)),L.receiver(rows,xs,ys),
    appended(rows,xs,ys,i,cells(a,b,c,S.cast32(S.Exact{},head))))))))

# The entry condition for the selected head array. Its cell has to be a
# 32-bit pattern, which holds for every value of type i32.
def fits(+x: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),x)),x)

def and(+a: S.Value, +b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def or(+a: S.Value, +b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def reached(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: S.Value) -> S.Value:
  +x = cell_at(xs,key)
  or(S.binary(S.SignedGe{},S.Exact{},key,S.length(S.table(xs))),
    and(fits(x),or(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.binary(S.Lt{},S.Exact{},x,S.word(n)))))

def side(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(S.rows(xs),0n))),and(K.limited(K.next(key)),reached(xs,n,key)),S.bit(False{}))

def both(+a: Bool, +v: S.Value) -> S.Value:
  S.choose(S.bit(a),v,S.bit(False{}))

def entry(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Nat, +c: Nat) -> S.Value:
  both(K.fit(i),both(K.fit(b),both(K.fit(c),both(K.fit(S.rows(rows)),both(S.descending(rows,0n,3n,True{}),
    S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),side(xs,S.rows(rows),S.word(i)),side(ys,S.rows(rows),K.decoded(i))))))))

# An accepted condition contains the one of check_root_index.
def Parts(+long: Bool, +next: S.Value, +rest: S.Value) -> Type:
  {S.choose(S.bit(long),K.limited(next),S.bit(False{})) == S.bit(True{}) : S.Value} & {rest == S.bit(True{}) : S.Value}

def small(+b: Bool, +rest: S.Value, ok: {b == True{} : Bool} & {rest == S.bit(True{}) : S.Value}) ->
  {S.bit(b) == S.bit(True{}) : S.Value} & {rest == S.bit(True{}) : S.Value}:
  (yes,more) = ok
  (%Equal.sym(Bool,b,True{},yes) : {S.bit(_) == S.bit(True{}) : S.Value} {==},more)

def parted(+long: Bool, +safe: Bool, +t: Nat, +rest: S.Value,
           ok: {S.choose(S.bit(long),and(K.limited(S.checked(safe,t)),rest),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Parts(long,S.checked(safe,t),rest):
  match long safe:
    case False{} _: Empty.absurd(Parts(False{},S.checked(safe,t),rest),E.conflict(K.holds(False{},ok)))
    case True{} False{}: Empty.absurd(Parts(True{},S.Fault{},rest),K.refuse(True{},ok))
    case True{} True{}: small(Bool.not(Z.high(32n,t)),rest,K.split(Bool.not(Z.high(32n,t)),rest,ok))

def before(+long: Bool, +safe: Bool, +a: Nat, +rest: S.Value,
           ok: {S.choose(S.bit(long),and(K.limited(K.next(S.checked(safe,a))),rest),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Parts(long,K.next(S.checked(safe,a)),rest):
  match long safe:
    case False{} _: Empty.absurd(Parts(False{},K.next(S.checked(safe,a)),rest),E.conflict(K.holds(False{},ok)))
    case True{} False{}: Empty.absurd(Parts(True{},S.Fault{},rest),K.refuse(True{},ok))
    case True{} True{}: parted(True{},K.safe(a),S.sum(64n,a,1n),rest,ok)

def between(+long: Bool, +safe: Bool, +a: Nat, +rest: S.Value,
           ok: {S.choose(S.bit(long),and(K.limited(K.next(K.step(S.checked(safe,a)))),rest),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Parts(long,K.next(K.step(S.checked(safe,a))),rest):
  match long safe:
    case False{} _: Empty.absurd(Parts(False{},K.next(K.step(S.checked(safe,a))),rest),E.conflict(K.holds(False{},ok)))
    case True{} False{}: Empty.absurd(Parts(True{},S.Fault{},rest),K.refuse(True{},ok))
    case True{} True{}: before(True{},S.safe(S.Minus{},63n,a,1n),S.difference(64n,a,1n),rest,ok)

# A head is -1 or the widened i32 index of an existing row.
def Valid(head: S.Atom, +n: Nat) -> Type:
  match head:
    case S.Word{x}: {K.fit(x) == True{} : Bool} & {S.prior(x,n) == True{} : Bool}
    case S.Limit{True{},0n}: Unit
    case _: Empty

def Selected(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat) -> Type:
  K.Facts(xs,i) & Valid(T.lookup(xs,i),n)

def within(+here: Bool, +x: Nat, +n: Nat) -> S.Value:
  S.widen32(S.within(here,S.word(x)))

def either(+a: Bool, +b: Bool, ok: {or(S.bit(a),S.bit(b)) == S.bit(True{}) : S.Value}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: K.holds(b,ok)

def tested(+fit: Bool, +x: Nat, +n: Nat,
           parts: {fit == True{} : Bool} & {or(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.bit(Nat.is_lt(x,n))) == S.bit(True{}) : S.Value}) ->
  {fit == True{} : Bool} & {S.prior(x,n) == True{} : Bool}:
  (yes,rest) = parts
  (yes,either(Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,n),rest))

def admitted(+x: Nat, +n: Nat,
             ok: {and(fits(S.word(x)),or(S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(0n)),S.binary(S.Lt{},S.Exact{},S.word(x),S.word(n)))) == S.bit(True{}) : S.Value}) ->
  {K.fit(x) == True{} : Bool} & {S.prior(x,n) == True{} : Bool}:
  tested(K.fit(x),x,n,K.split(K.fit(x),or(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.bit(Nat.is_lt(x,n))),ok))

def bounds(+order: Cmp, +v: Nat, +n: Nat) -> S.Value:
  +x = S.widen32(S.within(Cmp.is_lt(order),S.word(v)))
  or(S.bit(Cmp.is_ge(order)),and(fits(x),or(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.binary(S.Lt{},S.Exact{},x,S.word(n)))))

def valid(+order: Cmp, +v: Nat, +n: Nat, ok: {bounds(order,v,n) == S.bit(True{}) : S.Value}) ->
  Valid(Bool.pick(S.Atom,Cmp.is_lt(order),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n}),n):
  match order:
    case LT{}: admitted(B.extend(31n,32n,v),n,ok)
    case EQ{}: Unit{}
    case GT{}: Unit{}

def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +long: {Z.high(63n,S.rows(xs)) == False{} : Bool},
            +sign: {Z.high(63n,i) == False{} : Bool}, ok: {reached(xs,n,S.word(i)) == S.bit(True{}) : S.Value}) -> Valid(T.lookup(xs,i),n):
  +size = S.rows(xs)
  +v = S.cell(S.row_at(xs,i),0n)
  +x = S.widen32(S.within(Nat.is_lt(i,size),S.word(v)))
  +tests = and(fits(x),or(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.binary(S.Lt{},S.Exact{},x,S.word(n))))
  %Equal.sym(Bool,Z.high(63n,size),False{},long) : Valid(Bool.pick(S.Atom,Bool.and(Bool.not(_),Nat.is_lt(i,size)),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n}),n)
  valid(Nat.cmp(i,size),v,n,
    %long : {or(S.bit(Cmp.is_ge(Z.order(False{},_,i,size))),tests) == S.bit(True{}) : S.Value}
    %sign : {or(S.bit(Cmp.is_ge(Z.order(_,Z.high(63n,size),i,size))),tests) == S.bit(True{}) : S.Value}
      ok)

def length(+xs: List<&2,List<&2,Nat>>, +i: Nat, facts: K.Facts(xs,i)) -> {Z.high(63n,S.rows(xs)) == False{} : Bool}:
  (long,rest) = facts
  long

def gathered(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +sign: {Z.high(63n,i) == False{} : Bool},
             parts: Parts(Cmp.is_ge(Z.compare(S.rows(xs),0n)),K.next(S.word(i)),reached(xs,n,S.word(i)))) -> Selected(xs,i,n):
  (+front,rest) = parts
  (K.facts(xs,i,front),checked(xs,i,n,length(xs,i,K.facts(xs,i,front)),sign,rest))

def Known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, +neg: Bool) -> Type:
  match neg:
    case True{}: {K.decoded(i) == S.word(j) : S.Value} & Selected(ys,j,n)
    case False{}: Selected(xs,i,n)

def moved(+ys: List<&2,List<&2,Nat>>, +n: Nat, +a: S.Value, +b: S.Value, same: {a == b : S.Value},
          parts: Parts(Cmp.is_ge(Z.compare(S.rows(ys),0n)),K.next(a),reached(ys,n,a))) ->
  Parts(Cmp.is_ge(Z.compare(S.rows(ys),0n)),K.next(b),reached(ys,n,b)):
  %same : Parts(Cmp.is_ge(Z.compare(S.rows(ys),0n)),K.next(_),reached(ys,n,_))
    parts

def negative(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, same: {S.difference(64n,0n,i) == 1n+j : Nat},
             +sign: {Z.high(63n,j) == False{} : Bool},
             parts: Parts(Cmp.is_ge(Z.compare(S.rows(ys),0n)),K.next(K.decoded(i)),reached(ys,n,K.decoded(i)))) ->
  {K.decoded(i) == S.word(j) : S.Value} & Selected(ys,j,n):
  (+front,rest) = parts
  +key : {K.decoded(i) == S.word(j) : S.Value} = K.index(ys,i,j,front,same)
  (key,gathered(ys,j,n,sign,moved(ys,n,K.decoded(i),S.word(j),key,(front,rest))))

def selected(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat,
             same: {neg == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
             up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             ok: {S.choose(S.bit(Bool.not(neg)),side(xs,n,S.word(i)),side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}) ->
  Known(xs,ys,i,j,n,neg):
  match neg:
    case False{}: gathered(xs,i,n,up,parted(Cmp.is_ge(Z.compare(S.rows(xs),0n)),K.safe(i),S.sum(64n,i,1n),reached(xs,n,S.word(i)),ok))
    case True{}: negative(ys,i,j,n,same({==}),lo({==}),
      between(Cmp.is_ge(Z.compare(S.rows(ys),0n)),S.safe(S.Minus{},63n,0n,i),S.difference(64n,0n,i),reached(ys,n,K.decoded(i)),ok))

def known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat,
          same: {Z.high(63n,i) == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
          lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
          ok: {S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),side(xs,n,S.word(i)),side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}) ->
  Known(xs,ys,i,j,n,Z.high(63n,i)):
  +neg = Z.high(63n,i)
  selected(neg,xs,ys,i,j,n,same,{==},lo,
    %K.sign(neg,i) : {S.choose(S.bit(_),side(xs,n,S.word(i)),side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value} ok)

# The read of the old head.
def loaded(+order: Cmp, +v: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.boundary(True{},0n),S.widen32(S.within(Cmp.is_lt(order),S.word(v)))) ==
   S.Good{Bool.pick(S.Atom,Cmp.is_lt(order),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n})} : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def direct(+xs: List<&2,List<&2,Nat>>, +i: Nat, +long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool}) ->
  {read(xs,S.word(i)) == S.Good{T.lookup(xs,i)} : S.Value}:
  +size = S.rows(xs)
  +v = S.cell(S.row_at(xs,i),0n)
  +word = S.widen32(S.within(Nat.is_lt(i,size),S.word(v)))
  %Equal.sym(Bool,Z.high(63n,size),False{},long) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(Z.high(63n,i),_,i,size))),S.boundary(True{},0n),word) ==
     S.Good{Bool.pick(S.Atom,Bool.and(Bool.not(_),Nat.is_lt(i,size)),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n})} : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,size))),S.boundary(True{},0n),word) ==
     S.Good{Bool.pick(S.Atom,Nat.is_lt(i,size),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n})} : S.Value}
    loaded(Nat.cmp(i,size),v)

def looked(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat,
           up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
           known: Known(xs,ys,i,j,n,neg)) ->
  {S.choose(S.bit(Bool.not(neg)),read(xs,S.word(i)),S.seq(K.decoded(i),read(ys,K.decoded(i)))) == S.Good{head(neg,xs,ys,i,j)} : S.Value}:
  match neg:
    case False{}:
      (facts,rest) = known
      direct(xs,i,length(xs,i,facts),up)
    case True{}:
      (key,facts,rest) = known
      %Equal.sym(S.Value,K.decoded(i),S.word(j),key) : {S.seq(_,read(ys,_)) == S.Good{T.lookup(ys,j)} : S.Value}
        direct(ys,j,length(ys,j,facts),lo({==}))

# The store of the new head, with the rows of the list beside it.
def unchecked(+at: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {put(at,L.one(at,roots,xs,other),S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)) == L.source(T.minus(),roots,at,xs,other,i,v) : S.Value}:
  match at:
    case True{}: {==}
    case False{}: {==}

def written(+at: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
            +sign: {Z.high(63n,i) == False{} : Bool}, facts: K.Facts(xs,i)) ->
  {put(at,L.one(at,roots,xs,other),K.next(S.word(i)),S.word(i),S.word(v)) ==
   L.attach(roots,T.record(at,T.written(T.minus(),xs,i,v),other)) : S.Value}:
  (long,rest) = facts
  (sure,low) = rest
  +goal = L.attach(roots,T.record(at,T.written(T.minus(),xs,i,v),other))
  %Equal.sym(Bool,K.safe(i),True{},sure) :
    {put(at,L.one(at,roots,xs,other),S.checked(_,S.sum(64n,i,1n)),S.word(i),S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,put(at,L.one(at,roots,xs,other),S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)),
      L.source(T.minus(),roots,at,xs,other,i,v),unchecked(at,roots,xs,other,i,v)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,L.source(T.minus(),roots,at,xs,other,i,v),L.attach(roots,T.source(at,xs,other,i,v)),L.beside(roots,at,xs,other,i,v)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,T.source(at,xs,other,i,v),T.record(at,T.written(T.minus(),xs,i,v),other),T.result(at,xs,other,i,v,long,sign,low)) :
    {L.attach(roots,_) == goal : S.Value}
    {==}

def saved(+neg: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, +v: Nat,
          up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
          known: Known(xs,ys,i,j,n,neg)) ->
  {S.choose(S.bit(Bool.not(neg)),put(True{},L.receiver(roots,xs,ys),K.next(S.word(i)),S.word(i),S.word(v)),
     S.seq(K.decoded(i),put(False{},L.receiver(roots,xs,ys),K.next(K.decoded(i)),K.decoded(i),S.word(v)))) ==
   prepended(neg,roots,xs,ys,i,j,v) : S.Value}:
  match neg:
    case False{}:
      (facts,rest) = known
      written(True{},roots,xs,ys,i,v,up,facts)
    case True{}:
      (key,facts,rest) = known
      %Equal.sym(S.Value,K.decoded(i),S.word(j),key) :
        {S.seq(_,put(False{},L.receiver(roots,xs,ys),K.next(_),_,S.word(v))) == prepended(True{},roots,xs,ys,i,j,v) : S.Value}
        written(False{},roots,ys,xs,j,v,lo({==}),facts)

def Prefix(+rows: List<&2,List<&2,Nat>>) -> Type:
  {S.descending(rows,0n,3n,True{}) == True{} : Bool}

def routed(+rows: List<&2,List<&2,Nat>>, +b: Nat, +c: Nat, +x: Nat, route: P.Route(S.rows(rows),rows,3n,True{},x)) ->
  {S.in_list(1n+S.rows(rows),rows,3n,L.wanted(b,c),x) == S.bit(member(1n+S.rows(rows),rows,b,c,x)) : S.Value}:
  (+ids,path,room) = route
  walk(ids,1n+S.rows(rows),rows,b,c,x,path,room)

def true(+b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_)
    Unit{}

def searched(+rows: List<&2,List<&2,Nat>>, +b: Nat, +c: Nat, +x: Nat, sorted: Prefix(rows), inside: {S.prior(x,S.rows(rows)) == True{} : Bool}) ->
  {S.in_list(1n+S.rows(rows),rows,3n,L.wanted(b,c),x) == S.bit(member(1n+S.rows(rows),rows,b,c,x)) : S.Value}:
  routed(rows,b,c,x,P.start(rows,3n,True{},x,
    (true(S.descending(rows,0n,3n,True{}),sorted),true(S.prior(x,S.rows(rows)),inside))))

def stored(+neg: Bool, +roots: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, +v: Nat, +size: Nat,
           +up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
           known: Known(xs,ys,i,j,n,neg), fits: {K.fit(size) == True{} : Bool}, same: {B.low(32n,size) == v : Nat}) ->
  {index(L.receiver(roots,xs,ys),i,S.cast32(S.Exact{},S.word(size))) == prepended(neg,roots,xs,ys,i,j,v) : S.Value}:
  +old = L.receiver(roots,xs,ys)
  +goal = prepended(neg,roots,xs,ys,i,j,v)
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(size)),S.word(B.low(32n,size)),K.cast(size,fits)) : {index(old,i,_) == goal : S.Value}
  %Equal.sym(Nat,B.low(32n,size),v,same) : {index(old,i,S.word(_)) == goal : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),neg,up) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),put(True{},old,K.next(S.word(i)),S.word(i),S.word(v)),
       S.seq(K.decoded(i),put(False{},old,K.next(K.decoded(i)),K.decoded(i),S.word(v)))) == goal : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.order(neg,False{},i,0n)),Bool.not(neg),K.sign(neg,i)) :
    {S.choose(S.bit(_),put(True{},old,K.next(S.word(i)),S.word(i),S.word(v)),
       S.seq(K.decoded(i),put(False{},old,K.next(K.decoded(i)),K.decoded(i),S.word(v)))) == goal : S.Value}
    saved(neg,roots,xs,ys,i,j,n,v,up,lo,known)

def arm(+hit: Bool, +same: S.Value, +fresh: S.Value, +answer: S.Value, last: {fresh == answer : S.Value}) ->
  {S.choose(S.bit(hit),same,fresh) == Bool.pick(S.Value,hit,same,answer) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: last

def complete(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +c: Nat, +id: Nat,
             +old: S.Atom, +up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             known: Known(xs,ys,i,j,S.rows(rows),neg), fits: {K.fit(S.rows(rows)) == True{} : Bool}, same: {B.low(32n,S.rows(rows)) == id : Nat},
             sorted: Prefix(rows), valid: Valid(old,S.rows(rows))) ->
  {model(rows,xs,ys,i,S.Good{old},S.word(a),S.word(b),S.word(c)) ==
   Bool.pick(S.Value,listed(rows,old,b,c),L.receiver(rows,xs,ys),
     prepended(neg,S.extend_cells(rows,row(a,b,c,link(old))),xs,ys,i,j,id)) : S.Value}:
  match old:
    case S.Limit{True{},0n}: stored(neg,S.extend_cells(rows,row(a,b,c,S.Ones{32n})),xs,ys,i,j,S.rows(rows),id,S.rows(rows),up,lo,known,fits,same)
    case S.Word{x}:
      (fit,inside) = valid
      +roots = S.extend_cells(rows,row(a,b,c,S.Scalar{B.low(32n,x)}))
      +hit = member(1n+S.rows(rows),rows,b,c,x)
      +goal = Bool.pick(S.Value,hit,L.receiver(rows,xs,ys),prepended(neg,roots,xs,ys,i,j,id))
      %Equal.sym(S.Value,S.in_list(1n+S.rows(rows),rows,3n,L.wanted(b,c),x),S.bit(hit),searched(rows,b,c,x,sorted,inside)) :
        {S.choose(_,L.receiver(rows,xs,ys),appended(rows,xs,ys,i,cells(S.word(a),S.word(b),S.word(c),S.cast32(S.Exact{},S.word(x))))) == goal : S.Value}
      %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(x)),S.word(B.low(32n,x)),K.cast(x,fit)) :
        {S.choose(S.bit(hit),L.receiver(rows,xs,ys),appended(rows,xs,ys,i,cells(S.word(a),S.word(b),S.word(c),_))) == goal : S.Value}
      arm(hit,L.receiver(rows,xs,ys),appended(rows,xs,ys,i,cells(S.word(a),S.word(b),S.word(c),S.word(B.low(32n,x)))),
        prepended(neg,roots,xs,ys,i,j,id),
        stored(neg,roots,xs,ys,i,j,S.rows(rows),id,S.rows(rows),up,lo,known,fits,same))
    case S.Limit{False{},_}: match valid:
    case S.Limit{True{},1n+_}: match valid:
    case S.Bit{_}: match valid:
    case S.Power{_}: match valid:
    case S.Flags{_}: match valid:
    case S.Int{_,_}: match valid:
    case S.Float{_,_}: match valid:
    case S.View{_,_,_}: match valid:
    case S.Pair{_,_}: match valid:
    case S.Buffer{_,_}: match valid:
    case S.Table{_}: match valid:
    case S.Row{_}: match valid:
    case S.PendingRow{_}: match valid:
    case S.EmptyRecord{}: match valid:
    case S.Field{_,_,_}: match valid:

def Conjuncts(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +v: S.Value) -> Type:
  {a == True{} : Bool} & {b == True{} : Bool} & {c == True{} : Bool} & {d == True{} : Bool} & {e == True{} : Bool} & {v == S.bit(True{}) : S.Value}

def conjuncts(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +v: S.Value,
             ok: {both(a,both(b,both(c,both(d,both(e,v))))) == S.bit(True{}) : S.Value}) -> Conjuncts(a,b,c,d,e,v):
  match a b c d e:
    case True{} True{} True{} True{} True{}: ({==},{==},{==},{==},{==},ok)
    case False{} _ _ _ _: Empty.absurd(Conjuncts(False{},b,c,d,e,v),E.conflict(K.holds(False{},ok)))
    case True{} False{} _ _ _: Empty.absurd(Conjuncts(True{},False{},c,d,e,v),E.conflict(K.holds(False{},ok)))
    case True{} True{} False{} _ _: Empty.absurd(Conjuncts(True{},True{},False{},d,e,v),E.conflict(K.holds(False{},ok)))
    case True{} True{} True{} False{} _: Empty.absurd(Conjuncts(True{},True{},True{},False{},e,v),E.conflict(K.holds(False{},ok)))
    case True{} True{} True{} True{} False{}: Empty.absurd(Conjuncts(True{},True{},True{},True{},False{},v),E.conflict(K.holds(False{},ok)))

def sound(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, known: Known(xs,ys,i,j,n,neg)) ->
  Valid(head(neg,xs,ys,i,j),n):
  match neg:
    case False{}:
      (facts,valid) = known
      valid
    case True{}:
      (key,facts,valid) = known
      valid

def opened(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
           +a: S.Value, +b: S.Value, +c: S.Value, +x: Nat, +y: Nat, +z: Nat, +old: S.Value, +atom: S.Atom, +answer: S.Value,
           first: {a == S.word(x) : S.Value}, second: {b == S.word(y) : S.Value}, third: {c == S.word(z) : S.Value},
           read: {old == S.Good{atom} : S.Value},
           rest: {model(rows,xs,ys,i,S.Good{atom},S.word(x),S.word(y),S.word(z)) == answer : S.Value}) ->
  {model(rows,xs,ys,i,old,a,b,c) == answer : S.Value}:
  %Equal.sym(S.Value,a,S.word(x),first) : {model(rows,xs,ys,i,old,_,b,c) == answer : S.Value}
  %Equal.sym(S.Value,b,S.word(y),second) : {model(rows,xs,ys,i,old,S.word(x),_,c) == answer : S.Value}
  %Equal.sym(S.Value,c,S.word(z),third) : {model(rows,xs,ys,i,old,S.word(x),S.word(y),_) == answer : S.Value}
  %Equal.sym(S.Value,old,S.Good{atom},read) : {model(rows,xs,ys,i,_,S.word(x),S.word(y),S.word(z)) == answer : S.Value}
    rest

def fetched(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat,
            +up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
            known: Known(xs,ys,i,j,n,neg)) -> {reads(xs,ys,i) == S.Good{head(neg,xs,ys,i,j)} : S.Value}:
  +goal : S.Value = S.Good{head(neg,xs,ys,i,j)}
  %Equal.sym(Bool,Z.high(63n,i),neg,up) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),read(xs,S.word(i)),S.bind(K.decoded(i),+v => read(ys,v))) == goal : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.order(neg,False{},i,0n)),Bool.not(neg),K.sign(neg,i)) :
    {S.choose(S.bit(_),read(xs,S.word(i)),S.bind(K.decoded(i),+v => read(ys,v))) == goal : S.Value}
    looked(neg,xs,ys,i,j,n,up,lo,known)

# The two facts about the index of a negative key, as reusable data.
def Index(+i: Nat, +j: Nat) -> Data:
  {Bool.pick(Nat,Z.high(63n,i),S.difference(64n,0n,i),1n+j) == 1n+j : Nat}

def Low(+i: Nat, +j: Nat) -> Data:
  {Bool.and(Z.high(63n,i),Z.high(63n,j)) == False{} : Bool}

def indexed(+b: Bool, +x: Nat, +y: Nat, known: {b == True{} : Bool} -> {x == y : Nat}) -> {Bool.pick(Nat,b,x,y) == y : Nat}:
  match b:
    case True{}: known({==})
    case False{}: {==}

def lowered(+b: Bool, +c: Bool, known: {b == True{} : Bool} -> {c == False{} : Bool}) -> {Bool.and(b,c) == False{} : Bool}:
  match b:
    case True{}: known({==})
    case False{}: {==}

def equal(+b: Bool, +x: Nat, +y: Nat, ok: {Bool.pick(Nat,b,x,y) == y : Nat}, on: {b == True{} : Bool}) -> {x == y : Nat}:
  match b:
    case True{}: ok
    case False{}: Empty.absurd({x == y : Nat},E.conflict(on))

def lower(+b: Bool, +c: Bool, ok: {Bool.and(b,c) == False{} : Bool}, on: {b == True{} : Bool}) -> {c == False{} : Bool}:
  match b:
    case True{}: ok
    case False{}: Empty.absurd({c == False{} : Bool},E.conflict(on))

def Selection(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat) -> Data:
  {S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),side(xs,n,S.word(i)),side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}

def recall(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, +same: Index(i,j), +lo: Low(i,j),
           +ok: Selection(xs,ys,i,n)) -> Known(xs,ys,i,j,n,Z.high(63n,i)):
  known(xs,ys,i,j,n,on => equal(Z.high(63n,i),S.difference(64n,0n,i),1n+j,same,on),
    on => lower(Z.high(63n,i),Z.high(63n,j),lo,on),ok)

def finished(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Nat, +c: Nat,
             +same: Index(i,j), +lo: Low(i,j),
             ka: {K.fit(i) == True{} : Bool}, kb: {K.fit(b) == True{} : Bool}, kc: {K.fit(c) == True{} : Bool},
             kn: {K.fit(S.rows(rows)) == True{} : Bool}, sorted: Prefix(rows), +ok: Selection(xs,ys,i,S.rows(rows))) ->
  {model(rows,xs,ys,i,reads(xs,ys,i),S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c))) ==
   after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)) : S.Value}:
  +neg = Z.high(63n,i)
  +n = S.rows(rows)
  +old = head(neg,xs,ys,i,j)
  opened(rows,xs,ys,i,j,S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c)),
    B.low(32n,i),B.low(32n,b),B.low(32n,c),reads(xs,ys,i),old,
    after(neg,rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)),
    K.cast(i,ka),K.cast(b,kb),K.cast(c,kc),
    fetched(neg,xs,ys,i,j,n,{==},on => lower(neg,Z.high(63n,j),lo,on),recall(xs,ys,i,j,n,same,lo,ok)),
    complete(neg,rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c),B.low(32n,n),old,{==},on => lower(neg,Z.high(63n,j),lo,on),
      recall(xs,ys,i,j,n,same,lo,ok),kn,{==},sorted,sound(neg,xs,ys,i,j,n,recall(xs,ys,i,j,n,same,lo,ok))))

def separated(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Nat, +c: Nat,
              +same: Index(i,j), +lo: Low(i,j),
              parts: Conjuncts(K.fit(i),K.fit(b),K.fit(c),K.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),
                S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),side(xs,S.rows(rows),S.word(i)),side(ys,S.rows(rows),K.decoded(i))))) ->
  {model(rows,xs,ys,i,reads(xs,ys,i),S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c))) ==
   after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)) : S.Value}:
  (ka,kb,kc,kn,sorted,ok) = parts
  finished(rows,xs,ys,i,j,b,c,same,lo,ka,kb,kc,kn,sorted,ok)

def result(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Nat, +c: Nat,
           same: {Z.high(63n,i) == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
           lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
           ok: {entry(rows,xs,ys,i,b,c) == S.bit(True{}) : S.Value}) ->
  {model(rows,xs,ys,i,reads(xs,ys,i),S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},S.word(b)),S.cast32(S.Exact{},S.word(c))) ==
   after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)) : S.Value}:
  separated(rows,xs,ys,i,j,b,c,indexed(Z.high(63n,i),S.difference(64n,0n,i),1n+j,same),lowered(Z.high(63n,i),Z.high(63n,j),lo),
    conjuncts(K.fit(i),K.fit(b),K.fit(c),K.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),
      S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),side(xs,S.rows(rows),S.word(i)),side(ys,S.rows(rows),K.decoded(i))),ok))
