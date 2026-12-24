import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Threshold.bend as Th
import ./Residue.bend as R
import ./RowRange.bend as D
import ./RowBound.bend as H

# A search of the active prefix of a table for a row that matches a key
# of several cells. The rule says which columns are compared. The rule
# for a relation between two pairs carries its own key. The pairs may
# stand in either order in a row that is not ordered, and the two flags
# must agree.
type Rule is Data:
  Cells{columns: List<&2,Nat>}
  Related{a: Nat, f: Nat, b: Nat, g: Nat, ordered: Bool, stable: Bool}

def equal(columns: List<&2,Nat>, ks: List<&2,Nat>, row: List<&2,Nat>) -> Bool:
  match columns ks:
    case c <> [] k <> _: Nat.is_eq(S.cell(row,c),k)
    case c <> cs k <> t:
      +row = row
      Bool.and(Nat.is_eq(S.cell(row,c),k),equal(cs,t,row))
    case _ _: True{}

def joins(+row: List<&2,Nat>, a: Nat, f: Nat, b: Nat, g: Nat) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),a),Bool.and(Nat.is_eq(S.cell(row,1n),f),Bool.and(Nat.is_eq(S.cell(row,3n),b),Nat.is_eq(S.cell(row,4n),g))))

def differs(cell: Nat, +flag: Bool) -> Bool:
  Bool.pick(Bool,Nat.is_ne(cell,0n),Bool.not(flag),flag)

def related(+row: List<&2,Nat>, +a: Nat, +f: Nat, +b: Nat, +g: Nat, +ordered: Bool, stable: Bool) -> Bool:
  Bool.and(Bool.not(Bool.or(differs(S.cell(row,6n),ordered),differs(S.cell(row,7n),stable))),
    Bool.or(joins(row,a,f,b,g),Bool.and(Bool.not(ordered),joins(row,b,g,a,f))))

def hit(r: Rule, ks: List<&2,Nat>, row: List<&2,Nat>) -> Bool:
  match r:
    case Cells{columns}: equal(columns,ks,row)
    case Related{a,f,b,g,o,s}: related(row,a,f,b,g,o,s)

# The specification has no arithmetic that can fail and reads no row
# outside the prefix.
def any(+r: Rule, n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ks: List<&2,Nat>) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k: Bool.pick(Bool,Nat.is_lt(i,limit),Bool.pick(Bool,hit(r,ks,S.row_at(xs,i)),True{},any(r,k,1n+i,limit,xs,ks)),False{})

def seen(+r: Rule, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +ks: List<&2,Nat>) -> Bool:
  any(r,S.rows(xs),0n,limit,xs,ks)

# The same search with the checks of the program.
def decide(inside: Bool, found: Bool, more: S.Value) -> S.Value:
  S.within(inside,S.choose(S.bit(found),S.bit(True{}),more))

def find(+r: Rule, n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +ks: List<&2,Nat>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),decide(Nat.is_lt(i,S.rows(xs)),hit(r,ks,S.row_at(xs,i)),
        S.seq(D.increment(p,i),find(r,k,p,xs,limit,ks,D.next(i)))),S.bit(False{}))

def start(+r: Rule, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +ks: List<&2,Nat>, +p: S.Policy) -> S.Value:
  find(r,1n+S.rows(xs),p,xs,limit,ks,0n)

def stopped(order: Cmp, +i: Nat, +limit: Nat, body: S.Value,
            cmp: {Nat.cmp(i,limit) == order : Cmp}, room: D.enough(0n,i,limit)) ->
  {S.choose(S.bit(Cmp.is_lt(order)),body,S.bit(False{})) == S.bit(False{}) : S.Value}:
  match order:
    case LT{}:
      below : {Nat.is_lt(i,limit) == True{} : Bool} =
        %Equal.sym(Cmp,Nat.cmp(i,limit),LT{},cmp) : {Cmp.is_lt(_) == True{} : Bool} {==}
      Empty.absurd({S.choose(S.bit(Cmp.is_lt(LT{})),body,S.bit(False{})) == S.bit(False{}) : S.Value},
        D.impossible(i,limit,H.less(i,limit,below),room))
    case EQ{}: {==}
    case GT{}: {==}

def step(order: Cmp, +body: S.Value, +next: Bool,
         proof: {Cmp.is_lt(order) == True{} : Bool} -> {body == S.bit(next) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(order)),body,S.bit(False{})) == S.bit(Bool.pick(Bool,Cmp.is_lt(order),next,False{})) : S.Value}:
  match order:
    case LT{}: proof({==})
    case EQ{}: {==}
    case GT{}: {==}

def chosen(found: Bool, +rest: Bool) ->
  {decide(True{},found,S.bit(rest)) == S.bit(Bool.pick(Bool,found,True{},rest)) : S.Value}:
  match found:
    case True{}: {==}
    case False{}: {==}

def advance(+r: Rule, +k: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ks: List<&2,Nat>,
            +inside: {Nat.is_lt(i,limit) == True{} : Bool}, small: Z.Below(limit,Z.weight(63n)), bounded: Z.Below(limit,1n+S.rows(xs)),
            rec: Z.Below(1n+i,Z.weight(63n)) ->
              {find(r,1n+k,S.Exact{},xs,limit,ks,1n+i) == S.bit(any(r,k,1n+i,limit,xs,ks)) : S.Value}) ->
  {decide(Nat.is_lt(i,S.rows(xs)),hit(r,ks,S.row_at(xs,i)),S.seq(D.increment(S.Exact{},i),find(r,1n+k,S.Exact{},xs,limit,ks,D.next(i)))) ==
   S.bit(Bool.pick(Bool,hit(r,ks,S.row_at(xs,i)),True{},any(r,k,1n+i,limit,xs,ks))) : S.Value}:
  +got = hit(r,ks,S.row_at(xs,i))
  +rest = any(r,k,1n+i,limit,xs,ks)
  +out : S.Value = S.bit(Bool.pick(Bool,got,True{},rest))
  +size = S.rows(xs)
  +inc = D.increment(S.Exact{},i)
  +fit = H.room(Z.weight(63n),i,limit,inside,small)
  +run = find(r,1n+k,S.Exact{},xs,limit,ks,D.next(i))
  %Equal.sym(Bool,Nat.is_lt(i,size),True{},R.smaller(i,size,Th.grow(i,limit,size,H.less(i,limit,inside),bounded))) :
    {decide(_,got,S.seq(inc,run)) == out : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),H.one(i,fit)) : {decide(True{},got,S.seq(_,run)) == out : S.Value}
  %Equal.sym(Nat,D.next(i),1n+i,D.incremented(i,H.less(1n+i,Z.weight(63n),fit))) :
    {decide(True{},got,find(r,1n+k,S.Exact{},xs,limit,ks,_)) == out : S.Value}
  %Equal.sym(S.Value,find(r,1n+k,S.Exact{},xs,limit,ks,1n+i),S.bit(rest),rec(H.less(1n+i,Z.weight(63n),fit))) :
    {decide(True{},got,_) == out : S.Value}
  chosen(got,rest)

def exact(+r: Rule, n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ks: List<&2,Nat>,
          current: Z.Below(i,Z.weight(63n)), +small: {Nat.is_lt(limit,Z.weight(63n)) == True{} : Bool},
          +end: {Nat.is_lt(limit,1n+S.rows(xs)) == True{} : Bool}, bound: D.enough(n,i,limit)) ->
  {find(r,1n+n,S.Exact{},xs,limit,ks,i) == S.bit(any(r,n,i,limit,xs,ks)) : S.Value}:
  match n:
    case 0n:
      +body = decide(Nat.is_lt(i,S.rows(xs)),hit(r,ks,S.row_at(xs,i)),S.seq(D.increment(S.Exact{},i),S.Fault{}))
      %Equal.sym(Cmp,Z.compare(i,limit),Nat.cmp(i,limit),D.same(True{},i,limit,current,H.less(limit,Z.weight(63n),small))) :
        {S.choose(S.bit(Cmp.is_lt(_)),body,S.bit(False{})) == S.bit(False{}) : S.Value}
      stopped(Nat.cmp(i,limit),i,limit,body,{==},bound)
    case 1n+ +k:
      +got = hit(r,ks,S.row_at(xs,i))
      +next = Bool.pick(Bool,got,True{},any(r,k,1n+i,limit,xs,ks))
      +body = decide(Nat.is_lt(i,S.rows(xs)),got,S.seq(D.increment(S.Exact{},i),find(r,1n+k,S.Exact{},xs,limit,ks,D.next(i))))
      %Equal.sym(Cmp,Z.compare(i,limit),Nat.cmp(i,limit),D.same(True{},i,limit,current,H.less(limit,Z.weight(63n),small))) :
        {S.choose(S.bit(Cmp.is_lt(_)),body,S.bit(False{})) == S.bit(Bool.pick(Bool,Nat.is_lt(i,limit),next,False{})) : S.Value}
      step(Nat.cmp(i,limit),body,next,
        +ok => advance(r,k,i,limit,xs,ks,ok,H.less(limit,Z.weight(63n),small),H.less(limit,1n+S.rows(xs),end),
          p => exact(r,k,1n+i,limit,xs,ks,p,small,end,D.forward(k,i,limit,bound))))

# A limit that fits the table makes the search total.
def total(+r: Rule, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +ks: List<&2,Nat>, valid: D.admitted(limit,xs)) ->
  {start(r,xs,limit,ks,S.Exact{}) == S.bit(seen(r,xs,limit,ks)) : S.Value}:
  (p,s) = valid
  +size = S.rows(xs)
  +end = R.smaller(limit,1n+size,s)
  exact(r,size,0n,limit,xs,ks,Unit{},R.smaller(limit,Z.weight(63n),p),end,
    Th.grow(limit,1n+size,1n+Nat.add(size,0n),H.less(limit,1n+size,end),D.start(size,0n)))

def either(a: Bool, +b: Bool, ok: {b == True{} : Bool}) -> {Bool.pick(Bool,a,True{},b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def once(+i: Nat, +limit: Nat, ok: {Nat.is_lt(1n+i,limit) == True{} : Bool}) -> {Nat.is_lt(i,limit) == True{} : Bool}:
  match i limit:
    case _ 0n: ok
    case 0n 1n+k: {==}
    case 1n+j 1n+k: once(j,k,ok)

def before(d: Nat, +i: Nat, +limit: Nat, ok: {Nat.is_lt(1n+Nat.add(d,i),limit) == True{} : Bool}) -> {Nat.is_lt(i,limit) == True{} : Bool}:
  match d:
    case 0n: once(i,limit,ok)
    case 1n+ +e: before(e,i,limit,once(1n+Nat.add(e,i),limit,ok))

# A matching row before the limit is found.
def present(+r: Rule, n: Nat, j: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ks: List<&2,Nat>,
            fuel: Z.Below(j,n), +below: {Nat.is_lt(Nat.add(j,i),limit) == True{} : Bool},
            +match_at: {hit(r,ks,S.row_at(xs,Nat.add(j,i))) == True{} : Bool}) ->
  {any(r,n,i,limit,xs,ks) == True{} : Bool}:
  match n j:
    case 0n +d: Empty.absurd({False{} == True{} : Bool},B.impossible(d,fuel))
    case 1n+ +k 0n:
      %Equal.sym(Bool,Nat.is_lt(i,limit),True{},below) :
        {Bool.pick(Bool,_,Bool.pick(Bool,hit(r,ks,S.row_at(xs,i)),True{},any(r,k,1n+i,limit,xs,ks)),False{}) == True{} : Bool}
      %Equal.sym(Bool,hit(r,ks,S.row_at(xs,i)),True{},match_at) :
        {Bool.pick(Bool,_,True{},any(r,k,1n+i,limit,xs,ks)) == True{} : Bool}
      {==}
    case 1n+ +k 1n+ +d:
      +moved = Equal.sym(Nat,Nat.add(d,1n+i),1n+Nat.add(d,i),A.right_succ(d,i))
      +later : {Nat.is_lt(Nat.add(d,1n+i),limit) == True{} : Bool} =
        %moved : {Nat.is_lt(_,limit) == True{} : Bool} below
      +there : {hit(r,ks,S.row_at(xs,Nat.add(d,1n+i))) == True{} : Bool} =
        %moved : {hit(r,ks,S.row_at(xs,_)) == True{} : Bool} match_at
      %Equal.sym(Bool,Nat.is_lt(i,limit),True{},before(d,i,limit,below)) :
        {Bool.pick(Bool,_,Bool.pick(Bool,hit(r,ks,S.row_at(xs,i)),True{},any(r,k,1n+i,limit,xs,ks)),False{}) == True{} : Bool}
      either(hit(r,ks,S.row_at(xs,i)),any(r,k,1n+i,limit,xs,ks),present(r,k,d,1n+i,limit,xs,ks,fuel,later,there))
