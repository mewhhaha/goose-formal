import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootStore.bend as R
import ./RootTables.bend as T
import ./RootCopy.bend as C
import ./RootPath.bend as P
import ./RootShare.bend as Share

# One visit of the source's walk, whatever evaluates it.
def step(+open: S.Value, +now: S.Value, +owner: S.Value, +later: S.Value) -> S.Value:
  S.choose(open,S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))),owner)

def gate(+order: Cmp, +same: Bool) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.bit(Bool.not(same)),S.bit(False{}))

def field(+inside: Bool, +rows: List<&2,List<&2,Nat>>, +at: Nat, +c: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(S.cell(S.row_at(rows,at),c))))

# The updated receiver and the next row of the list.
def left(+value: S.Value, +link: Nat) -> S.Value:
  S.apply(~S.pair,L.receiver(C.table(value,10n),C.table(value,11n),C.table(value,12n)),S.word(link))

def calling(+root: S.Value, +kind: S.Value, +link: S.Value, +call: S.Value) -> S.Value:
  S.seq(root,S.seq(kind,S.apply(~S.pair,S.seq(root,S.seq(kind,call)),link)))

def added(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +root: S.Value, +kind: S.Value) -> S.Value:
  R.model(rows,xs,ys,i,R.reads(xs,ys,i),S.cast32(S.Exact{},S.word(i)),S.cast32(S.Exact{},root),S.cast32(S.Exact{},kind))

def through(+now: S.Value, +value: S.Value, +link: Nat, +later: S.Value, +goal: S.Value, +same: {now == left(value,link) : S.Value},
            rest: {now == left(value,link) : S.Value} -> {later == goal : S.Value}) ->
  {S.seq(now,S.seq(S.second(now),S.seq(S.first(now),later))) == goal : S.Value}:
  %Equal.sym(S.Value,now,left(value,link),same) : {S.seq(_,S.seq(S.second(_),S.seq(S.first(_),later))) == goal : S.Value}
    rest(same)

def turn(+order: Cmp, +same: Bool, +now: S.Value, +value: S.Value, +link: Nat, +later: S.Value, +goal: S.Value, +owner: S.Value,
         fresh: {Cmp.is_lt(order) == False{} : Bool} -> {now == left(value,link) : S.Value},
         rest: {Cmp.is_lt(order) == False{} : Bool} -> {now == left(value,link) : S.Value} -> {later == goal : S.Value}) ->
  {step(gate(order,same),now,owner,later) == Bool.pick(S.Value,Bool.or(Cmp.is_lt(order),same),owner,goal) : S.Value}:
  match order same:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case GT{} True{}: {==}
    case EQ{} False{}: through(now,value,link,later,goal,fresh({==}),rest({==}))
    case GT{} False{}: through(now,value,link,later,goal,fresh({==}),rest({==}))

# R.after always leaves a receiver.
def Whole(+value: S.Value) -> Data:
  {value == L.receiver(C.table(value,10n),C.table(value,11n),C.table(value,12n)) : S.Value}

def leaves(+hit: Bool, +neg: Bool, +rows: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat) ->
  Whole(Bool.pick(S.Value,hit,L.receiver(rows,xs,ys),R.prepended(neg,zs,xs,ys,i,j,v))):
  match hit neg:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def whole(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +c: Nat) ->
  Whole(R.after(neg,rows,xs,ys,i,j,a,b,c)):
  +old = R.head(neg,xs,ys,i,j)
  leaves(R.listed(rows,old,b,c),neg,rows,S.extend_cells(rows,R.row(a,b,c,R.link(old))),xs,ys,i,j,B.low(32n,S.rows(rows)))

# A row that exists supplies its root, its kind and its link.
def supplied(+inside: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, +value: S.Value,
             here: {inside == True{} : Bool}, good: Whole(value),
             same: {added(rows,xs,ys,i,S.word(C.column(rows,at,1n)),S.word(C.column(rows,at,2n))) == value : S.Value}) ->
  {calling(field(inside,rows,at,1n),field(inside,rows,at,2n),field(inside,rows,at,3n),added(rows,xs,ys,i,field(inside,rows,at,1n),field(inside,rows,at,2n))) ==
   left(value,C.column(rows,at,3n)) : S.Value}:
  %Equal.sym(Bool,inside,True{},here) :
    {calling(field(_,rows,at,1n),field(_,rows,at,2n),field(_,rows,at,3n),added(rows,xs,ys,i,field(_,rows,at,1n),field(_,rows,at,2n))) == left(value,C.column(rows,at,3n)) : S.Value}
  %Equal.sym(S.Value,added(rows,xs,ys,i,S.word(C.column(rows,at,1n)),S.word(C.column(rows,at,2n))),value,same) :
    {S.apply(~S.pair,_,S.word(C.column(rows,at,3n))) == left(value,C.column(rows,at,3n)) : S.Value}
  %Equal.sym(S.Value,value,L.receiver(C.table(value,10n),C.table(value,11n),C.table(value,12n)),good) : {S.apply(~S.pair,_,S.word(C.column(rows,at,3n))) == left(value,C.column(rows,at,3n)) : S.Value}
    {==}

# check_add_root for a row of the list.
def visit(+n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +at: Nat,
          +same: R.Index(i,j), +lo: R.Low(i,j), fit: {K.fit(i) == True{} : Bool}, count: {K.fit(S.rows(rows)) == True{} : Bool},
          sorted: P.Sorted(rows), +side: R.Selection(xs,ys,i,S.rows(rows)), here: P.Visit(n,rows,at)) ->
  {calling(field(Nat.is_lt(at,S.rows(rows)),rows,at,1n),field(Nat.is_lt(at,S.rows(rows)),rows,at,2n),field(Nat.is_lt(at,S.rows(rows)),rows,at,3n),
     added(rows,xs,ys,i,field(Nat.is_lt(at,S.rows(rows)),rows,at,1n),field(Nat.is_lt(at,S.rows(rows)),rows,at,2n))) ==
   left(R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n))),C.column(rows,at,3n)) : S.Value}:
  (inside,one,two,rest) = here
  +b = C.column(rows,at,1n)
  +c = C.column(rows,at,2n)
  supplied(Nat.is_lt(at,S.rows(rows)),rows,xs,ys,i,at,R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)),inside,
    whole(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,b),B.low(32n,c)),
    R.finished(rows,xs,ys,i,j,b,c,same,lo,fit,one,two,count,sorted,side))

def onward(+n: Nat, +rows: List<&2,List<&2,Nat>>, +at: Nat, here: P.Visit(n,rows,at)) -> {P.good(n,rows,C.column(rows,at,3n)) == True{} : Bool}:
  (inside,one,two,rest) = here
  rest

def next(+n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +at: Nat,
         +same: R.Index(i,j), +lo: R.Low(i,j), room: P.Room(31n,1n+n,S.rows(rows)), sorted: P.Sorted(rows), side: R.Selection(xs,ys,i,S.rows(rows)), here: P.Visit(n,rows,at)) ->
  Share.Next(n,R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n))),i,C.column(rows,at,3n)):
  Share.preserved(n,Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n)),C.column(rows,at,3n),
    {==},same,lo,onward(n,rows,at,here),room,sorted,side)

def ended(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat, held: Share.Held(0n,rows,xs,ys,i,at)) -> Empty:
  (good,rest) = held
  E.conflict(good)

# The tables after the visit of row `at`.
def then(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +at: Nat) -> S.Value:
  R.after(Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n)))
