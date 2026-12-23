import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./MemoRows.bend as M
import ./NodeLinks.bend as N
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootStore.bend as R
import ./RootTables.bend as T
import ./RootCopy.bend as C
import ./RootPath.bend as P

# The rows of the source's list are visited in order until the list ends
# or reaches the row that was the destination's head at the start. Each
# visited root and kind is added for the destination, as R.after states.
# No list visits a row twice, so one visit more than there are rows is
# enough. The model faults when it runs out of visits, so the proof also
# shows that the first case below is never reached.
def copies(fuel: Nat, +neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +at: Nat, +stop: Nat) -> S.Value:
  match fuel:
    case 0n: L.receiver(rows,xs,ys)
    case 1n+n:
      +value = R.after(neg,rows,xs,ys,i,j,a,B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n)))
      Bool.pick(S.Value,Bool.or(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop)),L.receiver(rows,xs,ys),
        copies(n,neg,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,j,a,C.column(rows,at,3n),stop))

# The source has a list from row x on. A destination without a list takes
# over that head, so both keys share the rows.
def over(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +x: Nat, own: S.Atom) -> S.Value:
  match own:
    case S.Word{+y}: Bool.pick(S.Value,Nat.is_eq(y,x),L.receiver(rows,xs,ys),Bool.pick(S.Value,Cmp.is_lt(Z.compare(y,0n)),
      R.prepended(neg,rows,xs,ys,i,j,B.low(32n,x)),copies(1n+S.rows(rows),neg,rows,xs,ys,i,j,a,x,y)))
    case _: R.prepended(neg,rows,xs,ys,i,j,B.low(32n,x))

def result(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, from: S.Atom, own: S.Atom) -> S.Value:
  match from:
    case S.Word{+x}: Bool.pick(S.Value,Cmp.is_lt(Z.compare(x,0n)),L.receiver(rows,xs,ys),over(neg,rows,xs,ys,i,j,a,x,own))
    case _: L.receiver(rows,xs,ys)

# The outcome for a destination a with index i and a source b with index
# j. An index only matters for a negative key.
def copied(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +b: Nat, +j: Nat) -> S.Value:
  result(Z.high(63n,a),rows,xs,ys,a,i,B.low(32n,a),R.head(Z.high(63n,b),xs,ys,b,j),R.head(Z.high(63n,a),xs,ys,a,i))

# Every outcome is a receiver.
def Answered(+v: S.Value) -> Type:
  (&x:S.Atom -> {v == S.Good{x} : S.Value})

def same(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> Answered(L.receiver(rows,xs,ys)):
  (S.Field{10n,S.Table{rows},S.Field{11n,S.Table{xs},S.Field{12n,S.Table{ys},S.EmptyRecord{}}}},{==})

def headed(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat) -> Answered(R.prepended(neg,rows,xs,ys,i,j,v)):
  match neg:
    case True{}: same(rows,xs,T.written(T.minus(),ys,j,v))
    case False{}: same(rows,T.written(T.minus(),xs,i,v),ys)

def pick(+b: Bool, +v: S.Value, +w: S.Value, one: Answered(v), two: Answered(w)) -> Answered(Bool.pick(S.Value,b,v,w)):
  match b:
    case True{}: one
    case False{}: two

def walked(fuel: Nat, +neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +at: Nat, +stop: Nat) -> Answered(copies(fuel,neg,rows,xs,ys,i,j,a,at,stop)):
  match fuel:
    case 0n: same(rows,xs,ys)
    case 1n+ +n:
      +value = R.after(neg,rows,xs,ys,i,j,a,B.low(32n,C.column(rows,at,1n)),B.low(32n,C.column(rows,at,2n)))
      pick(Bool.or(Cmp.is_lt(Z.compare(at,0n)),Nat.is_eq(at,stop)),L.receiver(rows,xs,ys),copies(n,neg,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,j,a,C.column(rows,at,3n),stop),
        same(rows,xs,ys),walked(n,neg,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,j,a,C.column(rows,at,3n),stop))

def joining(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +x: Nat, own: S.Atom) -> Answered(over(neg,rows,xs,ys,i,j,a,x,own)):
  match own:
    case S.Word{+y}:
      +put = R.prepended(neg,rows,xs,ys,i,j,B.low(32n,x))
      +copy = copies(1n+S.rows(rows),neg,rows,xs,ys,i,j,a,x,y)
      pick(Nat.is_eq(y,x),L.receiver(rows,xs,ys),Bool.pick(S.Value,Cmp.is_lt(Z.compare(y,0n)),put,copy),same(rows,xs,ys),
        pick(Cmp.is_lt(Z.compare(y,0n)),put,copy,headed(neg,rows,xs,ys,i,j,B.low(32n,x)),walked(1n+S.rows(rows),neg,rows,xs,ys,i,j,a,x,y)))
    case S.Limit{_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Bit{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Power{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Flags{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Int{_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Float{_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.View{_,_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Pair{_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Buffer{_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Table{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Row{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.PendingRow{_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.EmptyRecord{}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))
    case S.Field{_,_,_}: headed(neg,rows,xs,ys,i,j,B.low(32n,x))

def ends(+neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, from: S.Atom, +own: S.Atom) -> Answered(result(neg,rows,xs,ys,i,j,a,from,own)):
  match from:
    case S.Word{+x}: pick(Cmp.is_lt(Z.compare(x,0n)),L.receiver(rows,xs,ys),over(neg,rows,xs,ys,i,j,a,x,own),same(rows,xs,ys),joining(neg,rows,xs,ys,i,j,a,x,own))
    case S.Limit{_,_}: same(rows,xs,ys)
    case S.Bit{_}: same(rows,xs,ys)
    case S.Power{_}: same(rows,xs,ys)
    case S.Flags{_}: same(rows,xs,ys)
    case S.Int{_,_}: same(rows,xs,ys)
    case S.Float{_,_}: same(rows,xs,ys)
    case S.View{_,_,_}: same(rows,xs,ys)
    case S.Pair{_,_}: same(rows,xs,ys)
    case S.Buffer{_,_}: same(rows,xs,ys)
    case S.Table{_}: same(rows,xs,ys)
    case S.Row{_}: same(rows,xs,ys)
    case S.PendingRow{_}: same(rows,xs,ys)
    case S.EmptyRecord{}: same(rows,xs,ys)
    case S.Field{_,_,_}: same(rows,xs,ys)

def answered(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +b: Nat, +j: Nat) -> Answered(copied(rows,xs,ys,a,i,b,j)):
  ends(Z.high(63n,a),rows,xs,ys,a,i,B.low(32n,a),R.head(Z.high(63n,b),xs,ys,b,j),R.head(Z.high(63n,a),xs,ys,a,i))

# The entry condition of a head array, put together from its facts.
def positive(+high: Bool, +n: Nat, on: {high == False{} : Bool}) -> {Cmp.is_ge(Z.order(high,False{},n,0n)) == True{} : Bool}:
  %Equal.sym(Bool,high,False{},on) : {Cmp.is_ge(Z.order(_,False{},n,0n)) == True{} : Bool}
    K.nonnegative(n)

def joined(+a: S.Value, +b: S.Value, one: {a == S.bit(True{}) : S.Value}, two: {b == S.bit(True{}) : S.Value}) -> {R.and(a,b) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,a,S.bit(True{}),one) : {R.and(_,b) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,b,S.bit(True{}),two) : {R.and(S.bit(True{}),_) == S.bit(True{}) : S.Value}
    {==}

def limited(+sure: Bool, +t: Nat, one: {sure == True{} : Bool}, two: {Z.high(32n,t) == False{} : Bool}) -> {K.limited(S.checked(sure,t)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,sure,True{},one) : {K.limited(S.checked(_,t)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Z.high(32n,t),False{},two) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==}

def either(+a: Bool, +b: Bool, ok: {Bool.or(a,b) == True{} : Bool}) -> {R.or(S.bit(a),S.bit(b)) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: %Equal.sym(Bool,b,True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value} {==}

def shown(+fit: Bool, one: {fit == True{} : Bool}) -> {S.bit(fit) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,fit,True{},one) : {S.bit(_) == S.bit(True{}) : S.Value}
    {==}

def within(+x: Nat, +n: Nat, valid: {K.fit(x) == True{} : Bool} & {S.prior(x,n) == True{} : Bool}) ->
  {R.and(R.fits(S.word(x)),R.or(S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(0n)),S.binary(S.Lt{},S.Exact{},S.word(x),S.word(n)))) == S.bit(True{}) : S.Value}:
  (fit,inside) = valid
  joined(S.bit(K.fit(x)),R.or(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.bit(Nat.is_lt(x,n))),shown(K.fit(x),fit),
    either(Cmp.is_lt(Z.compare(x,0n)),Nat.is_lt(x,n),inside))

def bounded(+order: Cmp, +v: Nat, +n: Nat,
            valid: R.Valid(Bool.pick(S.Atom,Cmp.is_lt(order),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n}),n)) -> {R.bounds(order,v,n) == S.bit(True{}) : S.Value}:
  match order:
    case LT{}: within(B.extend(31n,32n,v),n,valid)
    case EQ{}: {==}
    case GT{}: {==}

def reached(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +long: {Z.high(63n,S.rows(xs)) == False{} : Bool},
            +sign: {Z.high(63n,i) == False{} : Bool}, valid: R.Valid(T.lookup(xs,i),n)) -> {R.reached(xs,n,S.word(i)) == S.bit(True{}) : S.Value}:
  +size = S.rows(xs)
  +v = S.cell(S.row_at(xs,i),0n)
  +x = S.widen32(S.within(Nat.is_lt(i,size),S.word(v)))
  +tests = R.and(R.fits(x),R.or(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.binary(S.Lt{},S.Exact{},x,S.word(n))))
  %Equal.sym(Bool,Z.high(63n,size),False{},long) : {R.or(S.bit(Cmp.is_ge(Z.order(Z.high(63n,i),_,i,size))),tests) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {R.or(S.bit(Cmp.is_ge(Z.order(_,False{},i,size))),tests) == S.bit(True{}) : S.Value}
    bounded(Nat.cmp(i,size),v,n,
      %long : R.Valid(Bool.pick(S.Atom,Bool.and(Bool.not(_),Nat.is_lt(i,size)),S.Word{B.extend(31n,32n,v)},S.Limit{True{},0n}),n)
        valid)

def side(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
         sure: {K.safe(i) == True{} : Bool}, low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}, valid: R.Valid(T.lookup(xs,i),n)) ->
  {R.side(xs,n,S.word(i)) == S.bit(True{}) : S.Value}:
  +rest = R.and(K.limited(K.next(S.word(i))),R.reached(xs,n,S.word(i)))
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(S.rows(xs),0n)),True{},positive(Z.high(63n,S.rows(xs)),S.rows(xs),long)) :
    {S.choose(S.bit(_),rest,S.bit(False{})) == S.bit(True{}) : S.Value}
    joined(K.limited(K.next(S.word(i))),R.reached(xs,n,S.word(i)),limited(K.safe(i),S.sum(64n,i,1n),sure,low),reached(xs,i,n,long,sign,valid))

# The array that took a new head keeps its condition for one row more.
def longer(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
           low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) -> {Z.high(63n,S.rows(T.written(T.minus(),xs,i,v))) == False{} : Bool}:
  %Equal.sym(Nat,S.rows(T.written(T.minus(),xs,i,v)),Bool.pick(Nat,Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i),T.length(T.minus(),xs,i,v)) : {Z.high(63n,_) == False{} : Bool}
    T.short(Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i,long,E.above(31n,32n,1n+i,%E.successor(63n,i,sign) : {Z.high(32n,_) == False{} : Bool} low))

def newest(+n: Nat, +x: S.Atom, +fit: {K.fit(n) == True{} : Bool}, same: {x == S.Word{B.extend(31n,32n,B.low(32n,n))} : S.Atom}) -> R.Valid(x,1n+n):
  %Equal.sym(S.Atom,x,S.Word{B.extend(31n,32n,B.low(32n,n))},same) : R.Valid(_,1n+n)
  %Equal.sym(Nat,B.extend(31n,32n,B.low(32n,n)),n,K.same(B.extend(31n,32n,B.low(32n,n)),n,fit)) : R.Valid(S.Word{_},1n+n)
    (fit,P.right(Cmp.is_lt(Z.compare(n,0n)),Nat.is_lt(n,1n+n),E.last(n)))

def refreshed(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +sign: {Z.high(63n,i) == False{} : Bool}, +fit: {K.fit(n) == True{} : Bool},
              +long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, sure: {K.safe(i) == True{} : Bool}, +low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {R.side(T.written(T.minus(),xs,i,B.low(32n,n)),1n+n,S.word(i)) == S.bit(True{}) : S.Value}:
  +zs = T.written(T.minus(),xs,i,B.low(32n,n))
  side(zs,i,1n+n,longer(xs,i,B.low(32n,n),long,sign,low),sign,sure,low,
    newest(n,T.lookup(zs,i),fit,T.found(T.minus(),xs,i,B.low(32n,n),long,sign,low)))

def renewed(+xs: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, sign: {Z.high(63n,i) == False{} : Bool}, fit: {K.fit(n) == True{} : Bool}, facts: K.Facts(xs,i)) ->
  {R.side(T.written(T.minus(),xs,i,B.low(32n,n)),1n+n,S.word(i)) == S.bit(True{}) : S.Value}:
  (long,sure,low) = facts
  refreshed(xs,i,n,sign,fit,long,sure,low)

def reselected(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat,
               +up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool}, +fit: {K.fit(n) == True{} : Bool},
               known: R.Known(xs,ys,i,j,n,neg)) ->
  {S.choose(S.bit(Bool.not(neg)),R.side(Bool.pick(List<&2,List<&2,Nat>>,neg,xs,T.written(T.minus(),xs,i,B.low(32n,n))),1n+n,S.word(i)),
     R.side(Bool.pick(List<&2,List<&2,Nat>>,neg,T.written(T.minus(),ys,j,B.low(32n,n)),ys),1n+n,K.decoded(i))) == S.bit(True{}) : S.Value}:
  match neg:
    case False{}:
      (facts,rest) = known
      renewed(xs,i,n,up,fit,facts)
    case True{}:
      (key,facts,rest) = known
      %Equal.sym(S.Value,K.decoded(i),S.word(j),key) : {R.side(T.written(T.minus(),ys,j,B.low(32n,n)),1n+n,_) == S.bit(True{}) : S.Value}
        renewed(ys,j,n,lo({==}),fit,facts)

def selection(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, up: {Z.high(63n,i) == neg : Bool},
              ok: {S.choose(S.bit(Bool.not(neg)),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}) -> R.Selection(xs,ys,i,n):
  %Equal.sym(Bool,Z.high(63n,i),neg,up) : {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.order(neg,False{},i,0n)),Bool.not(neg),K.sign(neg,i)) : {S.choose(S.bit(_),R.side(xs,n,S.word(i)),R.side(ys,n,K.decoded(i))) == S.bit(True{}) : S.Value}
    ok

# What holds before every visit: the rest of the list is good, there is
# room for a row per visit, and the tables meet the condition of
# check_add_root for this key.
def Held(+k: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat) -> Type:
  {P.good(k,rows,at) == True{} : Bool} & P.Room(31n,k,S.rows(rows)) & P.Sorted(rows) & R.Selection(xs,ys,i,S.rows(rows))

# The tables that R.after leaves, by its three outcomes.
def Next(+k: Nat, +value: S.Value, +i: Nat, +at: Nat) -> Type:
  Held(k,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,at)

def appended(+k: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat,
             good: {P.good(k,rows,at) == True{} : Bool}, room: P.Room(31n,1n+k,S.rows(rows)), sorted: R.Prefix(rows),
             last: {S.prior(S.link(True{},S.cell(S.materialize(cells),3n)),S.rows(rows)) == True{} : Bool},
             side: R.Selection(xs,ys,i,1n+S.rows(rows))) -> Held(k,S.extend_cells(rows,cells),xs,ys,i,at):
  +size : {S.rows(S.extend_cells(rows,cells)) == 1n+S.rows(rows) : Nat} = N.length(rows,cells)
  (P.kept(k,rows,cells,at,good),
   %Equal.sym(Nat,S.rows(S.extend_cells(rows,cells)),1n+S.rows(rows),size) : P.Room(31n,k,_) P.grown(31n,k,S.rows(rows),room),
   P.extended(rows,cells,last,sorted),
   %Equal.sym(Nat,S.rows(S.extend_cells(rows,cells)),1n+S.rows(rows),size) : R.Selection(xs,ys,i,_) side)

def outcome(+hit: Bool, +neg: Bool, +k: Nat, +rows: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            +i: Nat, +j: Nat, +at: Nat, +v: Nat,
            same: Held(k,rows,xs,ys,i,at),
            more: Held(k,S.extend_cells(rows,cells),Bool.pick(List<&2,List<&2,Nat>>,neg,xs,T.written(T.minus(),xs,i,v)),
              Bool.pick(List<&2,List<&2,Nat>>,neg,T.written(T.minus(),ys,j,v),ys),i,at)) ->
  Next(k,Bool.pick(S.Value,hit,L.receiver(rows,xs,ys),R.prepended(neg,S.extend_cells(rows,cells),xs,ys,i,j,v)),i,at):
  match hit neg:
    case True{} _: same
    case False{} True{}: more
    case False{} False{}: more

def recalled(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +n: Nat, up: {Z.high(63n,i) == neg : Bool},
             same: R.Index(i,j), lo: R.Low(i,j), side: R.Selection(xs,ys,i,n)) -> R.Known(xs,ys,i,j,n,neg):
  %up : R.Known(xs,ys,i,j,n,_)
    R.recall(xs,ys,i,j,n,same,lo,side)

def preserved(+k: Nat, +neg: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +c: Nat, +at: Nat,
              +up: {Z.high(63n,i) == neg : Bool}, +same: R.Index(i,j), +lo: R.Low(i,j),
              +good: {P.good(k,rows,at) == True{} : Bool}, +room: P.Room(31n,1n+k,S.rows(rows)), +sorted: {S.descending(rows,0n,3n,True{}) == True{} : Bool}, +side: R.Selection(xs,ys,i,S.rows(rows))) ->
  Next(k,R.after(neg,rows,xs,ys,i,j,a,b,c),i,at):
  +n = S.rows(rows)
  +old = R.head(neg,xs,ys,i,j)
  outcome(R.listed(rows,old,b,c),neg,k,rows,R.row(a,b,c,R.link(old)),xs,ys,i,j,at,B.low(32n,n),
    (good,P.less_room(31n,Nat.add(k,n),room),sorted,side),
    appended(k,rows,R.row(a,b,c,R.link(old)),Bool.pick(List<&2,List<&2,Nat>>,neg,xs,T.written(T.minus(),xs,i,B.low(32n,n))),
      Bool.pick(List<&2,List<&2,Nat>>,neg,T.written(T.minus(),ys,j,B.low(32n,n)),ys),i,at,good,room,sorted,
      P.linked(old,R.link(old),a,b,c,n,{==},R.sound(neg,xs,ys,i,j,n,recalled(neg,xs,ys,i,j,n,up,same,lo,side))),
      selection(neg,Bool.pick(List<&2,List<&2,Nat>>,neg,xs,T.written(T.minus(),xs,i,B.low(32n,n))),
        Bool.pick(List<&2,List<&2,Nat>>,neg,T.written(T.minus(),ys,j,B.low(32n,n)),ys),i,1n+n,up,
        reselected(neg,xs,ys,i,j,n,up,on => R.lower(Z.high(63n,i),Z.high(63n,j),lo,Equal.trans(Bool,Z.high(63n,i),neg,True{},up,on)),
          P.counted(1n+k,n,room),recalled(neg,xs,ys,i,j,n,up,same,lo,side)))))
