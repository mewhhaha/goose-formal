import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as SG
import ./ListLinks.bend as L
import ./RowSlot.bend as Slot
import ./Token.bend as Tk

# A row that is built first and then put at a counter. Rows past the
# counter are spare and are reused before the table grows.
def over(xs: List<&2,List<&2,Nat>>, +i: Nat, row: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  Slot.put(row,xs,i,0n)

# The source and the compiled copy write the columns in the same order.
def fault(row: List<&2,Nat>, +i: Nat, +c: Nat) -> {Slot.revised(row,S.Fault{},i,c) == S.put_cells(row,S.Fault{},i,c) : S.Value}:
  match row:
    case Nil{}: {==}
    case v <> rest: fault(rest,i,1n+c)

def alike(row: List<&2,Nat>, inside: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat) ->
  {Slot.revised(row,S.within(inside,S.table(xs)),i,c) == S.put_cells(row,S.within(inside,S.table(xs)),i,c) : S.Value}:
  match row inside:
    case Nil{} True{}: {==}
    case Nil{} False{}: {==}
    case v <> rest False{}: fault(rest,i,1n+c)
    case +v <> +rest True{}:
      %Equal.sym(S.Value,S.set_row(xs,i,c,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,c,v))),L.edit(xs,i,c,v)) :
        {Slot.revised(rest,_,i,1n+c) == S.put_cells(rest,_,i,1n+c) : S.Value}
      alike(rest,Nat.is_lt(i,S.rows(xs)),S.replaced(xs,i,c,v),i,1n+c)

def placing(b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rest: List<&2,Nat>, +here: {Nat.is_lt(i,S.rows(xs)) == b : Bool}) ->
  {Slot.revised(v <> rest,S.table(xs),i,0n) == S.within(b,S.table(over(xs,i,v <> rest))) : S.Value}:
  match b:
    case True{}: Slot.written(v <> rest,xs,i,0n,here)
    case False{}: Slot.first(False{},v,rest,xs,i,0n,here)

def copied(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rest: List<&2,Nat>) ->
  {Slot.revised(v <> rest,S.table(xs),i,0n) == S.within(Nat.is_lt(i,S.rows(xs)),S.table(over(xs,i,v <> rest))) : S.Value}:
  placing(Nat.is_lt(i,S.rows(xs)),xs,i,v,rest,{==})

def put(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +rest: List<&2,Nat>) ->
  {S.put_row(xs,i,v <> rest) == S.within(Nat.is_lt(i,S.rows(xs)),S.table(over(xs,i,v <> rest))) : S.Value}:
  %alike(v <> rest,True{},xs,i,0n) : {_ == S.within(Nat.is_lt(i,S.rows(xs)),S.table(over(xs,i,v <> rest))) : S.Value}
  copied(xs,i,v,rest)

# The guard compares signed numbers. The store then checks the unsigned
# index against the length once more.
def spare(+n: Nat, +len: Nat) -> Bool:
  Cmp.is_lt(Z.compare(n,len))

def store(reuse: Bool, order: Cmp, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(reuse),S.within(Cmp.is_lt(order),S.table(ys)),S.table(zs))

# The record after the row and the raised counter, as the source has it.
def raised(+r: S.Value, +count: Nat, +p: S.Policy) -> S.Value:
  S.seq(r,S.update(S.calculate(S.Plus{},False{},p,S.member(r,count),S.word(1n)),r,count))

# The compiled branches. `next` holds the fields after the table, with
# the counter already raised.
def branches(+key: Nat, +next: S.Value, +reuse: Bool, +order: Cmp, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(Bool.not(reuse)),S.put(key,S.table(zs),next),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),S.put(key,S.within(Cmp.is_lt(order),S.table(ys)),next),S.Fault{})))

# The same when the source asks whether the counter equals the length.
def unequal(+key: Nat, +next: S.Value, +order: Cmp, row: S.Value, +zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(Bool.not(Cmp.is_eq(order))),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),S.put(key,row,next),S.Fault{})),
    S.put(key,S.table(zs),next))

# The counter is a position in the table or the length of it.
def room(+n: Nat, +len: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(n,0n))),S.bit(False{}),
    S.choose(S.bit(Cmp.is_le(Z.compare(n,len))),S.bit(S.safe(S.Plus{},63n,n,1n)),S.bit(False{})))

def Fits(n: Nat, len: Nat) -> Type:
  +n = n
  +len = len
  {spare(n,len) == Nat.is_lt(n,len) : Bool} & {S.safe(S.Plus{},63n,n,1n) == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool}

def signs(+a: Bool, +le: Bool, +b: Bool, +c: Bool, +n: Nat, +len: Nat, eq: {Cmp.is_le(Z.order(a,b,n,len)) == le : Bool},
          ok: {S.choose(S.bit(a),S.bit(False{}),S.choose(S.bit(le),S.bit(c),S.bit(False{}))) == S.bit(True{}) : S.Value}) ->
  {Cmp.is_lt(Z.order(a,b,n,len)) == Nat.is_lt(n,len) : Bool} & {c == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool}:
  match a le b c:
    case True{} _ _ _:
      Empty.absurd({Cmp.is_lt(Z.order(True{},b,n,len)) == Nat.is_lt(n,len) : Bool} & {c == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool},Tk.yes(S.bit(False{}),ok))
    case False{} False{} _ _:
      Empty.absurd({Cmp.is_lt(Z.order(False{},b,n,len)) == Nat.is_lt(n,len) : Bool} & {c == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool},Tk.yes(S.bit(False{}),ok))
    case False{} True{} True{} _:
      Empty.absurd({Cmp.is_lt(Z.order(False{},True{},n,len)) == Nat.is_lt(n,len) : Bool} & {c == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool},
        Tk.yes(S.bit(False{}),%eq : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case False{} True{} False{} False{}:
      Empty.absurd({Cmp.is_lt(Z.order(False{},False{},n,len)) == Nat.is_lt(n,len) : Bool} & {False{} == True{} : Bool} & {Nat.is_le(n,len) == True{} : Bool},Tk.yes(S.bit(False{}),ok))
    case False{} True{} False{} True{}: ({==},{==},eq)

def fits(+n: Nat, +len: Nat, ok: {room(n,len) == S.bit(True{}) : S.Value}) -> Fits(n,len):
  +a = Z.high(63n,n)
  +b = Z.high(63n,len)
  +c = S.safe(S.Plus{},63n,n,1n)
  +le = Cmp.is_le(Z.order(a,b,n,len))
  signs(a,le,b,c,n,len,{==},%SG.sign_test(a,n) :
    {S.choose(S.bit(_),S.bit(False{}),S.choose(S.bit(le),S.bit(c),S.bit(False{}))) == S.bit(True{}) : S.Value} ok)

# Reuse the first spare row, or add one when none is left.
def placed(xs: List<&2,List<&2,Nat>>, +n: Nat, +cells: List<&2,S.Cell>) -> List<&2,List<&2,Nat>>:
  +xs = xs
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_lt(n,S.rows(xs)),over(xs,n,S.materialize(cells)),S.extend_cells(xs,cells))

# The checked increment in one step, once the entry condition allows it.
def checked(+c: Bool, +x: Nat, ok: {c == True{} : Bool}) -> {S.checked(c,x) == S.word(x) : S.Value}:
  %Equal.sym(Bool,c,True{},ok) : {S.checked(_,x) == S.word(x) : S.Value} {==}

def increment(+n: Nat, ok: {S.safe(S.Plus{},63n,n,1n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(S.sum(64n,n,1n)) : S.Value}:
  checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n),ok)

# The model updates the record in each branch. The captured expression
# chooses the table first and updates the record once.
def branch(+reuse: Bool, +v: S.Value, +w: S.Value, +r: S.Value, +key: Nat) ->
  {S.choose(S.bit(reuse),S.update(v,r,key),S.update(w,r,key)) == S.update(S.choose(S.bit(reuse),v,w),r,key) : S.Value}:
  match reuse:
    case True{}: {==}
    case False{}: {==}
