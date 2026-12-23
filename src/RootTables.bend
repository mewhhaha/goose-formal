import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z

# The checker maps a nonnegative key to root_nodes and a negative key
# to root_symbols. Both branches enlarge one table when the key lies
# beyond its end, fill the gap with -1 and then store the root.
def minus() -> List<&2,S.Cell>:
  [S.Ones{32n}]

def key(side: Bool) -> Nat:
  match side:
    case True{}: 11n
    case False{}: 12n

# Name the changed table first. The node table is stored before the
# symbol table regardless of which one the key selects.
def record(side: Bool, xs: List<&2,List<&2,Nat>>, other: List<&2,List<&2,Nat>>) -> S.Value:
  match side:
    case True{}: S.Good{S.Field{11n,S.Table{xs},S.Field{12n,S.Table{other},S.EmptyRecord{}}}}
    case False{}: S.Good{S.Field{11n,S.Table{other},S.Field{12n,S.Table{xs},S.EmptyRecord{}}}}

def finish(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +order = Nat.cmp(i,S.rows(xs))
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),record(side,S.replaced(xs,i,0n,v),other),S.Fault{}))

def larger(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +t: Nat) -> S.Value:
  S.table(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),t),cells)))

def publish(+side: Bool, +owner: S.Value, +i: Nat, +v: Nat) -> S.Value:
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,key(side)),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}}),owner,key(side)))

def grown(+cells: List<&2,S.Cell>, +side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +t: Nat, +ok: Bool) -> S.Value:
  S.update(S.within(ok,larger(cells,xs,t)),record(side,xs,other),key(side))

def source(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +t = S.sum(64n,i,1n)
  publish(side,S.choose(S.bit(Cmp.is_le(Z.compare(S.rows(xs),i))),
    grown(minus(),side,xs,other,t,S.enlarges(S.rows(xs),t)),record(side,xs,other)),i,v)

def stored(+side: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(side,ys,other),S.Fault{})) ==
   S.update(S.within(Cmp.is_lt(order),S.table(ys)),record(side,xs,other),key(side)) : S.Value}:
  match side order:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def assign(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {publish(side,record(side,xs,other),i,v) ==
   S.update(S.set_row(xs,i,0n,v),record(side,xs,other),key(side)) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def finished(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {finish(side,xs,other,i,v) == publish(side,record(side,xs,other),i,v) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,publish(side,record(side,xs,other),i,v),
    S.update(S.set_row(xs,i,0n,v),record(side,xs,other),key(side)),assign(side,xs,other,i,v)) :
    {finish(side,xs,other,i,v) == _ : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,0n,v)) :
    {finish(side,xs,other,i,v) == S.update(_,record(side,xs,other),key(side)) : S.Value}
  stored(side,Nat.cmp(i,S.rows(xs)),xs,ys,other)

def present(+side: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>) ->
  {record(side,ys,other) == S.update(S.table(ys),record(side,xs,other),key(side)) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

# A key inside the table leaves its length alone. Any other key becomes
# the last row, and every row between the old end and the key is -1.
def extended(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_lt(i,S.rows(xs)),xs,
    S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells)))

def written(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(extended(cells,xs,i),i,0n,v)

def placed(+side: Bool, +order: Cmp, +ys: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>,
           ok: {Cmp.is_lt(order) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(side,ys,other),S.Fault{})) ==
   record(side,ys,other) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: Empty.absurd({S.Fault{} == record(side,ys,other) : S.Value},E.conflict(ok))
    case GT{}: Empty.absurd({S.Fault{} == record(side,ys,other) : S.Value},E.conflict(ok))

def saved(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {publish(side,record(side,xs,other),i,v) == record(side,S.replaced(xs,i,0n,v),other) : S.Value}:
  %finished(side,xs,other,i,v) : {_ == record(side,S.replaced(xs,i,0n,v),other) : S.Value}
  placed(side,Nat.cmp(i,S.rows(xs)),S.replaced(xs,i,0n,v),other,ok)

# After an enlargement the key is the last valid row.
def size(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +t: Nat, +more: {Nat.is_lt(S.rows(xs),t) == True{} : Bool}) ->
  {S.rows(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),t),cells))) == t : Nat}:
  +n = S.rows(xs)
  +k = S.shortfall(n,t)
  %Equal.sym(Nat,S.rows(S.join_rows(xs,S.repeated_cells(k,cells))),Nat.add(n,S.rows(S.repeated_cells(k,cells))),
    E.joined(xs,S.repeated_cells(k,cells))) : {_ == t : Nat}
  %Equal.sym(Nat,S.rows(S.repeated_cells(k,cells)),k,E.repeated(k,cells)) : {Nat.add(n,_) == t : Nat}
    E.filled(n,t,more)

def inside(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +here: Bool,
           +same: {Nat.is_lt(i,S.rows(xs)) == here : Bool}) ->
  {Nat.is_lt(i,S.rows(Bool.pick(List<&2,List<&2,Nat>>,here,xs,
    S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells))))) == True{} : Bool}:
  match here:
    case True{}: same
    case False{}:
      +n = S.rows(xs)
      +ys = S.join_rows(xs,S.repeated_cells(S.shortfall(n,1n+i),cells))
      %Equal.sym(Nat,S.rows(ys),1n+i,size(cells,xs,1n+i,E.beyond(n,i,same))) : {Nat.is_lt(i,_) == True{} : Bool}
        E.last(i)

def bounded(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Nat.is_lt(i,S.rows(extended(cells,xs,i))) == True{} : Bool}:
  inside(cells,xs,i,Nat.is_lt(i,S.rows(xs)),{==})

def grew(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
         +same: {Nat.is_lt(i,S.rows(xs)) == False{} : Bool}, +low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {publish(side,grown(minus(),side,xs,other,1n+i,S.enlarges(S.rows(xs),1n+i)),i,v) ==
   record(side,S.replaced(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),minus())),i,0n,v),other) : S.Value}:
  +n = S.rows(xs)
  +ys = S.join_rows(xs,S.repeated_cells(S.shortfall(n,1n+i),minus()))
  +goal = record(side,S.replaced(ys,i,0n,v),other)
  %Equal.sym(Bool,Z.high(32n,1n+i),False{},low) :
    {publish(side,grown(minus(),side,xs,other,1n+i,Bool.and(Bool.not(_),Nat.is_lt(n,1n+i))),i,v) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(n,1n+i),True{},E.beyond(n,i,same)) :
    {publish(side,grown(minus(),side,xs,other,1n+i,_),i,v) == goal : S.Value}
  %present(side,xs,ys,other) : {publish(side,_,i,v) == goal : S.Value}
    saved(side,ys,other,i,v,inside(minus(),xs,i,False{},same))

def chosen(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +here: Bool,
           +same: {Nat.is_lt(i,S.rows(xs)) == here : Bool}, +low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {publish(side,S.choose(S.bit(Bool.not(here)),grown(minus(),side,xs,other,1n+i,S.enlarges(S.rows(xs),1n+i)),record(side,xs,other)),i,v) ==
   record(side,S.replaced(Bool.pick(List<&2,List<&2,Nat>>,here,xs,
     S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),minus()))),i,0n,v),other) : S.Value}:
  match here:
    case True{}: saved(side,xs,other,i,v,same)
    case False{}: grew(side,xs,other,i,v,same,low)

# With both numbers nonnegative the signed test is the natural order.
def result(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
           long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
           +low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {source(side,xs,other,i,v) == record(side,written(minus(),xs,i,v),other) : S.Value}:
  +n = S.rows(xs)
  +here = Nat.is_lt(i,n)
  +t = S.sum(64n,i,1n)
  +next : {t == 1n+i : Nat} = E.successor(63n,i,sign)
  +goal = record(side,written(minus(),xs,i,v),other)
  +old = record(side,xs,other)
  %Equal.sym(Nat,t,1n+i,next) :
    {publish(side,S.choose(S.bit(Cmp.is_le(Z.compare(n,i))),grown(minus(),side,xs,other,_,S.enlarges(n,_)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) :
    {publish(side,S.choose(S.bit(Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))),grown(minus(),side,xs,other,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {publish(side,S.choose(S.bit(Cmp.is_le(Z.order(False{},_,n,i))),grown(minus(),side,xs,other,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(here),E.reversed(n,i)) :
    {publish(side,S.choose(S.bit(_),grown(minus(),side,xs,other,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
    chosen(side,xs,other,i,v,here,{==},%next : {Z.high(32n,_) == False{} : Bool} low)

# Reading a row outside the new suffix is unaffected by the enlargement.
def joined_row(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, j: Nat, inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {S.row_at(S.join_rows(xs,ys),j) == S.row_at(xs,j) : List<&2,Nat>}:
  match xs j:
    case Nil{} 0n: Empty.absurd({S.row_at(ys,0n) == Nil{} : List<&2,Nat>},E.conflict(inside))
    case Nil{} 1n+n: Empty.absurd({S.row_at(ys,1n+n) == Nil{} : List<&2,Nat>},E.conflict(inside))
    case h <> t 0n: {==}
    case h <> t 1n+n: joined_row(t,ys,n,inside)

def other_row(xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat, +k: Nat, +v: Nat, apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(S.replaced(xs,i,k,v),j) == S.row_at(xs,j) : List<&2,Nat>}:
  match xs i j:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: Empty.absurd({S.set_cell(h,k,v) == h : List<&2,Nat>},E.conflict(Equal.sym(Bool,True{},False{},apart)))
    case h <> t 0n 1n+m: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+m: other_row(t,n,m,k,v,apart)

def copied(k: Nat, j: Nat, +cells: List<&2,S.Cell>, inside: {Nat.is_lt(j,k) == True{} : Bool}) ->
  {S.row_at(S.repeated_cells(k,cells),j) == S.materialize(cells) : List<&2,Nat>}:
  match k j:
    case 0n 0n: Empty.absurd({S.row_at(Nil{},0n) == S.materialize(cells) : List<&2,Nat>},E.conflict(inside))
    case 0n 1n+m: Empty.absurd({S.row_at(Nil{},1n+m) == S.materialize(cells) : List<&2,Nat>},E.conflict(inside))
    case 1n+n 0n: {==}
    case 1n+n 1n+m: copied(n,m,cells,inside)

# A row between the old end and the key holds exactly the fill.
def suffix(xs: List<&2,List<&2,Nat>>, j: Nat, t: Nat, +cells: List<&2,S.Cell>,
           past: {Nat.is_lt(j,S.rows(xs)) == False{} : Bool}, before: {Nat.is_lt(j,t) == True{} : Bool}) ->
  {S.row_at(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),t),cells)),j) == S.materialize(cells) : List<&2,Nat>}:
  match xs j t:
    case Nil{} 0n 0n: Empty.absurd({S.row_at(Nil{},0n) == S.materialize(cells) : List<&2,Nat>},E.conflict(before))
    case Nil{} 1n+n 0n: Empty.absurd({S.row_at(Nil{},1n+n) == S.materialize(cells) : List<&2,Nat>},E.conflict(before))
    case Nil{} 0n 1n+u: {==}
    case Nil{} 1n+n 1n+u: copied(u,n,cells,before)
    case h <> t 0n u: Empty.absurd({S.row_at(S.join_rows(h <> t,S.repeated_cells(S.shortfall(1n+S.rows(t),u),cells)),0n) == S.materialize(cells) : List<&2,Nat>},E.conflict(Equal.sym(Bool,True{},False{},past)))
    case h <> t 1n+n 0n: Empty.absurd({S.row_at(S.join_rows(t,S.repeated_cells(0n,cells)),n) == S.materialize(cells) : List<&2,Nat>},E.conflict(before))
    case h <> t 1n+n 1n+u: suffix(t,n,u,cells,past,before)

def kept(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
         +here: Bool, +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}, apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(S.replaced(Bool.pick(List<&2,List<&2,Nat>>,here,xs,
     S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells))),i,0n,v),j) == S.row_at(xs,j) : List<&2,Nat>}:
  match here:
    case True{}: other_row(xs,i,j,0n,v,apart)
    case False{}:
      +ys = S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells))
      Equal.trans(List<&2,Nat>,S.row_at(S.replaced(ys,i,0n,v),j),S.row_at(ys,j),S.row_at(xs,j),
        other_row(ys,i,j,0n,v,apart),joined_row(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells),j,inside))

# No row before the old end changes unless it is the key.
def prefix(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
           +inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}, apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(written(cells,xs,i,v),j) == S.row_at(xs,j) : List<&2,Nat>}:
  kept(cells,xs,i,j,v,Nat.is_lt(i,S.rows(xs)),inside,apart)

def order(i: Nat, j: Nat, n: Nat, before: {Nat.is_lt(j,i) == True{} : Bool}, past: {Nat.is_lt(j,n) == False{} : Bool}) ->
  {Nat.is_lt(i,n) == False{} : Bool}:
  match i j n:
    case 0n 0n _: Empty.absurd({Nat.is_lt(0n,n) == False{} : Bool},E.conflict(before))
    case 0n 1n+b _: Empty.absurd({Nat.is_lt(0n,n) == False{} : Bool},E.conflict(before))
    case 1n+a _ 0n: {==}
    case 1n+a 0n 1n+c: Empty.absurd({Nat.is_lt(a,c) == False{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},past)))
    case 1n+a 1n+b 1n+c: order(a,b,c,before,past)

def distinct(i: Nat, j: Nat, before: {Nat.is_lt(j,i) == True{} : Bool}) -> {Nat.is_eq(i,j) == False{} : Bool}:
  match i j:
    case 0n 0n: Empty.absurd({True{} == False{} : Bool},E.conflict(before))
    case 0n 1n+b: {==}
    case 1n+a 0n: {==}
    case 1n+a 1n+b: distinct(a,b,before)

def wider(i: Nat, j: Nat, before: {Nat.is_lt(j,i) == True{} : Bool}) -> {Nat.is_lt(j,1n+i) == True{} : Bool}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+b: Empty.absurd({Nat.is_lt(b,0n) == True{} : Bool},E.conflict(before))
    case 1n+a 0n: {==}
    case 1n+a 1n+b: wider(a,b,before)

def filled(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
           +past: {Nat.is_lt(j,S.rows(xs)) == False{} : Bool}, +before: {Nat.is_lt(j,i) == True{} : Bool}) ->
  {S.row_at(written(cells,xs,i,v),j) == S.materialize(cells) : List<&2,Nat>}:
  +ys = S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),False{},order(i,j,S.rows(xs),before,past)) :
    {S.row_at(S.replaced(Bool.pick(List<&2,List<&2,Nat>>,_,xs,ys),i,0n,v),j) == S.materialize(cells) : List<&2,Nat>}
  Equal.trans(List<&2,Nat>,S.row_at(S.replaced(ys,i,0n,v),j),S.row_at(ys,j),S.materialize(cells),
    other_row(ys,i,j,0n,v,distinct(i,j,before)),suffix(xs,j,1n+i,cells,past,wider(i,j,before)))

def updated(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {S.cell(S.row_at(written(cells,xs,i,v),i),0n) == v : Nat}:
  +ys = extended(cells,xs,i)
  V.read(ys,i,0n,v,V.active(Nat.is_lt(i,S.rows(ys)),bounded(cells,xs,i)))

# check_root_head reads a head in the same way. A missing row reads -1.
def lookup(+rows: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +n = S.rows(rows)
  +value = S.cell(S.row_at(rows,i),0n)
  Bool.pick(S.Atom,Bool.and(Bool.not(Z.high(63n,n)),Nat.is_lt(i,n)),
    S.Word{B.extend(31n,32n,value)},S.Limit{True{},0n})

def count(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +here: Bool,
          +same: {Nat.is_lt(i,S.rows(xs)) == here : Bool}) ->
  {S.rows(Bool.pick(List<&2,List<&2,Nat>>,here,xs,
     S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),cells)))) == Bool.pick(Nat,here,S.rows(xs),1n+i) : Nat}:
  match here:
    case True{}: {==}
    case False{}: size(cells,xs,1n+i,E.beyond(S.rows(xs),i,same))

def length(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {S.rows(written(cells,xs,i,v)) == Bool.pick(Nat,Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i) : Nat}:
  +ys = extended(cells,xs,i)
  Equal.trans(Nat,S.rows(S.replaced(ys,i,0n,v)),S.rows(ys),Bool.pick(Nat,Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i),
    M.length(ys,i,0n,v),count(cells,xs,i,Nat.is_lt(i,S.rows(xs)),{==}))

def short(+here: Bool, +n: Nat, +t: Nat, long: {Z.high(63n,n) == False{} : Bool}, low: {Z.high(63n,t) == False{} : Bool}) ->
  {Z.high(63n,Bool.pick(Nat,here,n,t)) == False{} : Bool}:
  match here:
    case True{}: long
    case False{}: low

# The reader finds the root that was just stored.
def found(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
          +low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {lookup(written(cells,xs,i,v),i) == S.Word{B.extend(31n,32n,v)} : S.Atom}:
  +ys = extended(cells,xs,i)
  +zs = written(cells,xs,i,v)
  +size = Bool.pick(Nat,Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i)
  +value = S.cell(S.row_at(zs,i),0n)
  +goal : S.Atom = S.Word{B.extend(31n,32n,v)}
  +fits : {Z.high(63n,S.rows(zs)) == False{} : Bool} =
    %Equal.sym(Nat,S.rows(zs),size,length(cells,xs,i,v)) : {Z.high(63n,_) == False{} : Bool}
      short(Nat.is_lt(i,S.rows(xs)),S.rows(xs),1n+i,long,
        E.above(31n,32n,1n+i,%E.successor(63n,i,sign) : {Z.high(32n,_) == False{} : Bool} low))
  %Equal.sym(Bool,Z.high(63n,S.rows(zs)),False{},fits) :
    {Bool.pick(S.Atom,Bool.and(Bool.not(_),Nat.is_lt(i,S.rows(zs))),S.Word{B.extend(31n,32n,value)},S.Limit{True{},0n}) == goal : S.Atom}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},V.length(ys,i,0n,v,bounded(cells,xs,i))) :
    {Bool.pick(S.Atom,_,S.Word{B.extend(31n,32n,value)},S.Limit{True{},0n}) == goal : S.Atom}
  %Equal.sym(Nat,value,v,updated(cells,xs,i,v)) : {S.Word{B.extend(31n,32n,_)} == goal : S.Atom}
    {==}
