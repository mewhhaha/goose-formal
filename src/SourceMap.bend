import Base
import ./Enlarge.bend as E
import ./ListLinks.bend as L
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# life_par_set_wl_r2s records which source root a worker root came from.
# It enlarges wl_root_to_src past the key, fills the gap with -1 and then
# stores the source root. RootTables proves the facts about the rows.
def key() -> Nat:
  3n

def record(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Field{3n,S.Table{xs},S.EmptyRecord{}}}

def finish(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +order = Nat.cmp(i,S.rows(xs))
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),record(S.replaced(xs,i,0n,v)),S.Fault{}))

def publish(+owner: S.Value, +i: Nat, +v: Nat) -> S.Value:
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,key()),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{v}}}}),owner,key()))

def grown(+cells: List<&2,S.Cell>, +xs: List<&2,List<&2,Nat>>, +t: Nat, +ok: Bool) -> S.Value:
  S.update(S.within(ok,T.larger(cells,xs,t)),record(xs),key())

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  +t = S.sum(64n,i,1n)
  publish(S.choose(S.bit(Cmp.is_le(Z.compare(S.rows(xs),i))),
    grown(T.minus(),xs,t,S.enlarges(S.rows(xs),t)),record(xs)),i,v)

def stored(+order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(ys),S.Fault{})) ==
   S.update(S.within(Cmp.is_lt(order),S.table(ys)),record(xs),key()) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def assign(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {publish(record(xs),i,v) ==
   S.update(S.set_row(xs,i,0n,v),record(xs),key()) : S.Value}:
  {==}

def finished(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {finish(xs,i,v) == publish(record(xs),i,v) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,publish(record(xs),i,v),
    S.update(S.set_row(xs,i,0n,v),record(xs),key()),assign(xs,i,v)) :
    {finish(xs,i,v) == _ : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,0n,v)) :
    {finish(xs,i,v) == S.update(_,record(xs),key()) : S.Value}
  stored(Nat.cmp(i,S.rows(xs)),xs,ys)

def present(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {record(ys) == S.update(S.table(ys),record(xs),key()) : S.Value}:
  {==}

def placed(+order: Cmp, +ys: List<&2,List<&2,Nat>>,
           ok: {Cmp.is_lt(order) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),record(ys),S.Fault{})) ==
   record(ys) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: Empty.absurd({S.Fault{} == record(ys) : S.Value},E.conflict(ok))
    case GT{}: Empty.absurd({S.Fault{} == record(ys) : S.Value},E.conflict(ok))

def saved(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {publish(record(xs),i,v) == record(S.replaced(xs,i,0n,v)) : S.Value}:
  %finished(xs,i,v) : {_ == record(S.replaced(xs,i,0n,v)) : S.Value}
  placed(Nat.cmp(i,S.rows(xs)),S.replaced(xs,i,0n,v),ok)

def grew(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
         +same: {Nat.is_lt(i,S.rows(xs)) == False{} : Bool}, +low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {publish(grown(T.minus(),xs,1n+i,S.enlarges(S.rows(xs),1n+i)),i,v) ==
   record(S.replaced(S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),T.minus())),i,0n,v)) : S.Value}:
  +n = S.rows(xs)
  +ys = S.join_rows(xs,S.repeated_cells(S.shortfall(n,1n+i),T.minus()))
  +goal = record(S.replaced(ys,i,0n,v))
  %Equal.sym(Bool,Z.high(32n,1n+i),False{},low) :
    {publish(grown(T.minus(),xs,1n+i,Bool.and(Bool.not(_),Nat.is_lt(n,1n+i))),i,v) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(n,1n+i),True{},E.beyond(n,i,same)) :
    {publish(grown(T.minus(),xs,1n+i,_),i,v) == goal : S.Value}
  %present(xs,ys) : {publish(_,i,v) == goal : S.Value}
    saved(ys,i,v,T.inside(T.minus(),xs,i,False{},same))

def chosen(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +here: Bool,
           +same: {Nat.is_lt(i,S.rows(xs)) == here : Bool}, +low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {publish(S.choose(S.bit(Bool.not(here)),grown(T.minus(),xs,1n+i,S.enlarges(S.rows(xs),1n+i)),record(xs)),i,v) ==
   record(S.replaced(Bool.pick(List<&2,List<&2,Nat>>,here,xs,
     S.join_rows(xs,S.repeated_cells(S.shortfall(S.rows(xs),1n+i),T.minus()))),i,0n,v)) : S.Value}:
  match here:
    case True{}: saved(xs,i,v,same)
    case False{}: grew(xs,i,v,same,low)

# With both numbers nonnegative the signed test is the natural order.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
           long: {Z.high(63n,S.rows(xs)) == False{} : Bool}, +sign: {Z.high(63n,i) == False{} : Bool},
           +low: {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}) ->
  {source(xs,i,v) == record(T.written(T.minus(),xs,i,v)) : S.Value}:
  +n = S.rows(xs)
  +here = Nat.is_lt(i,n)
  +t = S.sum(64n,i,1n)
  +next : {t == 1n+i : Nat} = E.successor(63n,i,sign)
  +goal = record(T.written(T.minus(),xs,i,v))
  +old = record(xs)
  %Equal.sym(Nat,t,1n+i,next) :
    {publish(S.choose(S.bit(Cmp.is_le(Z.compare(n,i))),grown(T.minus(),xs,_,S.enlarges(n,_)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) :
    {publish(S.choose(S.bit(Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))),grown(T.minus(),xs,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {publish(S.choose(S.bit(Cmp.is_le(Z.order(False{},_,n,i))),grown(T.minus(),xs,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(here),E.reversed(n,i)) :
    {publish(S.choose(S.bit(_),grown(T.minus(),xs,1n+i,S.enlarges(n,1n+i)),old),i,v) == goal : S.Value}
    chosen(xs,i,v,here,{==},%next : {Z.high(32n,_) == False{} : Bool} low)
