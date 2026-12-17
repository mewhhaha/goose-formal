import Base
import ./Token.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# Change one field of a prior node, preserving every other row.
def replace(xs: List<&2,List<&2,Nat>>, i: Nat, col: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  match xs i:
    case Nil{} _: Nil{}
    case h <> t 0n: S.set_cell(h,col,v) <> t
    case h <> t 1n+n: h <> replace(t,n,col,v)

def prepend(+b: Bool, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>) ->
  {S.prepend_row(h,S.within(b,S.table(t))) == S.within(b,S.table(h <> t)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def edit(+xs: List<&2,List<&2,Nat>>, +i: Nat, +col: Nat, +v: Nat) ->
  {S.set_row(xs,i,col,v) == S.within(Nat.is_lt(i,S.rows(xs)),S.table(replace(xs,i,col,v))) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n:
      +h = h
      +t = t
      +n = n
      %Equal.sym(S.Value,S.set_row(t,n,col,v),S.within(Nat.is_lt(n,S.rows(t)),S.table(replace(t,n,col,v))),
        edit(t,n,col,v)) :
        {S.prepend_row(h,_) == S.within(Nat.is_lt(n,S.rows(t)),S.table(h <> replace(t,n,col,v))) : S.Value}
      prepend(Nat.is_lt(n,S.rows(t)),h,replace(t,n,col,v))

def allowed(+xs: List<&2,List<&2,Nat>>, +i: Nat, +col: Nat, +v: Nat,
            ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.set_row(xs,i,col,v) == S.table(replace(xs,i,col,v)) : S.Value}:
  %ok : {S.set_row(xs,i,col,v) == S.within(_,S.table(replace(xs,i,col,v))) : S.Value}
  edit(xs,i,col,v)

# The checker pushes first. Under the old length bound the link can
# be made before the push, and the new sentinel is left untouched.
def previous(+xs: List<&2,List<&2,Nat>>, +i: Nat, +col: Nat, +v: Nat, +row: List<&2,S.Cell>,
             ok: T.Active(S.bit(Nat.is_lt(i,S.rows(xs))))) ->
  {S.set_row(S.extend_cells(xs,row),i,col,v) == S.table(S.extend_cells(replace(xs,i,col,v),row)) : S.Value}:
  match xs i:
    case Nil{} 0n: match ok:
    case Nil{} 1n+n: match ok:
    case h <> t 0n: {==}
    case h <> t 1n+n:
      +h = h
      +t = t
      +n = n
      %previous(t,n,col,v,row,ok) :
        {S.prepend_row(h,S.set_row(S.extend_cells(t,row),n,col,v)) == S.prepend_row(h,_) : S.Value}
      {==}

def sign(+n: Nat) -> Cmp:
  Z.compare(n,0n)

def branch(order: Cmp, +a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value,
           same: {a == x : S.Value}, other: {b == y : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),a,b) == S.choose(S.bit(Cmp.is_lt(order)),y,x) : S.Value}:
  match order:
    case LT{}: other
    case EQ{}: same
    case GT{}: same

def guarded(+order: Cmp, item: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),item,S.Fault{}))

def pair(value: S.Value, ends: S.Value) -> S.Value:
  S.apply(~S.pair,value,ends)

def bounds(+order: Cmp, +xs: List<&2,List<&2,Nat>>, +ends: S.Value) ->
  {guarded(order,pair(S.within(Cmp.is_lt(order),S.table(xs)),ends)) ==
   pair(S.within(Cmp.is_lt(order),S.table(xs)),ends) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

# The explicit Wasm bounds check and the independent address check
# both fail exactly where the indexed source assignment faults.
def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +col: Nat, +v: Nat, +ends: S.Value) ->
  {guarded(Nat.cmp(i,S.rows(xs)),pair(S.set_row(xs,i,col,v),ends)) == pair(S.set_row(xs,i,col,v),ends) : S.Value}:
  %Equal.sym(S.Value,S.set_row(xs,i,col,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(replace(xs,i,col,v))),
    edit(xs,i,col,v)) :
    {guarded(Nat.cmp(i,S.rows(xs)),pair(_,ends)) == pair(_,ends) : S.Value}
  bounds(Nat.cmp(i,S.rows(xs)),replace(xs,i,col,v),ends)
