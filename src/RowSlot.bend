import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowBound.bend as H
import ./ListLinks.bend as L

# Write a whole row into slot n of a table, or append it when no spare
# row is left. A reused row is written one column at a time.
def put(cells: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat) -> List<&2,List<&2,Nat>>:
  match cells:
    case Nil{}: xs
    case v <> t: put(t,S.replaced(xs,n,c,v),n,1n+c)

def revised(cells: List<&2,Nat>, table: S.Value, +n: Nat, +c: Nat) -> S.Value:
  match cells:
    case Nil{}: table
    case v <> t: revised(t,S.apply(~S.revise,table,S.apply(~S.pair,S.word(n),S.apply(~S.pair,S.word(c),S.word(v)))),n,1n+c)

def scalars(cells: List<&2,Nat>) -> List<&2,S.Cell>:
  match cells:
    case Nil{}: Nil{}
    case v <> t: S.Scalar{v} <> scalars(t)

def appended(xs: List<&2,List<&2,Nat>>, cells: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  S.extend_cells(xs,scalars(cells))

def placed(b: Bool, xs: List<&2,List<&2,Nat>>, +n: Nat, +cells: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  +xs = xs
  Bool.pick(List<&2,List<&2,Nat>>,b,put(cells,xs,n,0n),appended(xs,cells))

# One row after the same writes.
def filled(cells: List<&2,Nat>, row: List<&2,Nat>, +c: Nat) -> List<&2,Nat>:
  match cells:
    case Nil{}: row
    case v <> t: filled(t,S.set_cell(row,c,v),1n+c)

def size(+xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +v: Nat) -> {S.rows(S.replaced(xs,n,c,v)) == S.rows(xs) : Nat}:
  match xs n:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n+k:
      %size(t,k,c,v) : {1n+S.rows(S.replaced(t,k,c,v)) == 1n+_ : Nat}
      {==}

# Every write of the sequence stays inside the table if the first does.
def written(cells: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +inside: {Nat.is_lt(n,S.rows(xs)) == True{} : Bool}) ->
  {revised(cells,S.table(xs),n,c) == S.table(put(cells,xs,n,c)) : S.Value}:
  match cells:
    case Nil{}: {==}
    case +v <> +t:
      +ys = S.replaced(xs,n,c,v)
      +still : {Nat.is_lt(n,S.rows(ys)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(ys),S.rows(xs),size(xs,n,c,v)) : {Nat.is_lt(n,_) == True{} : Bool} inside
      %Equal.sym(S.Value,S.set_row(xs,n,c,v),S.table(ys),L.allowed(xs,n,c,v,inside)) :
        {revised(t,_,n,1n+c) == S.table(put(t,ys,n,1n+c)) : S.Value}
      written(t,ys,n,1n+c,still)

def fault(cells: List<&2,Nat>, +n: Nat, +c: Nat) -> {revised(cells,S.Fault{},n,c) == S.Fault{} : S.Value}:
  match cells:
    case Nil{}: {==}
    case v <> t: fault(t,n,1n+c)

def first(b: Bool, +v: Nat, +t: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, here: {Nat.is_lt(n,S.rows(xs)) == b : Bool}) ->
  {revised(v <> t,S.table(xs),n,c) == S.within(b,revised(v <> t,S.table(xs),n,c)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}:
      +ys = S.replaced(xs,n,c,v)
      %Equal.sym(S.Value,S.set_row(xs,n,c,v),S.within(Nat.is_lt(n,S.rows(xs)),S.table(ys)),L.edit(xs,n,c,v)) :
        {revised(t,_,n,1n+c) == S.Fault{} : S.Value}
      %Equal.sym(Bool,Nat.is_lt(n,S.rows(xs)),False{},here) : {revised(t,S.within(_,S.table(ys)),n,1n+c) == S.Fault{} : S.Value}
      fault(t,n,1n+c)

# A nonempty sequence checks its own index, so an earlier check of the
# same index changes nothing.
def checked(+v: Nat, +t: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat) ->
  {revised(v <> t,S.table(xs),n,c) == S.within(Nat.is_lt(n,S.rows(xs)),revised(v <> t,S.table(xs),n,c)) : S.Value}:
  first(Nat.is_lt(n,S.rows(xs)),v,t,xs,n,c,{==})

def at(+xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +v: Nat, inside: Z.Below(n,S.rows(xs))) ->
  {S.row_at(S.replaced(xs,n,c,v),n) == S.set_cell(S.row_at(xs,n),c,v) : List<&2,Nat>}:
  match xs n:
    case Nil{} 0n: match inside:
    case Nil{} 1n+k: match inside:
    case h <> t 0n: {==}
    case h <> t 1n+k: at(t,k,c,v,inside)

def reused(cells: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +inside: {Nat.is_lt(n,S.rows(xs)) == True{} : Bool}) ->
  {S.row_at(put(cells,xs,n,c),n) == filled(cells,S.row_at(xs,n),c) : List<&2,Nat>}:
  match cells:
    case Nil{}: {==}
    case +v <> +t:
      +ys = S.replaced(xs,n,c,v)
      +still : {Nat.is_lt(n,S.rows(ys)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(ys),S.rows(xs),size(xs,n,c,v)) : {Nat.is_lt(n,_) == True{} : Bool} inside
      %at(xs,n,c,v,H.less(n,S.rows(xs),inside)) : {S.row_at(put(t,ys,n,1n+c),n) == filled(t,_,1n+c) : List<&2,Nat>}
      reused(t,ys,n,1n+c,still)

def decoded(cells: List<&2,Nat>) -> {S.materialize(scalars(cells)) == cells : List<&2,Nat>}:
  match cells:
    case Nil{}: {==}
    case +v <> +t:
      %decoded(t) : {v <> S.materialize(scalars(t)) == v <> _ : List<&2,Nat>}
      {==}

def fresh(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,Nat>) -> {S.row_at(appended(xs,cells),S.rows(xs)) == cells : List<&2,Nat>}:
  match xs:
    case Nil{}: decoded(cells)
    case h <> t: fresh(t,cells)

# Rows below n are not touched by either write.
def older(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,Nat>, +i: Nat, inside: Z.Below(i,S.rows(xs))) ->
  {S.row_at(appended(xs,cells),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match xs i:
    case Nil{} 0n: match inside:
    case Nil{} 1n+k: match inside:
    case h <> t 0n: {==}
    case h <> t 1n+k: older(t,cells,k,inside)

def beside(+xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +v: Nat, +i: Nat, below: Z.Below(i,n)) ->
  {S.row_at(S.replaced(xs,n,c,v),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match xs n i:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: match below:
    case h <> t 0n 1n+k: match below:
    case h <> t 1n+m 0n: {==}
    case h <> t 1n+m 1n+k: beside(t,m,c,v,k,below)

def other(cells: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat, +i: Nat, +below: {Nat.is_lt(i,n) == True{} : Bool}) ->
  {S.row_at(put(cells,xs,n,c),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match cells:
    case Nil{}: {==}
    case +v <> +t:
      +ys = S.replaced(xs,n,c,v)
      %beside(xs,n,c,v,i,H.less(i,n,below)) : {S.row_at(put(t,ys,n,1n+c),i) == _ : List<&2,Nat>}
      other(t,ys,n,1n+c,i,below)

def spread(cells: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +n: Nat, +c: Nat) -> {S.rows(put(cells,xs,n,c)) == S.rows(xs) : Nat}:
  match cells:
    case Nil{}: {==}
    case +v <> +t:
      %size(xs,n,c,v) : {S.rows(put(t,S.replaced(xs,n,c,v),n,1n+c)) == _ : Nat}
      spread(t,S.replaced(xs,n,c,v),n,1n+c)

def longer(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,Nat>) -> {S.rows(appended(xs,cells)) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      %longer(t,cells) : {1n+S.rows(appended(t,cells)) == 1n+_ : Nat}
      {==}
