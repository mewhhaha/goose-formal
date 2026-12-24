import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./PathBound.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z

# A list of row numbers that only grows. Its loops end because no number
# repeats and each one is a row of a table. Every push then uses up one row
# of the table that is not in the list yet.

def names(xs: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match xs:
    case Nil{}: Nil{}
    case row <> rest: S.cell(row,0n) <> names(rest)

# Every entry is a row of a table with n rows.
def Rows(+n: Nat, xs: List<&2,List<&2,Nat>>) -> Type:
  match xs:
    case Nil{}: Unit
    case row <> rest: Z.Below(S.cell(row,0n),n) & Rows(n,rest)

# The entries and the rows that are not in the list add up to the table.
def Counted(+n: Nat, +xs: List<&2,List<&2,Nat>>) -> Type:
  {Nat.add(S.rows(xs),P.available(n,names(xs))) == n : Nat}

def Listed(+n: Nat, +xs: List<&2,List<&2,Nat>>) -> Type:
  Rows(n,xs) & Counted(n,xs)

def later(xs: List<&2,List<&2,Nat>>, +x: Nat, +k: Nat) ->
  {S.seen(names(S.extend_cells(xs,[S.Scalar{x}])),k) == Bool.or(Nat.is_eq(x,k),S.seen(names(xs),k)) : Bool}:
  match xs:
    case Nil{}: {==}
    case +row <> +rest:
      %Equal.sym(Bool,S.seen(names(S.extend_cells(rest,[S.Scalar{x}])),k),Bool.or(Nat.is_eq(x,k),S.seen(names(rest),k)),later(rest,x,k)) :
        {Bool.or(Nat.is_eq(S.cell(row,0n),k),_) == Bool.or(Nat.is_eq(x,k),Bool.or(Nat.is_eq(S.cell(row,0n),k),S.seen(names(rest),k))) : Bool}
      swap(Nat.is_eq(S.cell(row,0n),k),Nat.is_eq(x,k),S.seen(names(rest),k))

def swap(a: Bool, b: Bool, c: Bool) -> {Bool.or(a,Bool.or(b,c)) == Bool.or(b,Bool.or(a,c)) : Bool}:
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

# The count of free rows depends only on which numbers the list holds.
def moved(n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat) ->
  {P.available(n,names(S.extend_cells(xs,[S.Scalar{x}]))) == P.available(n,x <> names(xs)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +after = names(S.extend_cells(xs,[S.Scalar{x}]))
      %Equal.sym(Bool,S.seen(after,k),Bool.or(Nat.is_eq(x,k),S.seen(names(xs),k)),later(xs,x,k)) :
        {P.slot(_,P.available(k,after)) == P.available(1n+k,x <> names(xs)) : Nat}
      %Equal.sym(Nat,P.available(k,after),P.available(k,x <> names(xs)),moved(k,xs,x)) :
        {P.slot(Bool.or(Nat.is_eq(x,k),S.seen(names(xs),k)),_) == P.available(1n+k,x <> names(xs)) : Nat}
      {==}

def longer(xs: List<&2,List<&2,Nat>>, +x: Nat) -> {S.rows(S.extend_cells(xs,[S.Scalar{x}])) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +row <> +rest:
      %Equal.sym(Nat,S.rows(S.extend_cells(rest,[S.Scalar{x}])),1n+S.rows(rest),longer(rest,x)) : {1n+_ == 2n+S.rows(rest) : Nat}
      {==}

def added(xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, inside: Z.Below(x,n), all: Rows(n,xs)) ->
  Rows(n,S.extend_cells(xs,[S.Scalar{x}])):
  match xs:
    case Nil{}: (inside,Unit{})
    case +row <> +rest:
      (first,others) = all
      (first,added(rest,n,x,inside,others))

def shift(a: Nat, +b: Nat) -> {Nat.add(1n+a,b) == Nat.add(a,1n+b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +k:
      %shift(k,b) : {1n+Nat.add(1n+k,b) == 1n+_ : Nat}
      {==}

def total(+n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, inside: Z.Below(x,n), fresh: A.Truth(Bool.not(S.seen(names(xs),x))),
          count: Counted(n,xs)) -> Counted(n,S.extend_cells(xs,[S.Scalar{x}])):
  +after = S.extend_cells(xs,[S.Scalar{x}])
  +free = P.available(n,x <> names(xs))
  %Equal.sym(Nat,S.rows(after),1n+S.rows(xs),longer(xs,x)) : {Nat.add(_,P.available(n,names(after))) == n : Nat}
  %Equal.sym(Nat,P.available(n,names(after)),free,moved(n,xs,x)) : {Nat.add(1n+S.rows(xs),_) == n : Nat}
  %Equal.sym(Nat,Nat.add(1n+S.rows(xs),free),Nat.add(S.rows(xs),1n+free),shift(S.rows(xs),free)) : {_ == n : Nat}
  %P.remove(n,x,names(xs),inside,fresh) : {Nat.add(S.rows(xs),_) == n : Nat}
  count

# A push of a row that the list doesn't hold.
def push(+n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +inside: Z.Below(x,n), fresh: A.Truth(Bool.not(S.seen(names(xs),x))),
         held: Listed(n,xs)) -> Listed(n,S.extend_cells(xs,[S.Scalar{x}])):
  (all,count) = held
  (added(xs,n,x,inside,all),total(n,xs,x,inside,fresh,count))

# The list starts with one row.
def start(+n: Nat, +x: Nat, +inside: Z.Below(x,n)) -> Listed(n,[[x]]):
  push(n,Nil{},x,inside,Unit{},(Unit{},P.full(n)))

# An entry of the list is a row of the table.
def entry(xs: List<&2,List<&2,Nat>>, +n: Nat, at: Nat, inside: Z.Below(at,S.rows(xs)), all: Rows(n,xs)) ->
  Z.Below(S.cell(S.row_at(xs,at),0n),n):
  match xs at:
    case Nil{} +i: Empty.absurd(Z.Below(S.cell(S.row_at(Nil{},i),0n),n),B.impossible(i,inside))
    case +row <> +rest 0n:
      (first,_) = all
      first
    case +row <> +rest 1n+ +i:
      (_,others) = all
      entry(rest,n,i,inside,others)

def fits(a: Nat, at: Nat, +b: Nat, inside: Z.Below(at,a)) -> Z.Below(at,Nat.add(a,b)):
  match a at:
    case 0n +i: Empty.absurd(Z.Below(i,b),B.impossible(i,inside))
    case 1n+x 0n: Unit{}
    case 1n+x 1n+i: fits(x,i,b,inside)

# The list never gets longer than the table.
def room(+n: Nat, +xs: List<&2,List<&2,Nat>>, +at: Nat, inside: Z.Below(at,S.rows(xs)), count: Counted(n,xs)) -> Z.Below(at,n):
  %count : Z.Below(at,_)
  fits(S.rows(xs),at,P.available(n,names(xs)),inside)
