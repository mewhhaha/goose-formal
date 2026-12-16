import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# A constructor builds cells in field declaration order. Preserve a
# failed checked conversion instead of inserting a default value.
def empty() -> S.Value:
  S.Good{S.Row{Nil{}}}

def cons(value: S.Value, rest: S.Value) -> S.Value:
  match value rest:
    case S.Good{S.Word{x}} S.Good{S.Row{xs}}: S.Good{S.Row{x <> xs}}
    case _ _: S.Fault{}

def minus_one32() -> S.Value:
  S.word(Z.mask(32n))

# Logical table effect of one successful push. Allocation, physical row
# layout and representability of the index are separate obligations.
def extend(xs: List<&2,List<&2,Nat>>, row: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  match xs:
    case Nil{}: row <> Nil{}
    case head <> tail: head <> extend(tail,row)

def push(table: S.Atom, item: S.Atom) -> S.Value:
  match table item:
    case S.Table{xs} S.Row{row}: S.table(extend(xs,row))
    case _ _: S.Fault{}

# Evaluate the receiver once. Return the saved index and the updated
# table, following the result / post-state convention for mutable calls.
def run(+table: S.Value, item: S.Value) -> S.Value:
  saved = S.length(table)
  updated = S.apply(~push,table,item)
  S.apply(~S.pair,saved,updated)

law saved_index:
  for +xs: List<&2,List<&2,Nat>>
  for row: List<&2,Nat>
  {S.first(run(S.table(xs),S.Good{S.Row{row}})) == S.word(S.rows(xs)) : S.Value}

def saved_index(xs,row):
  {==}

def count(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {S.rows(extend(xs,row)) == 1n+S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      %count(t,row) : {1n+S.rows(extend(t,row)) == 1n+_ : Nat}
      {==}

law length:
  for +xs: List<&2,List<&2,Nat>>
  for row: List<&2,Nat>
  {S.length(S.second(run(S.table(xs),S.Good{S.Row{row}}))) == S.word(1n+S.rows(xs)) : S.Value}

def length(xs,row):
  +xs = xs
  +row = row
  %count(xs,row) : {S.word(S.rows(extend(xs,row))) == S.word(_) : S.Value}
  {==}

law inserted:
  for +xs: List<&2,List<&2,Nat>>
  for +row: List<&2,Nat>
  {S.apply(~S.index,S.second(run(S.table(xs),S.Good{S.Row{row}})),
                    S.first(run(S.table(xs),S.Good{S.Row{row}}))) == S.Good{S.Row{row}} : S.Value}

def inserted(xs,row):
  match xs:
    case Nil{}: {==}
    case h <> t: inserted(t,row)

law prefix:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for valid: Z.Below(i,S.rows(xs))
  for row: List<&2,Nat>
  {S.apply(~S.index,S.second(run(S.table(xs),S.Good{S.Row{row}})),S.word(i)) ==
   S.Good{S.Row{S.row_at(xs,i)}} : S.Value}

def prefix(xs,i,valid,row):
  match xs i:
    case Nil{} 0n: match valid:
    case Nil{} 1n+n: match valid:
    case h <> t 0n: {==}
    case h <> t 1n+j: prefix(t,j,valid,row)
