import Base
import ./Semantics.bend as S
import ./ListLinks.bend as K

# Rewrites for generated proofs of functions that replace row fields.
# An absent row still faults, so the test stays in front of the new table.
def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))) == S.set_row(xs,i,k,v) : S.Value}:
  Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))),K.edit(xs,i,k,v))

# The new table when the store finds its row. Its value can still fault.
def replacing(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{x}}: S.table(S.replaced(xs,i,k,x))
    case _: S.Fault{}

def written(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: S.Value) -> S.Value:
  replacing(xs,i,k,S.decoded(v))

def absent(+ok: Bool) -> {S.within(ok,S.Fault{}) == S.Fault{} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def placed(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Value) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),replacing(xs,i,k,v)) == S.set_word(xs,i,k,v) : S.Value}:
  match v:
    case S.Good{S.Word{x}}: checked(xs,i,k,x)
    case S.Good{S.Bit{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Limit{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Power{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Flags{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Int{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Float{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.View{a,b,c}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Buffer{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Table{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Row{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.PendingRow{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.EmptyRecord{}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Field{a,b,c}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Fault{}: absent(Nat.is_lt(i,S.rows(xs)))

# The bound check can run before the stored value is computed, because
# both faults have the same outcome.
def stored(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Value) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),written(xs,i,k,v)) ==
   S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(k),v))) : S.Value}:
  match v:
    case S.Good{a}: placed(xs,i,k,S.decoded(S.Good{a}))
    case S.Fault{}: absent(Nat.is_lt(i,S.rows(xs)))

def length(+xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) ->
  {S.rows(xs) == S.rows(S.replaced(xs,i,k,v)) : Nat}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n:
      %length(t,n,k,v) : {1n+S.rows(t) == 1n+_ : Nat}
      {==}
