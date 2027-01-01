import Base
import ./Semantics.bend as S
import ./Guard.bend as H
import ./ListLinks.bend as K
import ./Mask.bend as M
import ./NarrowSum.bend as N
import ./Bits.bend as B
import ./Signed.bend as Z

# Rewrites for generated proofs of functions that replace row fields.
# An absent row still faults, so the test stays in front of the new table.
def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))) == S.set_row(xs,i,k,v) : S.Value}:
  Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))),K.edit(xs,i,k,v))

# The same store when its row is known to be there.
def present(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, inside: {LT{} == Nat.cmp(i,S.rows(xs)) : Cmp}) ->
  {S.table(S.replaced(xs,i,k,v)) == S.set_row(xs,i,k,v) : S.Value}:
  %checked(xs,i,k,v) : {S.table(S.replaced(xs,i,k,v)) == _ : S.Value}
  %inside : {S.table(S.replaced(xs,i,k,v)) == S.within(Cmp.is_lt(_),S.table(S.replaced(xs,i,k,v))) : S.Value}
  {==}

# Within a scan, a guard on the initial length can justify several
# writes to the same row. The length equality accounts for prior writes.
def in_range(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +n: Nat,
             size: {n == S.rows(xs) : Nat}, ok: {True{} == Nat.is_lt(i,n) : Bool}) ->
  {S.table(S.replaced(xs,i,k,v)) == S.set_row(xs,i,k,v) : S.Value}:
  %checked(xs,i,k,v) : {S.table(S.replaced(xs,i,k,v)) == _ : S.Value}
  %size : {S.table(S.replaced(xs,i,k,v)) == S.within(Nat.is_lt(i,_),S.table(S.replaced(xs,i,k,v))) : S.Value}
  %ok : {S.table(S.replaced(xs,i,k,v)) == S.within(_,S.table(S.replaced(xs,i,k,v))) : S.Value}
  {==}

# The new table when the store finds its row. Its value can still fault.
def written(+xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{x}}: S.table(S.replaced(xs,i,k,x))
    case S.Good{S.Limit{True{},0n}}: S.table(S.replaced(xs,i,k,S.all_ones(xs)))
    case S.Good{S.Limit{a,b}}: S.table(S.replaced(xs,i,k,B.boundary(a,b)))
    case S.Good{S.Power{a}}: S.table(S.replaced(xs,i,k,Z.weight(a)))
    case S.Good{S.Flags{a}}: S.table(S.replaced(xs,i,k,B.value(a)))
    case S.Good{S.Pair{S.Flags{a},S.Word{0n}}}: S.table(S.replaced_by(xs,i,k,S.Flags{a}))
    case S.Good{S.Pair{S.Limit{a,b},S.Word{0n}}}: S.table(S.replaced_by(xs,i,k,S.Limit{a,b}))
    case _: S.Fault{}

def same(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, +v: S.Atom) ->
  {S.replaced(xs,i,k,S.compact_word(v)) == S.replaced_by(xs,i,k,v) : List<&2,List<&2,Nat>>}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n:
      %same(t,n,k,v) : {h <> S.replaced(t,n,k,S.compact_word(v)) == h <> _ : List<&2,List<&2,Nat>>}
      {==}

def prepended(h: List<&2,Nat>, xs: List<&2,List<&2,Nat>>, ok: Bool) ->
  {S.within(ok,S.table(h <> xs)) == S.prepend_row(h,S.within(ok,S.table(xs))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# A store of a constant in its compact form.
def constant(xs: List<&2,List<&2,Nat>>, i: Nat, +k: Nat, +v: S.Atom) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced_by(xs,i,k,v))) == S.set_constant(xs,i,k,v) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case +h <> +t 1n++n:
      %constant(t,n,k,v) :
        {S.within(Nat.is_lt(n,S.rows(t)),S.table(h <> S.replaced_by(t,n,k,v))) == S.prepend_row(h,_) : S.Value}
      prepended(h,S.replaced_by(t,n,k,v),Nat.is_lt(n,S.rows(t)))

def absent(+ok: Bool) -> {S.within(ok,S.Fault{}) == S.Fault{} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# The bound check can run before the stored value is computed, because
# both faults have the same outcome.
def stored(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Value) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),written(xs,i,k,v)) ==
   S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(k),v))) : S.Value}:
  match v:
    case S.Good{S.Word{x}}: checked(xs,i,k,x)
    case S.Good{S.Limit{True{},0n}}: checked(xs,i,k,S.all_ones(xs))
    case S.Good{S.Limit{True{},1n+b}}: checked(xs,i,k,B.boundary(True{},1n+b))
    case S.Good{S.Limit{False{},b}}: checked(xs,i,k,B.boundary(False{},b))
    case S.Good{S.Power{a}}: checked(xs,i,k,Z.weight(a))
    case S.Good{S.Flags{a}}: checked(xs,i,k,B.value(a))
    case S.Good{S.Pair{S.Flags{a},S.Bit{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Word{0n}}}: constant(xs,i,k,S.Flags{a})
    case S.Good{S.Pair{S.Flags{a},S.Word{1n+n}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Limit{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Power{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Flags{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Int{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Float{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.View{a2,b2,c2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Pair{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Buffer{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Table{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Row{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.PendingRow{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.EmptyRecord{}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Flags{a},S.Field{a2,b2,c2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Bit{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Word{0n}}}: constant(xs,i,k,S.Limit{a,b})
    case S.Good{S.Pair{S.Limit{a,b},S.Word{1n+n}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Limit{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Power{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Flags{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Int{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Float{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.View{a2,b2,c2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Pair{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Buffer{a2,b2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Table{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Row{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.PendingRow{a2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.EmptyRecord{}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Limit{a,b},S.Field{a2,b2,c2}}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Bit{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Word{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Power{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Int{a,b},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Float{a,b},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.View{a,b,c},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Pair{a,b},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Buffer{a,b},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Table{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Row{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.PendingRow{a},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.EmptyRecord{},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Pair{S.Field{a,b,c},z}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Bit{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Int{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Float{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.View{a,b,c}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Buffer{a,b}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Table{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Row{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.PendingRow{a}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.EmptyRecord{}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Good{S.Field{a,b,c}}: absent(Nat.is_lt(i,S.rows(xs)))
    case S.Fault{}: absent(Nat.is_lt(i,S.rows(xs)))

# The same with the caller's own spelling of both sides. Two spellings make the
# checker run them, and then it counts a stored number out.
def stored_as(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Value, +inside: Cmp, same: {Nat.cmp(i,S.rows(xs)) == inside : Cmp}) ->
  {S.within(Cmp.is_lt(inside),written(xs,i,k,v)) ==
   S.apply(~S.revise,S.Good{S.Table{xs}},S.apply(~S.pair,S.Good{S.Word{i}},S.apply(~S.pair,S.Good{S.Word{k}},v))) : S.Value}:
  %same : {S.within(Cmp.is_lt(_),written(xs,i,k,v)) ==
           S.apply(~S.revise,S.Good{S.Table{xs}},S.apply(~S.pair,S.Good{S.Word{i}},S.apply(~S.pair,S.Good{S.Word{k}},v))) : S.Value}
  stored(xs,i,k,v)

def length(+xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat) ->
  {S.rows(xs) == S.rows(S.replaced(xs,i,k,v)) : Nat}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n:
      %length(t,n,k,v) : {1n+S.rows(t) == 1n+_ : Nat}
      {==}

# A table keeps a known number of rows over any number of stores.
def still(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +n: Nat, same: {n == S.rows(xs) : Nat}) ->
  {n == S.rows(S.replaced(xs,i,k,v)) : Nat}:
  %length(xs,i,k,v) : {n == _ : Nat}
  same

def padding(n: Nat) -> {n == Nat.add(n,0n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+m:
      %padding(m) : {1n+m == 1n+_ : Nat}
      {==}

# Storing a sum at its own width keeps every bit of it.
def narrow_sum(+n: Nat, +a: Nat, +b: Nat) -> {S.sum(n,a,b) == B.low(n,S.sum(n,a,b)) : Nat}:
  %Equal.sym(Nat,n,Nat.add(n,0n),padding(n)) : {S.sum(n,a,b) == B.low(n,S.sum(_,a,b)) : Nat}
  Equal.sym(Nat,B.low(n,S.sum(Nat.add(n,0n),a,b)),S.sum(n,a,b),N.reduced(n,0n,a,b))

# A narrow store of an argument that already has its width.
def low_again(+n: Nat, +x: Nat) -> {B.low(n,x) == B.low(n,B.low(n,x)) : Nat}:
  Equal.sym(Nat,B.low(n,B.low(n,x)),B.low(n,x),B.recover(n,B.low(n,x),B.low_fits(n,x)))

def impossible(-T: Type, wrong: {True{} == False{} : Bool}) -> T:
  Empty.absurd(T,%wrong : Bool.pick(Type,_,Unit,Empty) Unit{})

# A signed index that passed both checks names an existing row.
def ranked(+c: Cmp, +lo: Cmp, +hi: Cmp, valid: H.Covered(Cmp.is_lt(c),lo,hi),
           from: {False{} == Cmp.is_lt(lo) : Bool}, below: {LT{} == hi : Cmp}) -> {LT{} == c : Cmp}:
  match c lo hi:
    case LT{} _ _: {==}
    case EQ{} LT{} _: impossible({LT{} == EQ{} : Cmp},Equal.sym(Bool,False{},True{},from))
    case EQ{} EQ{} LT{}: Empty.absurd({LT{} == EQ{} : Cmp},valid)
    case EQ{} EQ{} EQ{}: below
    case EQ{} EQ{} GT{}: impossible({LT{} == EQ{} : Cmp},%below : {True{} == Cmp.is_lt(_) : Bool} {==})
    case EQ{} GT{} LT{}: Empty.absurd({LT{} == EQ{} : Cmp},valid)
    case EQ{} GT{} EQ{}: below
    case EQ{} GT{} GT{}: impossible({LT{} == EQ{} : Cmp},%below : {True{} == Cmp.is_lt(_) : Bool} {==})
    case GT{} LT{} _: impossible({LT{} == GT{} : Cmp},Equal.sym(Bool,False{},True{},from))
    case GT{} EQ{} LT{}: Empty.absurd({LT{} == GT{} : Cmp},valid)
    case GT{} EQ{} EQ{}: impossible({LT{} == GT{} : Cmp},%below : {True{} == Cmp.is_lt(_) : Bool} {==})
    case GT{} EQ{} GT{}: below
    case GT{} GT{} LT{}: Empty.absurd({LT{} == GT{} : Cmp},valid)
    case GT{} GT{} EQ{}: impossible({LT{} == GT{} : Cmp},%below : {True{} == Cmp.is_lt(_) : Bool} {==})
    case GT{} GT{} GT{}: below

def ranked_from(+lo: Cmp, +i: Nat, +n: Nat, from: {False{} == Cmp.is_lt(lo) : Bool}, +first: {lo == Z.compare(i,0n) : Cmp},
           below: {LT{} == Z.compare(i,n) : Cmp}) -> {LT{} == Nat.cmp(i,n) : Cmp}:
  ranked(Nat.cmp(i,n),Z.compare(i,0n),Z.compare(i,n),H.covered(i,n),
         %first : {False{} == Cmp.is_lt(_) : Bool} from,below)

# A store leaves the other fields of its row as they were, also when it
# has to extend a short row.
def apart(row: List<&2,Nat>, k: Nat, c: Nat, +v: Nat, other: {Nat.is_eq(k,c) == False{} : Bool}) ->
  {S.cell(row,c) == S.cell(S.set_cell(row,k,v),c) : Nat}:
  match row k c:
    case Nil{} 0n 0n: impossible({0n == v : Nat},other)
    case Nil{} 0n 1n+j: {==}
    case Nil{} 1n+n 0n: {==}
    case Nil{} 1n+n 1n+j: apart(Nil{},n,j,v,other)
    case h <> t 0n 0n: impossible({h == v : Nat},other)
    case h <> t 0n 1n+j: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+j: apart(t,n,j,v,other)

def field(xs: List<&2,List<&2,Nat>>, i: Nat, +k: Nat, +v: Nat, j: Nat, +c: Nat,
          +other: {Nat.is_eq(k,c) == False{} : Bool}) ->
  {S.cell(S.row_at(xs,j),c) == S.cell(S.row_at(S.replaced(xs,i,k,v),j),c) : Nat}:
  match xs i j:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: apart(h,k,c,v,other)
    case h <> t 0n 1n+m: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+m: field(t,n,k,v,m,c,other)

# Reading the field that the store replaced gives the stored value.
def put(row: List<&2,Nat>, k: Nat, +v: Nat) -> {v == S.cell(S.set_cell(row,k,v),k) : Nat}:
  match row k:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: put(Nil{},n,v)
    case h <> t 0n: {==}
    case h <> t 1n+n: put(t,n,v)

def read_back(xs: List<&2,List<&2,Nat>>, i: Nat, +k: Nat, +v: Nat, inside: {LT{} == Nat.cmp(i,S.rows(xs)) : Cmp}) ->
  {v == S.cell(S.row_at(S.replaced(xs,i,k,v),i),k) : Nat}:
  match xs i:
    case Nil{} 0n: impossible({v == 0n : Nat},%inside : {True{} == Cmp.is_lt(_) : Bool} {==})
    case Nil{} 1n+n: impossible({v == 0n : Nat},%inside : {True{} == Cmp.is_lt(_) : Bool} {==})
    case h <> t 0n: put(h,k,v)
    case h <> t 1n+n: read_back(t,n,k,v,inside)

# The row is still there after another store.
def remains(+xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat, +j: Nat, inside: {LT{} == Nat.cmp(j,S.rows(xs)) : Cmp}) ->
  {LT{} == Nat.cmp(j,S.rows(S.replaced(xs,i,k,v))) : Cmp}:
  %length(xs,i,k,v) : {LT{} == Nat.cmp(j,_) : Cmp}
  inside

# The same facts for a constant in its compact form.
def length_by(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Atom) ->
  {S.rows(xs) == S.rows(S.replaced_by(xs,i,k,v)) : Nat}:
  %same(xs,i,k,v) : {S.rows(xs) == S.rows(_) : Nat}
  length(xs,i,k,S.compact_word(v))

def still_by(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Atom, +n: Nat, same: {n == S.rows(xs) : Nat}) ->
  {n == S.rows(S.replaced_by(xs,i,k,v)) : Nat}:
  %length_by(xs,i,k,v) : {n == _ : Nat}
  same

def field_by(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Atom, +j: Nat, +c: Nat,
             +other: {Nat.is_eq(k,c) == False{} : Bool}) ->
  {S.cell(S.row_at(xs,j),c) == S.cell(S.row_at(S.replaced_by(xs,i,k,v),j),c) : Nat}:
  %same(xs,i,k,v) : {S.cell(S.row_at(xs,j),c) == S.cell(S.row_at(_,j),c) : Nat}
  field(xs,i,k,S.compact_word(v),j,c,other)

def remains_by(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: S.Atom, +j: Nat,
               inside: {LT{} == Nat.cmp(j,S.rows(xs)) : Cmp}) ->
  {LT{} == Nat.cmp(j,S.rows(S.replaced_by(xs,i,k,v))) : Cmp}:
  %length_by(xs,i,k,v) : {LT{} == Nat.cmp(j,_) : Cmp}
  inside

# A checked sum in an entry condition has no value when it overflows.
# The condition is not met then.
def met(guard: S.Value) -> S.Value:
  match guard:
    case S.Good{S.Bit{True{}}}: S.bit(True{})
    case _: S.bit(False{})

def allowed_value(+guard: S.Value, +actual: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value},
  proof: (&a:S.Atom -> {S.choose(met(guard),actual,S.word(0n)) == S.Good{a} : S.Value})) ->
  (&a:S.Atom -> {actual == S.Good{a} : S.Value}):
  %allowed : (&a:S.Atom -> {S.choose(met(_),actual,S.word(0n)) == S.Good{a} : S.Value})
  proof

def allowed_predicate(+guard: S.Value, +actual: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value},
  proof: (&a:Bool -> {S.predicate(S.choose(met(guard),actual,S.bit(False{}))) == Some{a} : Maybe<&2,Bool>})) ->
  (&a:Bool -> {S.predicate(actual) == Some{a} : Maybe<&2,Bool>}):
  %allowed : (&a:Bool -> {S.predicate(S.choose(met(_),actual,S.bit(False{}))) == Some{a} : Maybe<&2,Bool>})
  proof

# A number compared with itself, such as a length that was read twice.
def level(n: Nat) -> {EQ{} == Nat.cmp(n,n) : Cmp}:
  match n:
    case 0n: {==}
    case 1n+k: level(k)

# A row that was just appended is inside its table.
def newest(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) ->
  {LT{} == Nat.cmp(S.rows(xs),S.rows(S.extend_cells(xs,cells))) : Cmp}:
  match xs:
    case Nil{}: {==}
    case h <> t: newest(t,cells)

def first_bit(+b: Bool, +xs: List<&2,Bool>) -> {B.push(b,B.value(xs)) == B.value(b <> xs) : Nat}:
  Equal.sym(Nat,B.value(b <> xs),B.push(b,B.value(xs)),B.prepend(b,xs))

# Compiled code joins the bits of two narrow values at 32 bits and stores the low ones.
def narrow_or(n: Nat, +k: Nat, +a: Nat, +b: Nat) ->
  {B.value(B.union(B.digits(n,a),B.digits(n,b))) ==
    B.low(n,B.value(B.union(B.digits(Nat.add(n,k),a),B.digits(Nat.add(n,k),b)))) : Nat}:
  match n:
    case 0n: {==}
    case 1n+m:
      +m = m
      +c = Bool.or(B.odd(a),B.odd(b))
      +few = B.union(B.digits(m,B.half(a)),B.digits(m,B.half(b)))
      +all = B.union(B.digits(Nat.add(m,k),B.half(a)),B.digits(Nat.add(m,k),B.half(b)))
      +whole = B.value(all)
      %first_bit(c,all) : {B.value(c <> few) == B.value(B.odd(_) <> B.digits(m,B.half(_))) : Nat}
      %Equal.sym(Bool,B.odd(B.push(c,whole)),c,M.low_bit(c,whole)) :
        {B.value(c <> few) == B.value(_ <> B.digits(m,B.half(B.push(c,whole)))) : Nat}
      %Equal.sym(Nat,B.half(B.push(c,whole)),whole,M.rest(c,whole)) :
        {B.value(c <> few) == B.value(c <> B.digits(m,_)) : Nat}
      %first_bit(c,few) : {_ == B.value(c <> B.digits(m,whole)) : Nat}
      %first_bit(c,B.digits(m,whole)) : {B.push(c,B.value(few)) == _ : Nat}
      %narrow_or(m,k,B.half(a),B.half(b)) : {B.push(c,B.value(few)) == B.push(c,_) : Nat}
      {==}

# Appending a row preserves every index that was inside the old table.
def retained(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, i: Nat,
             inside: {LT{} == Nat.cmp(i,S.rows(xs)) : Cmp}) ->
  {LT{} == Nat.cmp(i,S.rows(S.extend_cells(xs,cells))) : Cmp}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+n: impossible({LT{} == Nat.cmp(n,0n) : Cmp},%inside : {True{} == Cmp.is_lt(_) : Bool} {==})
    case h <> t 0n: {==}
    case h <> t 1n+n: retained(t,cells,n,inside)
