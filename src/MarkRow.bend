import Base
import ./ListLinks.bend as L
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Token.bend as T

# The setter and its caller read and write a single table.
def owner(ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{1n,S.Table{ys},S.EmptyRecord{}}

def store(+ys: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> S.Value:
  S.update(S.set_row(ys,i,1n,v),S.Good{owner(ys)},1n)

def across(+ok: Bool, ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>) ->
  {S.update(S.within(ok,S.table(zs)),S.Good{owner(ys)},1n) == S.within(ok,S.Good{owner(zs)}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def written(+ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {store(ys,i,v) == S.within(Nat.is_lt(i,S.rows(ys)),S.Good{owner(S.replaced(ys,i,1n,v))}) : S.Value}:
  +zs = S.replaced(ys,i,1n,v)
  +b = Nat.is_lt(i,S.rows(ys))
  %Equal.sym(S.Value,S.set_row(ys,i,1n,v),S.within(b,S.table(zs)),L.edit(ys,i,1n,v)) :
    {S.update(_,S.Good{owner(ys)},1n) == S.within(b,S.Good{owner(zs)}) : S.Value}
  across(b,ys,zs)

def allowed(+b: Bool, +v: S.Atom, ok: T.Active(S.bit(b))) -> {S.within(b,S.Good{v}) == S.Good{v} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

# The caller reads the width, stores the mark and compares the value
# it read. The checks argument adds the entry condition of each call.
def answer(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  S.Pair{S.Bit{Nat.is_eq(S.cell(S.row_at(ys,i),1n),1n)},owner(S.replaced(ys,i,1n,1n))}

def call(+w: S.Value, u: S.Value, +p: S.Policy) -> S.Value:
  S.seq(w,S.chain(u,+v => S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(1n)),v)))

def called(+b: Bool, +old: Nat, +zs: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {call(S.within(b,S.word(old)),S.within(b,S.Good{owner(zs)}),p) ==
   S.within(b,S.Good{S.Pair{S.Bit{Nat.is_eq(old,1n)},owner(zs)}}) : S.Value}:
  match b p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}

def marked(+ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {call(S.within(Nat.is_lt(i,S.rows(ys)),S.word(S.cell(S.row_at(ys,i),1n))),store(ys,i,1n),p) ==
   S.within(Nat.is_lt(i,S.rows(ys)),S.Good{answer(ys,i)}) : S.Value}:
  +b = Nat.is_lt(i,S.rows(ys))
  +old = S.cell(S.row_at(ys,i),1n)
  +zs = S.replaced(ys,i,1n,1n)
  %Equal.sym(S.Value,store(ys,i,1n),S.within(b,S.Good{owner(zs)}),written(ys,i,1n)) :
    {call(S.within(b,S.word(old)),_,p) == S.within(b,S.Good{answer(ys,i)}) : S.Value}
  called(b,old,zs,p)

def loaded(+order: Cmp, +v: S.Value) -> {Q.load(1n,order,Q.load(1n,order,v)) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def checked(+b: Bool, +w: S.Value, +u: S.Value, ok: T.Active(S.bit(b))) ->
  {call(w,S.choose(S.bit(b),u,S.Fault{}),S.Exact{}) == call(w,u,S.Exact{}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

# The optimized setter returns only the table. Its receiver is put
# back around the rows by the caller of the machine result.
def restored(+order: Cmp, +zs: List<&2,List<&2,Nat>>) ->
  {S.put(1n,Q.load(1n,order,S.table(zs)),S.blank()) == S.within(Cmp.is_lt(order),S.Good{owner(zs)}) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

# A setter that also returns the flag it stored.
def kept(ys: List<&2,List<&2,Nat>>, i: Nat, +b: Bool) -> S.Atom:
  S.Pair{S.Bit{b},owner(S.replaced(ys,i,1n,Bool.pick(Nat,b,2n,1n)))}

def keep(+ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Bool) -> S.Value:
  S.chain(store(ys,i,Bool.pick(Nat,b,2n,1n)),+v => S.apply(~S.pair,S.bit(b),v))

def paired(+ok: Bool, +b: Bool, zs: List<&2,List<&2,Nat>>) ->
  {S.chain(S.within(ok,S.Good{owner(zs)}),+v => S.apply(~S.pair,S.bit(b),v)) == S.within(ok,S.Good{S.Pair{S.Bit{b},owner(zs)}}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def keeps(+ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Bool) ->
  {keep(ys,i,b) == S.within(Nat.is_lt(i,S.rows(ys)),S.Good{kept(ys,i,b)}) : S.Value}:
  +w = Bool.pick(Nat,b,2n,1n)
  +ok = Nat.is_lt(i,S.rows(ys))
  +zs = S.replaced(ys,i,1n,w)
  %Equal.sym(S.Value,store(ys,i,w),S.within(ok,S.Good{owner(zs)}),written(ys,i,w)) :
    {S.chain(_,+v => S.apply(~S.pair,S.bit(b),v)) == S.within(ok,S.Good{S.Pair{S.Bit{b},owner(zs)}}) : S.Value}
  paired(ok,b,zs)

def once(+order: Cmp, +v: S.Value) -> {Q.load(1n,order,v) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}
