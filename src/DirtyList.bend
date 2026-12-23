import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./MemoField.bend as F
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Token.bend as T

# A row goes on a list once: its first column is zero, its flag is clear
# and columns 1 and 2 differ. The list then grows by one element and the
# flag is set. Otherwise the record stays as it is.
def column(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def listed(a: Bool, clear: Bool, same: Bool) -> Bool:
  Bool.and(Bool.and(a,clear),Bool.not(same))

def appended(ys: List<&2,List<&2,Nat>>, i: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(ys,S.Scalar{B.low(32n,i)} <> Nil{})

def test(+ok: Bool, x: Nat, clear: S.Value, y: Nat, z: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(ok,S.word(x)),S.word(0n)),clear),
    S.binary(S.Ne{},S.Exact{},S.within(ok,S.word(z)),S.within(ok,S.word(y))))

# The code checks the row before each of its four accesses.
def machine(+c: Cmp, x: Nat, clear: Bool, y: Nat, z: Nat, new: S.Value, +old: S.Value) -> S.Value:
  P.guard(c,S.choose(S.bit(Bool.not(Nat.is_eq(x,0n))),old,P.guard(c,S.choose(S.bit(Bool.not(clear)),old,
    P.guard(c,S.choose(S.bit(Cmp.is_lt(c)),S.choose(S.bit(Nat.is_eq(z,y)),old,P.guard(c,new)),S.Fault{}))))))

def branch(+a: Bool, +b: Bool, +e: Bool, +new: S.Value, +old: S.Value) ->
  {S.choose(S.bit(Bool.not(a)),old,S.choose(S.bit(Bool.not(b)),old,S.choose(S.bit(e),old,new))) ==
   S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.bit(Bool.not(e))),new,old) : S.Value}:
  match a b e:
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}

def ordered(+c: Cmp, +x: Nat, +clear: Bool, +y: Nat, +z: Nat, +new: S.Value, +old: S.Value) ->
  {machine(c,x,clear,y,z,new,old) ==
   S.choose(test(Cmp.is_lt(c),x,S.within(Cmp.is_lt(c),S.bit(clear)),y,z),S.within(Cmp.is_lt(c),new),old) : S.Value}:
  match c:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}: branch(Nat.is_eq(x,0n),clear,Nat.is_eq(z,y),new,old)

def compiled(+c: Cmp, +x: Nat, +clear: Bool, +y: Nat, +z: Nat, +new: S.Value, +old: S.Value, +flag: S.Value, +update: S.Value,
             same: {S.within(Cmp.is_lt(c),S.bit(clear)) == flag : S.Value}, writes: {S.within(Cmp.is_lt(c),new) == update : S.Value}) ->
  {machine(c,x,clear,y,z,new,old) == S.choose(test(Cmp.is_lt(c),x,flag,y,z),update,old) : S.Value}:
  %same : {machine(c,x,clear,y,z,new,old) == S.choose(test(Cmp.is_lt(c),x,_,y,z),update,old) : S.Value}
  %writes : {machine(c,x,clear,y,z,new,old) == S.choose(test(Cmp.is_lt(c),x,S.within(Cmp.is_lt(c),S.bit(clear)),y,z),_,old) : S.Value}
  ordered(c,x,clear,y,z,new,old)

def pick(+a: Bool, +b: Bool, +e: Bool, +new: S.Atom, +old: S.Atom) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.bit(Bool.not(e))),S.Good{new},S.Good{old}) ==
   S.Good{Bool.pick(S.Atom,listed(a,b,e),new,old)} : S.Value}:
  match a b e:
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}

def result(+ok: Bool, +x: Nat, +clear: Bool, +y: Nat, +z: Nat, +new: S.Atom, +old: S.Atom, +flag: S.Value, +update: S.Value,
           same: {S.within(ok,S.bit(clear)) == flag : S.Value}, writes: {S.within(ok,S.Good{new}) == update : S.Value},
           inside: {ok == True{} : Bool}) ->
  {S.choose(test(ok,x,flag,y,z),update,S.Good{old}) == S.Good{Bool.pick(S.Atom,listed(Nat.is_eq(x,0n),clear,Nat.is_eq(z,y)),new,old)} : S.Value}:
  +out : S.Value = S.Good{Bool.pick(S.Atom,listed(Nat.is_eq(x,0n),clear,Nat.is_eq(z,y)),new,old)}
  %same : {S.choose(test(ok,x,_,y,z),update,S.Good{old}) == out : S.Value}
  %writes : {S.choose(test(ok,x,S.within(ok,S.bit(clear)),y,z),_,S.Good{old}) == out : S.Value}
  %Equal.sym(Bool,ok,True{},inside) : {S.choose(test(_,x,S.within(_,S.bit(clear)),y,z),S.within(_,S.Good{new}),S.Good{old}) == out : S.Value}
  pick(Nat.is_eq(x,0n),clear,Nat.is_eq(z,y),new,old)

# A Boolean flag column.
def unset(+z: Bool) -> {z == Bool.not(Bool.not(z)) : Bool}:
  match z:
    case True{}: {==}
    case False{}: {==}

def boolean(+ok: Bool, +x: Nat) ->
  {S.within(ok,S.bit(Nat.is_eq(x,0n))) == S.invert(S.binary(S.Ne{},S.Exact{},S.within(ok,S.word(x)),S.word(0n))) : S.Value}:
  match ok:
    case True{}: Equal.cong(Bool,S.Value,b => S.bit(b),Nat.is_eq(x,0n),Bool.not(Bool.not(Nat.is_eq(x,0n))),unset(Nat.is_eq(x,0n)))
    case False{}: {==}

# One bit of a byte column.
def masked(+ok: Bool, +x: Nat, +bit: Nat) ->
  {S.within(ok,S.bit(Nat.is_eq(B.masked(8n,x,bit),0n))) ==
   S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.within(ok,S.word(x)),S.word(bit)),S.word(0n)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# The pushed row holds the low 32 bits of the index.
def item(i: Nat) -> S.Value:
  S.Good{S.PendingRow{S.Scalar{B.low(32n,i)} <> Nil{}}}

# The compiled code sets the bit in a 32-bit word and stores its low byte.
def raised(+x: Nat) -> Nat:
  B.disjoin(8n,x,2n)

def stored(+x: Nat) -> Nat:
  B.low(8n,B.value(B.union(B.digits(32n,x),B.digits(32n,2n))))

def raising(+x: Nat) -> {stored(x) == raised(x) : Nat}:
  Equal.cong(List<&2,Bool>,Nat,bits => B.value(bits),B.digits(8n,B.value(B.union(B.digits(32n,x),B.digits(32n,2n)))),
    B.union(B.digits(8n,x),B.digits(8n,2n)),F.again(8n,B.union(B.digits(32n,x),B.digits(32n,2n))))

def raise(+ok: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) -> S.Value:
  S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(3n),
    S.binary(S.BitOr{8n},S.Exact{},S.within(ok,S.word(x)),S.word(2n)))))

def checked(+ok: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {S.within(ok,S.set_row(xs,i,3n,raised(x))) == raise(ok,xs,i,x) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def twice(+ok: Bool, +v: S.Value) -> {S.within(ok,v) == S.within(ok,S.within(ok,v)) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def raises(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,3n,raised(x)))) == raise(Nat.is_lt(i,S.rows(xs)),xs,i,x) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  +new = S.table(S.replaced(xs,i,3n,raised(x)))
  %checked(ok,xs,i,x) : {S.within(ok,new) == _ : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,3n,raised(x)),S.within(ok,new),L.edit(xs,i,3n,raised(x))) : {S.within(ok,new) == S.within(ok,_) : S.Value}
  twice(ok,new)

# The entry condition puts the row in range and keeps its index in 32 bits.
def Entered(+inside: Bool, +fits: Bool) -> Type:
  {inside == True{} : Bool} & {True{} == fits : Bool}

def entered(+inside: Bool, +fits: Bool, +small: Bool,
            ok: {S.choose(S.bit(inside),S.bit(fits),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Entered(inside,Bool.or(small,fits)):
  match inside fits small:
    case True{} True{} True{}: ({==},{==})
    case True{} True{} False{}: ({==},{==})
    case True{} False{} small: Empty.absurd(Entered(True{},Bool.or(small,False{})),T.yes(S.bit(False{}),ok))
    case False{} fits small: Empty.absurd(Entered(False{},Bool.or(small,fits)),T.yes(S.bit(False{}),ok))

def pending(+fits: Bool, +i: Nat) -> S.Value:
  S.apply(~S.row_cell,S.within(fits,S.word(B.low(32n,i))),S.Good{S.PendingRow{Nil{}}})
