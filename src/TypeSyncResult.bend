import Base
import ./BitmapMath.bend as A
import ./BucketIndex.bend as I
import ./Enlarge.bend as E
import ./MemoRows.bend as M
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeIndex.bend as X
import ./TypeIndexLink.bend as K
import ./TypeLink.bend as T
import ./TypeLinkResult.bend as R
import ./TypeSync.bend as Y

def nothing(a: Nat, ok: {Nat.is_lt(a,0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match a:
    case 0n: ok
    case 1n+i: ok

def less(a: Nat, b: Nat, c: Nat, first: {Nat.is_lt(a,b) == True{} : Bool}, second: {Nat.is_lt(b,c) == True{} : Bool}) ->
  {Nat.is_lt(a,c) == True{} : Bool}:
  match a b c:
    case +i 0n +j: R.conflict({Nat.is_lt(i,j) == True{} : Bool},nothing(i,first))
    case +i 1n+j 0n: R.conflict({Nat.is_lt(i,0n) == True{} : Bool},second)
    case 0n 1n+j 1n+k: {==}
    case 1n+i 1n+j 1n+k: less(i,j,k,first,second)

def later(a: Nat, b: Nat, ok: {Nat.is_lt(a,b) == True{} : Bool}) -> {Nat.is_lt(a,1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+i 0n: R.conflict({Nat.is_lt(1n+i,1n) == True{} : Bool},ok)
    case 1n+i 1n+j: later(i,j,ok)

def negated(b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool,False{},True{},ok)

def later_by(j: Nat, +i: Nat) -> {Nat.is_lt(i,Nat.add(j,1n+i)) == True{} : Bool}:
  match j:
    case 0n: E.last(i)
    case 1n+ +k: later(i,Nat.add(k,1n+i),later_by(k,i))

# A number below one without high bits has none either.
def shrunk(+k: Nat, +x: Nat, +y: Nat, first: {Nat.is_lt(x,y) == True{} : Bool}, low: {Z.high(k,y) == False{} : Bool}) ->
  {Z.high(k,x) == False{} : Bool}:
  +top : {Nat.is_lt(y,Z.weight(k)) == True{} : Bool} =
    %Z.within(k,y) : {_ == True{} : Bool}
    %Equal.sym(Bool,Z.high(k,y),False{},low) : {Bool.not(_) == True{} : Bool} {==}
  +small : {Bool.not(Z.high(k,x)) == True{} : Bool} =
    %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) : {_ == True{} : Bool} less(x,y,Z.weight(k),first,top)
  negated(Z.high(k,x),small)

# Every tail in a is no row or a row before i.
def Before(a: List<&2,List<&2,Nat>>, i: Nat) -> Data:
  {S.beneath(a,i,1n,False{}) == True{} : Bool}

def both(a: Bool, b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  match a:
    case True{}: y
    case False{}: x

def left(a: Bool, b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def right(a: Bool, b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: R.conflict({b == True{} : Bool},ok)

def widened(+x: Nat, +i: Nat, empty: Bool, ok: {Bool.or(empty,Nat.is_lt(x,i)) == True{} : Bool}) ->
  {Bool.or(empty,Nat.is_lt(x,1n+i)) == True{} : Bool}:
  match empty:
    case True{}: {==}
    case False{}: later(x,i,ok)

def wider(a: List<&2,List<&2,Nat>>, +i: Nat, +ok: Before(a,i)) -> Before(a,1n+i):
  match a:
    case Nil{}: {==}
    case +row <> +rest:
      +x = S.cell(row,1n)
      +here = left(S.prior(x,i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(x,i),S.beneath(rest,i,1n,False{}),ok)
      both(S.prior(x,1n+i),S.beneath(rest,1n+i,1n,False{}),widened(x,i,Cmp.is_lt(Z.compare(x,0n)),here),wider(rest,i,more))

def at(a: List<&2,List<&2,Nat>>, k: Nat, +i: Nat, +ok: Before(a,i), inside: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}) ->
  {S.prior(S.cell(S.row_at(a,k),1n),i) == True{} : Bool}:
  match a k:
    case Nil{} +n: R.conflict({S.prior(S.cell(S.row_at(Nil{},n),1n),i) == True{} : Bool},nothing(n,inside))
    case +row <> +rest 0n:
      +here = left(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      here
    case +row <> +rest 1n+n:
      +here = left(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      at(rest,n,i,more,inside)

def second(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,1n,v),1n) == v : Nat}:
  match row:
    case Nil{}: {==}
    case x <> Nil{}: {==}
    case x <> (y <> rest): {==}

def beside(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,0n,v),1n) == S.cell(row,1n) : Nat}:
  match row:
    case Nil{}: {==}
    case x <> rest: {==}

def set_last(a: List<&2,List<&2,Nat>>, k: Nat, +v: Nat, +i: Nat, +ok: Before(a,i), +fits: {S.prior(v,i) == True{} : Bool}) ->
  Before(S.replaced(a,k,1n,v),i):
  match a k:
    case Nil{} _: {==}
    case +row <> +rest 0n:
      +here = left(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      both(S.prior(S.cell(S.set_cell(row,1n,v),1n),i),S.beneath(rest,i,1n,False{}),
        %Equal.sym(Nat,S.cell(S.set_cell(row,1n,v),1n),v,second(row,v)) : {S.prior(_,i) == True{} : Bool} fits,more)
    case +row <> +rest 1n+ +n:
      +here = left(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      both(S.prior(S.cell(row,1n),i),S.beneath(S.replaced(rest,n,1n,v),i,1n,False{}),here,set_last(rest,n,v,i,more,fits))

def set_first(a: List<&2,List<&2,Nat>>, k: Nat, +v: Nat, +i: Nat, +ok: Before(a,i)) -> Before(S.replaced(a,k,0n,v),i):
  match a k:
    case Nil{} _: {==}
    case +row <> +rest 0n:
      %Equal.sym(Nat,S.cell(S.set_cell(row,0n,v),1n),S.cell(row,1n),beside(row,v)) :
        {Bool.and(S.prior(_,i),S.beneath(rest,i,1n,False{})) == True{} : Bool} ok
    case +row <> +rest 1n+ +n:
      +here = left(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      +more = right(S.prior(S.cell(row,1n),i),S.beneath(rest,i,1n,False{}),ok)
      both(S.prior(S.cell(row,1n),i),S.beneath(S.replaced(rest,n,0n,v),i,1n,False{}),here,set_first(rest,n,v,i,more))

def whichever(empty: Bool, x: Bool, ok: {x == True{} : Bool}) -> {Bool.or(empty,x) == True{} : Bool}:
  match empty:
    case True{}: {==}
    case False{}: ok

def previous(+i: Nat) -> {S.prior(i,1n+i) == True{} : Bool}:
  whichever(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,1n+i),E.last(i))

# What every step keeps: the tails and the number of rows of both tables.
def Kept(x: Y.Index, +i: Nat, +size: Nat, +count: Nat) -> Data:
  match x:
    case Y.Index{+a,+b}: +Sigma<Before(a,i), _ => +Sigma<{S.rows(a) == size : Nat}, _ => {S.rows(b) == count : Nat}>>

def kept(empty: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +last: Nat, +v: Nat, +ok: Before(a,i)) ->
  Kept(Bool.pick(Y.Index,empty,Y.Index{S.replaced(S.replaced(a,k,0n,i),k,1n,i),S.replaced(b,i,0n,v)},
    Y.Index{S.replaced(a,k,1n,i),S.replaced(S.replaced(b,i,0n,v),last,0n,i)}),1n+i,S.rows(a),S.rows(b)):
  match empty:
    case True{}:
      (set_last(S.replaced(a,k,0n,i),k,i,1n+i,set_first(a,k,i,1n+i,wider(a,i,ok)),previous(i)),
        (Equal.trans(Nat,S.rows(S.replaced(S.replaced(a,k,0n,i),k,1n,i)),S.rows(S.replaced(a,k,0n,i)),S.rows(a),
           M.length(S.replaced(a,k,0n,i),k,1n,i),M.length(a,k,0n,i)),M.length(b,i,0n,v)))
    case False{}:
      (set_last(a,k,i,1n+i,wider(a,i,ok),previous(i)),
        (M.length(a,k,1n,i),Equal.trans(Nat,S.rows(S.replaced(S.replaced(b,i,0n,v),last,0n,i)),S.rows(S.replaced(b,i,0n,v)),S.rows(b),
           M.length(S.replaced(b,i,0n,v),last,0n,i),M.length(b,i,0n,v))))

def keeps(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +ok: Before(a,i)) ->
  Kept(Y.put(a,b,i),1n+i,S.rows(a),S.rows(b)):
  +k = O.bucket(a,b,i)
  +last = S.cell(S.row_at(a,k),1n)
  kept(Cmp.is_lt(Z.compare(last,0n)),a,b,i,k,last,S.all_ones(b),ok)

def full(+t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index) -> S.Value:
  match x:
    case Y.Index{a,b}: K.full(t,n,S.Table{a},S.Table{b})

def tables(x: Y.Index) -> S.Value:
  match x:
    case Y.Index{a,b}: S.Good{O.owner(a,b)}

def ordered(+top: Bool, +x: Nat, +i: Nat, ok: {Bool.or(Cmp.is_lt(Z.order(top,False{},x,0n)),Nat.is_lt(x,i)) == True{} : Bool}) ->
  {Cmp.is_lt(Z.order(top,False{},x,i)) == True{} : Bool}:
  match top x:
    case True{} _: {==}
    case False{} 0n: ok
    case False{} 1n+j: ok

# A tail before a nonnegative i is less than i in the signed order too.
def signed(+x: Nat, +i: Nat, ok: {S.prior(x,i) == True{} : Bool}, sign: {Z.high(63n,i) == False{} : Bool}) ->
  {Cmp.is_lt(Z.compare(x,i)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {Cmp.is_lt(Z.order(Z.high(63n,x),_,x,i)) == True{} : Bool}
  ordered(Z.high(63n,x),x,i,ok)

def owned(empty: Bool, behind: Bool, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, ok: {behind == True{} : Bool}) ->
  {S.Good{O.placed(a,b,i,k,empty,behind)} == tables(Bool.pick(Y.Index,empty,
     Y.Index{S.replaced(S.replaced(a,k,0n,i),k,1n,i),S.replaced(b,i,0n,S.all_ones(b))},
     Y.Index{S.replaced(a,k,1n,i),S.replaced(S.replaced(b,i,0n,S.all_ones(b)),S.cell(S.row_at(a,k),1n),0n,i)})) : S.Value}:
  match empty behind:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: R.conflict({S.Good{O.placed(a,b,i,k,False{},False{})} == tables(Y.Index{S.replaced(a,k,1n,i),
      S.replaced(S.replaced(b,i,0n,S.all_ones(b)),S.cell(S.row_at(a,k),1n),0n,i)}) : S.Value},ok)

def tested(empty: Bool, fits: Bool, inside: Bool, behind: Bool, +path: Bool, ok: {Bool.or(empty,fits) == True{} : Bool},
           enters: {fits == True{} : Bool} -> {inside == True{} : Bool}, order: {behind == True{} : Bool}) -> R.Tests(empty,inside,behind,path):
  match empty fits inside behind path:
    case True{} _ True{} True{} True{}: {==}
    case True{} _ True{} True{} False{}: {==}
    case True{} _ True{} False{} True{}: {==}
    case True{} _ True{} False{} False{}: {==}
    case True{} _ False{} True{} True{}: {==}
    case True{} _ False{} True{} False{}: {==}
    case True{} _ False{} False{} True{}: {==}
    case True{} _ False{} False{} False{}: {==}
    case False{} True{} True{} True{} True{}: {==}
    case False{} True{} True{} True{} False{}: {==}
    case False{} False{} +x +y +z: R.conflict(R.Tests(False{},x,y,z),ok)
    case False{} True{} False{} +y +z: R.conflict(R.Tests(False{},False{},y,z),enters({==}))
    case False{} True{} True{} False{} +z: R.conflict(R.Tests(False{},True{},False{},z),order)

# The hash selects a bucket and its chain ends in front of the new row.
def ready(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +ok: Before(a,i), +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool},
          +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value}, +sign: {Z.high(63n,i) == False{} : Bool}, +slot: {Nat.is_lt(O.bucket(a,b,i),S.rows(a)) == True{} : Bool}) ->
  {O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)) == S.bit(True{}) : S.Value}:
  +k = O.bucket(a,b,i)
  +last = S.cell(S.row_at(a,k),1n)
  +chosen : {O.chosen(a,b,i) == S.word(k) : S.Value} =
    %Equal.sym(S.Value,I.subtract(63n,S.rows(a)),S.word(S.difference(64n,S.rows(a),1n)),R.count(S.rows(a),some)) :
      {S.binary(S.BitAnd{64n},S.Exact{},S.within(Nat.is_lt(i,S.rows(b)),S.word(S.cell(S.row_at(b,i),1n))),_) == S.word(k) : S.Value}
    %Equal.sym(Bool,Nat.is_lt(i,S.rows(b)),True{},row) :
      {S.binary(S.BitAnd{64n},S.Exact{},S.within(_,S.word(S.cell(S.row_at(b,i),1n))),S.word(S.difference(64n,S.rows(a),1n))) == S.word(k) : S.Value}
    {==}
  +before = at(a,k,i,ok,slot)
  %Equal.sym(S.Value,O.chosen(a,b,i),S.word(k),chosen) : {O.ready(b,i,O.cell(a,_,0n),O.cell(a,_,1n)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(a)),True{},slot) :
    {O.ready(b,i,S.within(_,S.word(S.cell(S.row_at(a,k),0n))),S.within(_,S.word(last))) == S.bit(True{}) : S.Value}
  tested(Cmp.is_lt(Z.compare(last,0n)),Nat.is_lt(last,i),Nat.is_lt(last,S.rows(b)),Cmp.is_lt(Z.compare(last,i)),
    S.acyclic(1n+S.rows(b),b,0n,False{},S.Always{},Nil{},S.cell(S.row_at(a,k),0n)),before,
    fits => less(last,i,S.rows(b),fits,row),signed(last,i,before,sign))

def lifted(+t: List<&2,List<&2,Nat>>, +n: Nat, x: Y.Index) -> {K.lift(t,n,tables(x)) == full(t,n,x) : S.Value}:
  match x:
    case Y.Index{a,b}: {==}

def slotted(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(O.bucket(a,b,i),S.rows(a)) == True{} : Bool}:
  R.selected(S.rows(a),S.cell(S.row_at(b,i),1n),some)

# Linking a row behind every other row puts it at the end of its chain.
def linking(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +ok: Before(a,i),
            +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value}, +sign: {Z.high(63n,i) == False{} : Bool}) ->
  {T.source(K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.Exact{}) == full(t,n,Y.put(a,b,i)) : S.Value}:
  +k = O.bucket(a,b,i)
  +last = S.cell(S.row_at(a,k),1n)
  +slot = R.selected(S.rows(a),S.cell(S.row_at(b,i),1n),some)
  +source = T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Exact{})
  +one : {source == tables(Y.put(a,b,i)) : S.Value} =
    Equal.trans(S.Value,source,S.Good{O.linked(a,b,i)},tables(Y.put(a,b,i)),
      R.linked_at(a,b,i,row,some,ready(a,b,i,ok,row,some,sign,slot)),
      owned(Cmp.is_lt(Z.compare(last,0n)),Cmp.is_lt(Z.compare(last,i)),a,b,i,k,signed(last,i,at(a,k,i,ok,slot),sign)))
  %K.link(t,n,S.Table{a},S.Table{b},S.Word{i},S.Exact{}) : {_ == full(t,n,Y.put(a,b,i)) : S.Value}
  %Equal.sym(S.Value,source,tables(Y.put(a,b,i)),one) : {K.lift(t,n,_) == full(t,n,Y.put(a,b,i)) : S.Value}
  lifted(t,n,Y.put(a,b,i))
