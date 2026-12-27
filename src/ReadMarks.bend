# Common growth and store proof for the cell and root read marks.
# Each statement supplies its own record layout and mark field.
import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./RootTables.bend as Tables
import ./Semantics.bend as S
import ./Signed.bend as Z

# If row i is missing from the first n rows but present in the first t,
# moving from n to t is a strict enlargement.
def larger(n: Nat, i: Nat, t: Nat,
           past: {Nat.is_lt(i,n) == False{} : Bool}, here: {Nat.is_lt(i,t) == True{} : Bool}) ->
  {Nat.is_lt(n,t) == True{} : Bool}:
  match n i t:
    case m 0n 0n: Empty.absurd({Nat.is_lt(m,0n) == True{} : Bool},E.conflict(here))
    case m 1n+w 0n: Empty.absurd({Nat.is_lt(m,0n) == True{} : Bool},E.conflict(here))
    case 0n _ 1n+c: {==}
    case 1n+a 0n 1n+c: Empty.absurd({Nat.is_lt(a,c) == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},past)))
    case 1n+a 1n+b 1n+c: larger(a,b,c,past,here)

def reverse(n: Nat, i: Nat, inside: {Nat.is_lt(i,n) == True{} : Bool}) ->
  {Nat.is_lt(n,i) == False{} : Bool}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n+k: Empty.absurd({True{} == False{} : Bool},E.conflict(inside))
    case 1n+t 0n: {==}
    case 1n+t 1n+k: reverse(t,k,inside)

def clear(b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def low(+i: Nat, +n: Nat, inside: {Nat.is_lt(i,n) == True{} : Bool},
        small: {Bool.not(Z.high(32n,n)) == True{} : Bool}) -> {Z.high(63n,i) == False{} : Bool}:
  E.above(31n,32n,i,clear(Z.high(32n,i),
    Equal.trans(Bool,Bool.not(Z.high(32n,i)),Nat.is_lt(i,Z.weight(32n)),True{},Z.within(32n,i),
      larger(i,n,Z.weight(32n),reverse(n,i,inside),
        Equal.trans(Bool,Nat.is_lt(n,Z.weight(32n)),Bool.not(Z.high(32n,n)),True{},
          Equal.sym(Bool,Bool.not(Z.high(32n,n)),Nat.is_lt(n,Z.weight(32n)),Z.within(32n,n)),small)))))

def zero() -> List<&2,S.Cell>:
  [S.Scalar{0n}]

def extend(+ys: List<&2,List<&2,Nat>>, n: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(ys,S.repeated_cells(S.shortfall(S.rows(ys),n),zero()))

def filled(+ys: List<&2,List<&2,Nat>>, +n: Nat,
           +small: {Z.high(32n,n) == False{} : Bool}, more: {Nat.is_lt(S.rows(ys),n) == True{} : Bool}) ->
  {S.fit_rows(ys,n,zero()) == S.table(extend(ys,n)) : S.Value}:
  +out = S.table(extend(ys,n))
  +fit = B.low(32n,n)
  +end = S.choose(S.bit(Nat.is_gt(fit,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),fit),zero()),S.table(S.kept_rows(fit,ys)))
  %Equal.sym(Bool,Z.high(63n,n),False{},E.above(31n,32n,n,small)) :
    {S.within(Bool.not(_),S.within(Bool.not(Z.high(32n,n)),end)) == out : S.Value}
  %Equal.sym(Bool,Z.high(32n,n),False{},small) : {S.within(Bool.not(_),end) == out : S.Value}
  %Equal.sym(Nat,fit,n,E.bits(32n,n,small)) :
    {S.choose(S.bit(Nat.is_gt(_,S.rows(ys))),S.longer_rows(ys,S.shortfall(S.rows(ys),_),zero()),S.table(S.kept_rows(_,ys))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_gt(n,S.rows(ys)),True{},
    Equal.trans(Bool,Nat.is_gt(n,S.rows(ys)),Nat.is_lt(S.rows(ys),n),True{},E.flipped(S.rows(ys),n),more)) :
    {S.choose(S.bit(_),out,S.table(S.kept_rows(n,ys))) == out : S.Value}
  {==}

def again(v: S.Value) -> S.Value:
  S.chain(v,+x => x)

def ensure(+old: S.Value, grow: S.Value, need: Bool) -> S.Value:
  S.choose(S.bit(need),again(S.update(grow,old,L.mark_key())),old)

def store(old: S.Value, i: Nat) -> S.Value:
  S.chain(old,+v => again(S.update(S.apply(~S.revise,S.member(v,L.mark_key()),S.apply(~S.pair,S.word(i),
    S.apply(~S.pair,S.word(0n),S.member(v,257n)))),v,L.mark_key())))

def saved(+xs: List<&2,List<&2,Nat>>, +island: Nat, +ys: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat,
          here: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {store(S.Good{L.record(xs,island,ys,act,dirty)},i) ==
   S.Good{L.record(xs,island,S.replaced(ys,i,0n,act),act,dirty)} : S.Value}:
  +old : S.Value = S.Good{L.record(xs,island,ys,act,dirty)}
  +next = S.replaced(ys,i,0n,act)
  +out : S.Value = S.Good{L.record(xs,island,next,act,dirty)}
  %Equal.sym(S.Value,S.set_row(ys,i,0n,act),S.within(Nat.is_lt(i,S.rows(ys)),S.table(next)),Links.edit(ys,i,0n,act)) :
    {again(S.update(_,old,L.mark_key())) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},here) : {again(S.update(S.within(_,S.table(next)),old,L.mark_key())) == out : S.Value}
  {==}

def updated(+xs: List<&2,List<&2,Nat>>, +island: Nat, +ys: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat,
            +in_range: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, +small: {Z.high(32n,S.rows(xs)) == False{} : Bool},
            has: Bool, +same: {Nat.is_lt(i,S.rows(ys)) == has : Bool}) ->
  {store(ensure(S.Good{L.record(xs,island,ys,act,dirty)},S.fit_rows(ys,S.rows(xs),zero()),Bool.not(has)),i) ==
   S.Good{L.record(xs,island,S.replaced(Bool.pick(List<&2,List<&2,Nat>>,has,ys,extend(ys,S.rows(xs))),i,0n,act),act,dirty)} : S.Value}:
  match has:
    case True{}: saved(xs,island,ys,act,dirty,i,same)
    case False{}:
      +n = S.rows(xs)
      +zs = extend(ys,n)
      +old : S.Value = S.Good{L.record(xs,island,ys,act,dirty)}
      +out : S.Value = S.Good{L.record(xs,island,S.replaced(zs,i,0n,act),act,dirty)}
      +more = larger(S.rows(ys),i,n,same,in_range)
      %Equal.sym(S.Value,S.fit_rows(ys,n,zero()),S.table(zs),filled(ys,n,small,more)) : {store(ensure(old,_,True{}),i) == out : S.Value}
      saved(xs,island,zs,act,dirty,i,
        %Equal.sym(Nat,S.rows(zs),n,Tables.size(zero(),ys,n,more)) : {Nat.is_lt(i,_) == True{} : Bool}
        in_range)

def write(+old: S.Value, +ys: List<&2,List<&2,Nat>>, n: Nat, +i: Nat) -> S.Value:
  store(ensure(old,S.fit_rows(ys,n,zero()),Cmp.is_le(Z.compare(S.rows(ys),i))),i)

def wrote(+xs: List<&2,List<&2,Nat>>, +island: Nat, +ys: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat,
          +valid: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
          +table_size: {Bool.not(Z.high(32n,S.rows(xs))) == True{} : Bool},
          marks: {Bool.not(Z.high(32n,S.rows(ys))) == True{} : Bool}) ->
  {write(S.Good{L.record(xs,island,ys,act,dirty)},ys,S.rows(xs),i) ==
   S.Good{L.record(xs,island,S.replaced(L.ready(ys,S.rows(xs),i),i,0n,act),act,dirty)} : S.Value}:
  +n = S.rows(xs)
  +size = S.rows(ys)
  +old : S.Value = S.Good{L.record(xs,island,ys,act,dirty)}
  +request = S.fit_rows(ys,n,zero())
  +out : S.Value = S.Good{L.record(xs,island,S.replaced(L.ready(ys,n,i),i,0n,act),act,dirty)}
  %Equal.sym(Bool,Z.high(63n,size),False{},E.above(31n,32n,size,clear(Z.high(32n,size),marks))) :
    {store(ensure(old,request,Cmp.is_le(Z.order(_,Z.high(63n,i),size,i))),i) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},low(i,n,valid,table_size)) :
    {store(ensure(old,request,Cmp.is_le(Z.order(False{},_,size,i))),i) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(size,i),Bool.not(Nat.is_lt(i,size)),E.reversed(size,i)) :
    {store(ensure(old,request,_),i) == out : S.Value}
  updated(xs,island,ys,act,dirty,i,valid,clear(Z.high(32n,n),table_size),Nat.is_lt(i,size),{==})

def test(a: Bool, b: Bool, c: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.choose(S.bit(a),S.bit(b),S.bit(False{})),S.bit(c))

def tested(+a: Bool, +b: Bool, +c: Bool) ->
  {test(a,b,c) == S.bit(Bool.and(Bool.and(a,b),c)) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}
