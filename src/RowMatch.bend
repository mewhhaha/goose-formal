import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# An equality on a key, optionally followed by a second field test.
# Use the first satisfying row in the traversal direction. A miss
# returns the supplied fallback, which can be the original key.
type Filter is Data:
  Any{}
  Negative{column: Nat}
  Nonnegative{column: Nat}
  Equals{column: Nat, wanted: Nat}

type Output is Data:
  Present{}
  Field{column: Nat}

type Query is Data:
  Find{key: Nat, wanted: Nat, filter: Filter, output: Output, missing: S.Atom}

def fallback(q: Query) -> S.Atom:
  match q:
    case Find{k,v,f,out,z}: z

def equal(q: Query, row: List<&2,Nat>) -> Bool:
  match q:
    case Find{k,v,f,out,z}: Nat.is_eq(S.cell(row,k),v)

def check(f: Filter, row: List<&2,Nat>) -> Bool:
  match f:
    case Any{}: True{}
    case Negative{col}: Cmp.is_lt(Z.compare(S.cell(row,col),0n))
    case Nonnegative{col}: Cmp.is_ge(Z.compare(S.cell(row,col),0n))
    case Equals{col,v}: Nat.is_eq(S.cell(row,col),v)

def extra(q: Query, row: List<&2,Nat>) -> Bool:
  match q:
    case Find{k,v,f,out,z}: check(f,row)

def accepts(+q: Query, +row: List<&2,Nat>) -> Bool:
  Bool.and(equal(q,row),extra(q,row))

def result(q: Query, row: List<&2,Nat>) -> S.Atom:
  match q:
    case Find{k,v,f,Present{},z}: S.Bit{True{}}
    case Find{k,v,f,Field{c},z}: S.Word{S.cell(row,c)}

def select(+q: Query, +row: List<&2,Nat>, next: S.Atom) -> S.Atom:
  Bool.pick(S.Atom,accepts(q,row),result(q,row),next)

def decide(+q: Query, +row: List<&2,Nat>, next: S.Value) -> S.Value:
  S.choose(S.bit(accepts(q,row)),S.Good{result(q,row)},next)

def choose(+ok: Bool, +hit: S.Atom, +miss: S.Atom) ->
  {S.choose(S.bit(ok),S.Good{hit},S.Good{miss}) == S.Good{Bool.pick(S.Atom,ok,hit,miss)} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def chosen(+q: Query, +row: List<&2,Nat>, +more: S.Value, +next: S.Atom,
           ih: {more == S.Good{next} : S.Value}) ->
  {decide(q,row,more) == S.Good{select(q,row,next)} : S.Value}:
  %Equal.sym(S.Value,more,S.Good{next},ih) : {decide(q,row,_) == S.Good{select(q,row,next)} : S.Value}
    choose(accepts(q,row),result(q,row),next)

def first(n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: Query) -> S.Atom:
  match n:
    case 0n: fallback(q)
    case 1n+k:
      Bool.pick(S.Atom,Nat.is_lt(i,limit),
        select(q,S.row_at(xs,i),first(k,1n+i,limit,xs,q)),fallback(q))

def last(n: Nat, +xs: List<&2,List<&2,Nat>>, +q: Query) -> S.Atom:
  match n:
    case 0n: fallback(q)
    case 1n+ +k: select(q,S.row_at(xs,k),last(k,xs,q))
