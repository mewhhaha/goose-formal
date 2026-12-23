import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

# Inserting a row into the chain of its hash bucket. Column zero of a
# link is the row behind it, column one its hash. Column zero of a bucket
# is its first row, column one its last. A negative row is no row.
def owner(buckets: List<&2,List<&2,Nat>>, links: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{16n,S.Table{buckets},S.Field{17n,S.Table{links},S.EmptyRecord{}}}

def bucket(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.masked(64n,S.cell(S.row_at(b,i),1n),S.difference(64n,S.rows(a),1n))

# The place of a new row in an ordered chain: the row before it, if any,
# and the row behind it.
type Gap is Data:
  Gap{before: Maybe<&2,Nat>, at: Nat}

def gap(n: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat, +p: Maybe<&2,Nat>, +at: Nat) -> Gap:
  match n:
    case 0n: Gap{p,at}
    case 1n+k:
      Bool.pick(Gap,S.ahead(True{},i,at),gap(k,b,i,Some{at},S.cell(S.row_at(b,at),0n)),Gap{p,at})

def joined(g: Gap, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat) -> S.Atom:
  match g:
    case Gap{None{},+at}: owner(S.replaced(a,k,0n,i),S.replaced(b,i,0n,at))
    case Gap{Some{+q},+at}: owner(a,S.replaced(S.replaced(b,i,0n,at),q,0n,i))

# The first row of a bucket is also its last. A row behind the last one
# extends the chain. Any other row goes into its gap.
def placed(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +empty: Bool, +behind: Bool) -> S.Atom:
  +ys = S.replaced(b,i,0n,S.all_ones(b))
  Bool.pick(S.Atom,empty,owner(S.replaced(S.replaced(a,k,0n,i),k,1n,i),ys),
    Bool.pick(S.Atom,behind,owner(S.replaced(a,k,1n,i),S.replaced(ys,S.cell(S.row_at(a,k),1n),0n,i)),
      joined(gap(1n+S.rows(b),b,i,None{},S.cell(S.row_at(a,k),0n)),a,b,i,k)))

def linked(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +k = bucket(a,b,i)
  +last = S.cell(S.row_at(a,k),1n)
  placed(a,b,i,k,Cmp.is_lt(Z.compare(last,0n)),Cmp.is_lt(Z.compare(last,i)))

# The hash selects a bucket, and that bucket is empty, ends in front of
# the new row or starts a finite chain.
def ready(+b: List<&2,List<&2,Nat>>, +i: Nat, +head: S.Value, +last: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},last,S.word(0n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},last,S.length(S.table(b))),
      S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},last,S.word(i)),
        S.check_path(head,S.table(b),0n,False{},S.Always{}))))

def cell(+a: List<&2,List<&2,Nat>>, +k: S.Value, column: Nat) -> S.Value:
  S.apply(~S.column,S.table(a),S.apply(~S.pair,k,S.word(column)))

def chosen(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},cell(b,S.word(i),1n),
    S.calculate(S.Minus{},False{},S.Exact{},S.length(S.table(a)),S.word(1n)))

def allowed(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +k = chosen(a,b,i)
  S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.table(b))),
    S.binary(S.And{},S.Exact{},S.binary(S.SignedGt{},S.Exact{},S.length(S.table(a)),S.word(0n)),
      ready(b,i,cell(a,k,0n),cell(a,k,1n))))
