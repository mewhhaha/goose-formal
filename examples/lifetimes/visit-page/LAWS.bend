import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def chunk(node: Nat) -> Nat:
  S.signed_shift(S.bits64(node),10n)

def offset(node: Nat) -> Nat:
  B.masked(64n,S.bits64(node),1023n)

def grows(xs: Rows(), b: Nat) -> Bool:
  Cmp.is_ge(Z.compare(b,S.rows(xs)))

def base(xs: Rows(), b: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(xs,b),0n))

def record(xs: Rows(), ys: Rows(), cur: Nat) -> S.Atom:
  S.Field{13n,S.Table{xs},S.Field{14n,S.Table{ys},S.Field{15n,S.Word{cur},S.EmptyRecord{}}}}

# A repeated mark leaves the generations unchanged. The tables here
# already include any allocation, even when the generation is zero.
def mark(+xs: Rows(), +ys: Rows(), +cur: Nat, +i: Nat) -> S.Atom:
  +seen = Nat.is_eq(S.cell(S.row_at(ys,i),0n),cur)
  S.Pair{S.Bit{Bool.not(seen)},record(xs,Bool.pick(Rows(),seen,ys,S.replaced(ys,i,0n,cur)),cur)}

def first(+xs: Rows(), +ys: Rows(), cur: Nat, b: Nat, o: Nat) -> S.Atom:
  +n = S.rows(ys)
  mark(S.replaced(xs,b,0n,B.low(32n,n)),E.zero_rows(ys,S.sum(64n,n,1024n)),cur,S.sum(64n,n,o))

def select(+missing: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat) -> S.Atom:
  Bool.pick(S.Atom,missing,first(xs,ys,cur,b,o),mark(xs,ys,cur,S.sum(64n,base(xs,b),o)))

# A key outside the old directory is new. For a key inside, only
# a negative page number allocates new generation cells.
def result(grow: Bool, +xs: Rows(), +ys: Rows(), +cur: Nat, +b: Nat, +o: Nat) -> S.Atom:
  Bool.pick(S.Atom,grow,first(E.filled_rows(S.Ones{32n},xs,S.sum(64n,b,64n)),ys,cur,b,o),
    select(Cmp.is_lt(Z.compare(base(xs,b),0n)),xs,ys,cur,b,o))

def outcome(+xs: Rows(), ys: Rows(), cur: Nat, +node: Nat) -> S.Atom:
  +b = chunk(node)
  result(grows(xs,b),xs,ys,cur,b,offset(node))

law visit:
  for +xs: Rows()
  for +ys: Rows()
  for +cur: Nat
  for +node: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,cur,node),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,cur,node) == S.Good{outcome(xs,ys,cur,node)} : S.Value}
