import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TokenWindow.bend as X

def defaults() -> List<&2,Nat>:
  [104n,97n,115n,95n,100n,101n,102n,97n,117n,108n,116n]

def same() -> List<&2,Nat>:
  [115n,97n,109n,101n]

def linear() -> List<&2,Nat>:
  [104n,111n,108n,100n,115n,95n,108n,105n,110n,101n,97n,114n]

# Match the entire token window. A missing token denotes empty text.
# A malformed window on an existing row yields a fault.
def tag(a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.choose(a,S.word(1n),S.choose(b,S.word(2n),S.choose(c,S.word(3n),S.word(0n))))

def query(+data: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  tag(X.same(data,tokens,id,defaults()),X.same(data,tokens,id,same()),X.same(data,tokens,id,linear()))

def token(row: List<&2,Nat>) -> Nat:
  B.extend(31n,32n,S.cell(row,3n))

def other(row: List<&2,Nat>) -> Bool:
  Nat.is_ne(B.extend(31n,32n,S.cell(row,2n)),17n)

def empty(row: List<&2,Nat>) -> Bool:
  Cmp.is_lt(Z.compare32(S.cell(row,4n),0n))

def free(row: List<&2,Nat>) -> Bool:
  Cmp.is_lt(Z.compare32(S.cell(row,13n),0n))

# Only a name node with a child and no auxiliary index is a query.
def decode(other: Bool, empty: Bool, free: Bool, result: S.Value) -> S.Value:
  S.choose(S.bit(other),S.word(0n),S.choose(S.bit(empty),S.word(0n),S.choose(S.bit(free),result,S.word(0n))))

def select(+row: List<&2,Nat>, result: S.Value) -> S.Value:
  decode(other(row),empty(row),free(row),result)

def dispatch(negative: Bool, inside: Bool, row: List<&2,Nat>, result: S.Value) -> S.Value:
  S.choose(S.bit(negative),S.word(0n),S.within(inside,select(row,result)))

def expansion(+data: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +nodes: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +row = S.row_at(nodes,i)
  dispatch(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(nodes)),row,query(data,tokens,token(row)))

law classify:
  for +data: List<&2,Nat>
  for +tokens: List<&2,List<&2,Nat>>
  for +nodes: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(data,tokens,nodes,i) == expansion(data,tokens,nodes,i) : S.Value}
