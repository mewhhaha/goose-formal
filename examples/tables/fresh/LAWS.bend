import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Cursor32.bend as D
import ./Model.bend as M
import ./NestSpec.bend as N

# The expression has to be a name with a symbol.
def unnamed(row: List<&2,Nat>) -> Bool:
  +row = row
  Bool.or(Bool.not(N.is_kind(row,17n)),Cmp.is_lt(Z.compare32(S.cell(row,11n),0n)))

def reference(kind: List<&2,Nat>) -> Bool:
  Nat.is_eq(S.cell(kind,0n),7n)

# Bit 1 marks a global and bit 2 a parameter.
def outside(symbol: List<&2,Nat>) -> Bool:
  Bool.not(Nat.is_eq(B.masked(64n,S.cell(symbol,5n),6n),0n))

def no(stop: Bool, answer: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  Bool.pick(Maybe<&2,Bool>,stop,Some{False{}},answer)

# A row outside its table is a fault, and so is None from the search.
def decide(node: Bool, unnamed: Bool, symbol: Bool, untyped: Bool, typed: Bool, reference: Bool, outside: Bool,
           bound: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  N.within(node,no(unnamed,N.within(symbol,no(untyped,N.within(typed,no(reference,no(outside,bound)))))))

# A name refers to a fresh local of owner if its symbol has a type that is
# not a reference, is not a global or parameter, and is bound below owner.
def result(+p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>,
           +e: Nat, +owner: Nat) -> Maybe<&2,Bool>:
  +row = S.row_at(nodes,S.bits64(e))
  +s = D.wide(S.cell(row,11n))
  +symbol = S.row_at(symbols,s)
  +t = S.cell(symbol,1n)
  decide(Nat.is_lt(S.bits64(e),S.rows(nodes)),unnamed(row),Nat.is_lt(s,S.rows(symbols)),Cmp.is_lt(Z.compare(t,0n)),
    Nat.is_lt(t,S.rows(types)),reference(S.row_at(types,t)),outside(symbol),N.search(p,nodes,S.bits64(owner),s,0n))

law fresh:
  for +nodes: List<&2,List<&2,Nat>>
  for +types: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +e: Nat
  for +owner: Nat
  {M.run(nodes,types,symbols,e,owner) == result(S.Exact{},nodes,types,symbols,e,owner) : Maybe<&2,Bool>}
