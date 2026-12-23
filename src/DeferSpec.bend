import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./EffectSpec.bend as E

# Whether some open loop entry is a defer whose function is the current
# function or one reached from it by leaving function values. The search
# stops after any other function, such as a nested one with a name. None is
# a failed step, or more steps than rows because the owners form a cycle.
def named(+nodes: List<&2,List<&2,Nat>>, +at: Nat) -> Bool:
  +row = S.row_at(nodes,at)
  Bool.or(Nat.is_ne(D.wide(S.cell(row,2n)),43n),Cmp.is_lt(Z.compare32(S.cell(row,11n),0n)))

# The functions from one node outwards. A function value names a symbol
# in column 11, and column 7 of the symbol is the enclosing function.
def owners(k: Nat, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +wanted: Nat, +at: Nat) -> E.Answer():
  match k:
    case 0n: None{}
    case 1n+j:
      +name = D.wide(S.cell(S.row_at(nodes,at),11n))
      Bool.pick(E.Answer(),Cmp.is_ge(Z.compare(at,0n)),Bool.pick(E.Answer(),Nat.is_eq(wanted,at),Some{True{}},
        E.need(Nat.is_lt(at,S.rows(nodes)),Bool.pick(E.Answer(),named(nodes,at),Some{False{}},
          E.need(Nat.is_lt(name,S.rows(symbols)),owners(j,nodes,symbols,wanted,S.cell(S.row_at(symbols,name),7n)))))),Some{False{}})

# A subtraction of one. The checked build faults when it overflows.
def previous(i: Nat) -> Nat:
  S.difference(64n,i,1n)

def steps(p: S.Policy, i: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Minus{},63n,i,1n)
    case S.Modulo{m}: True{}

# The entries of the loop stack, from entry i down. Each holds its node in
# column 0 and its function in column 2. A defer has kind 59.
def entries(k: Nat, +m: Nat, +p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +i: Nat) -> E.Answer():
  match k:
    case 0n: None{}
    case 1n+j:
      +row = S.row_at(stack,i)
      +node = S.cell(row,0n)
      +next = entries(j,m,p,nodes,symbols,stack,start,previous(i))
      Bool.pick(E.Answer(),Cmp.is_ge(Z.compare(i,0n)),E.need(Nat.is_lt(i,S.rows(stack)),E.need(steps(p,i),E.need(Nat.is_lt(node,S.rows(nodes)),
        Bool.pick(E.Answer(),Nat.is_ne(D.wide(S.cell(S.row_at(nodes,node),2n)),59n),next,
          E.either(owners(m,nodes,symbols,S.cell(row,2n),start),next))))),Some{False{}})

def result(+p: S.Policy, +nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) -> E.Answer():
  E.need(steps(p,count),entries(1n+S.rows(stack),1n+S.rows(nodes),p,nodes,symbols,stack,start,previous(count)))
