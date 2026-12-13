import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Target.bend as Target

def lookup(+order: Cmp, +v: Nat) ->
  {Q.load(1n,order,S.word(L.wide(v))) ==
    S.widen32(S.within(Cmp.is_lt(order),S.word(v))) : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def select(+sign: Cmp, +n: Cmp, +r: Cmp, +node: Nat, +owner: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),Q.load(1n,r,S.word(L.wide(owner))),
    Q.load(1n,n,S.word(L.wide(node)))) ==
   S.choose(S.bit(Cmp.is_ge(sign)),S.widen32(S.within(Cmp.is_lt(n),S.word(node))),
    S.widen32(S.within(Cmp.is_lt(r),S.word(owner)))) : S.Value}:
  match sign:
    case LT{}:
      lookup(r,owner)
    case EQ{}:
      lookup(n,node)
    case GT{}:
      lookup(n,node)

def Target.execution(nodes,roots,root,component,p,l,alt,data,header,rows,m):
  +nodes = nodes
  +roots = roots
  +component = component
  +i = L.wide(component)
  +j = L.wide(root)
  select(Z.compare32(component,0n),Nat.cmp(i,S.rows(nodes)),Nat.cmp(j,S.rows(roots)),
    S.cell(S.row_at(nodes,i),10n),S.cell(S.row_at(roots,j),3n))
