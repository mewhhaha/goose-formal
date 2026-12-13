import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def read(+inside: Bool, +v: Nat) ->
  {S.widen32(S.within(inside,S.word(v))) == S.within(inside,S.word(L.wide(v))) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def select(+sign: Cmp, +n: Bool, +r: Bool, +node: Nat, +owner: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.widen32(S.within(n,S.word(node))),
    S.widen32(S.within(r,S.word(owner)))) ==
   S.within(Bool.pick(Bool,Cmp.is_lt(sign),r,n),
     S.word(L.wide(Bool.pick(Nat,Cmp.is_lt(sign),owner,node)))) : S.Value}:
  match sign:
    case LT{}:
      read(r,owner)
    case EQ{}:
      read(n,node)
    case GT{}:
      read(n,node)

def L.alt_type(nodes,roots,root,component):
  +nodes = nodes
  +roots = roots
  +component = component
  +i = L.wide(component)
  +j = L.wide(root)
  select(Z.compare32(component,0n),Nat.is_lt(i,S.rows(nodes)),Nat.is_lt(j,S.rows(roots)),
    S.cell(S.row_at(nodes,i),10n),S.cell(S.row_at(roots,j),3n))

def valid(+neg: Bool, +r: Bool, +n: Bool, +answer: Nat,
  ok: {S.choose(S.bit(neg),S.bit(r),S.bit(n)) == S.bit(True{}) : S.Value}) ->
  {S.within(Bool.pick(Bool,neg,r,n),S.word(answer)) == S.word(answer) : S.Value}:
  match neg:
    case True{}:
      %Equal.sym(S.Value,S.bit(r),S.bit(True{}),ok) :
        {S.within(Q.flag(_),S.word(answer)) == S.word(answer) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,S.bit(n),S.bit(True{}),ok) :
        {S.within(Q.flag(_),S.word(answer)) == S.word(answer) : S.Value}
      {==}

def Safety.total(nodes,roots,root,component,ok):
  +nodes = nodes
  +roots = roots
  +root = root
  +component = component
  +answer = L.answer(nodes,roots,root,component)
  (S.Word{answer},Equal.trans(S.Value,Model.run(nodes,roots,root,component),
    S.within(L.valid(nodes,roots,root,component),S.word(answer)),S.word(answer),
    L.alt_type(nodes,roots,root,component),
    valid(Cmp.is_lt(Z.compare32(component,0n)),Nat.is_lt(L.wide(root),S.rows(roots)),
      Nat.is_lt(L.wide(component),S.rows(nodes)),answer,ok)))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (Nil{}, (0n, (0n, {==}))))
