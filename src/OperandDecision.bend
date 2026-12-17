import Base
import ./Bits.bend as B
import ./OperandRows.bend as O
import ./Semantics.bend as S

def gate() -> S.Gate:
  S.TagIs{0n,False{},7n}

def follow(n: Nat,ys: List<&2,List<&2,Nat>>,t: Nat) -> S.Value:
  S.follow(n,ys,1n,False{},gate(),t)

def endpoint(+ys: List<&2,List<&2,Nat>>,t: Nat) -> S.Value:
  follow(1n+S.rows(ys),ys,t)

# Reference chains lead to a type kind. Only arrays and slices get
# an index expression. Only a struct gets a member expression.
def plain(array: Bool,+kind: Nat) -> Bool:
  match array:
    case True{}: Bool.and(Nat.is_ne(kind,5n),Nat.is_ne(kind,6n))
    case False{}: Nat.is_ne(kind,8n)

def token(xs: List<&2,List<&2,Nat>>,field: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(xs,field),3n))

def special(array: Bool,+xs: List<&2,List<&2,Nat>>,a: Nat,+b: Nat) -> S.Value:
  match array:
    case True{}: S.Good{O.marked(34n,xs,a,b)}
    case False{}: S.within(Nat.is_lt(b,S.rows(xs)),S.Good{O.member(xs,a,token(xs,b))})

def dispatch(+array: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,b: Nat,kind: Nat) -> S.Value:
  Bool.pick(S.Value,plain(array,kind),S.Good{O.identifier(xs,a)},special(array,xs,a,b))

def terminal(array: Bool,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,a: Nat,b: Nat,+j: Nat) -> S.Value:
  S.within(Nat.is_lt(j,S.rows(ys)),dispatch(array,xs,a,b,S.cell(S.row_at(ys,j),0n)))

def finish(array: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,a: Nat,b: Nat,v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{j}}: terminal(array,xs,ys,a,b,j)
    case _: S.Fault{}

def result(array: Bool,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,a: Nat,t: Nat,b: Nat) -> S.Value:
  finish(array,xs,ys,a,b,endpoint(ys,t))
