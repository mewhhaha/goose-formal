import Base
import ./Bits.bend as B
import ./OperatorKey.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A

# The first branch skips the upper test on a negative index. The
# inner branch inverts the upper comparison to leave the read block.
def branch(lo: Cmp, hi: Cmp, order: Cmp, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(lo)),
    S.choose(S.bit(Bool.not(Cmp.is_lt(hi))),no,
      S.choose(S.bit(Cmp.is_lt(order)),yes,S.Fault{})),no)

def test(+id: Nat, +n: Nat, yes: S.Value, no: S.Value) -> S.Value:
  branch(Z.compare(id,0n),Z.compare(id,n),Nat.cmp(id,n),yes,no)

# The bounds check on the address cannot trap if both signed tests
# selected the field. This holds for any continuation of the read.
def visit(-f: @+v:Nat -> S.Value, +lo: Cmp, +hi: Cmp, +order: Cmp, +t: Nat, +x: Nat,
          ok: A.Covered(A.valid(lo,hi),order)) ->
  {branch(lo,hi,order,f(x),f(B.boundary(True{},t))) == f(K.bits(t,A.valid(lo,hi),x)) : S.Value}:
  match lo hi:
    case LT{} _: {==}
    case EQ{} LT{}:
      match order:
        case LT{}: {==}
        case EQ{}: match ok:
        case GT{}: match ok:
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}:
      match order:
        case LT{}: {==}
        case EQ{}: match ok:
        case GT{}: match ok:
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def next(-f: @+v:Nat -> S.Value, +t: Nat, +xs: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat) ->
  {test(id,S.rows(xs),f(S.cell(S.row_at(xs,id),k)),f(B.boundary(True{},t))) == f(K.field(t,xs,id,k)) : S.Value}:
  +n = S.rows(xs)
  visit(f,Z.compare(id,0n),Z.compare(id,n),Nat.cmp(id,n),t,S.cell(S.row_at(xs,id),k),A.covered(id,n))

def one(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +id: Nat,
        +a: Nat, +b: Nat, +c: Nat) -> S.Value:
  test(id,S.rows(xs),S.Good{K.keys(op,a,b,c,S.cell(S.row_at(xs,id),3n))},
    S.Good{K.keys(op,a,b,c,B.boundary(True{},t))})

def two(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +id: Nat, +a: Nat, +b: Nat) -> S.Value:
  test(id,S.rows(xs),one(t,xs,op,id,a,b,S.cell(S.row_at(xs,id),0n)),
    one(t,xs,op,id,a,b,B.boundary(True{},t)))

def three(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +left: Nat, +right: Nat, +a: Nat) -> S.Value:
  test(left,S.rows(xs),two(t,xs,op,right,a,S.cell(S.row_at(xs,left),3n)),
    two(t,xs,op,right,a,B.boundary(True{},t)))

def four(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +left: Nat, +right: Nat) -> S.Value:
  test(left,S.rows(xs),three(t,xs,op,left,right,S.cell(S.row_at(xs,left),0n)),
    three(t,xs,op,left,right,B.boundary(True{},t)))

def exact(+t: Nat, +xs: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat) ->
  {four(t,xs,op,l,r) == S.Good{K.result(t,xs,op,l,r)} : S.Value}:
  +a = K.field(t,xs,l,0n)
  +b = K.field(t,xs,l,3n)
  +c = K.field(t,xs,r,0n)
  +out : S.Value = S.Good{K.result(t,xs,op,l,r)}
  %Equal.sym(S.Value,four(t,xs,op,l,r),three(t,xs,op,l,r,a),
    next((+v => three(t,xs,op,l,r,v)),t,xs,l,0n)) : {_ == out : S.Value}
  %Equal.sym(S.Value,three(t,xs,op,l,r,a),two(t,xs,op,r,a,b),
    next((+v => two(t,xs,op,r,a,v)),t,xs,l,3n)) : {_ == out : S.Value}
  %Equal.sym(S.Value,two(t,xs,op,r,a,b),one(t,xs,op,r,a,b,c),
    next((+v => one(t,xs,op,r,a,b,v)),t,xs,r,0n)) : {_ == out : S.Value}
  next((+v => S.Good{K.keys(op,a,b,c,v)}),t,xs,r,3n)
