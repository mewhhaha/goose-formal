import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LinkedGuard.bend as J
import ./Token.bend as T

# An i32 link is tested at its declared width and sign-extended at
# each table index. No restriction is needed on the sentinel value.
def wide(i: Nat) -> Nat:
  S.link(True{},i)

def value(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def seed(+xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(value(xs,i,k)))

def path(+ys: List<&2,List<&2,Nat>>, k: Nat, i: Nat) -> Bool:
  S.acyclic(1n+S.rows(ys),ys,k,True{},S.Always{},Nil{},wide(i))

def condition(inside: Bool, first: Nat, ys: List<&2,List<&2,Nat>>, k: Nat) -> S.Value:
  +in_range = inside
  S.choose(S.bit(in_range),S.check_path(S.widen32(S.within(in_range,S.word(first))),
    S.table(ys),k,True{},S.Always{}),S.bit(False{}))

def truth(+v: Bool, ok: {S.bit(v) == S.bit(True{}) : S.Value}) -> A.Truth(v):
  match v:
    case True{}: Unit{}
    case False{}: T.yes(S.bit(False{}),ok)

def accepted(+inside: Bool, +first: Nat, +ys: List<&2,List<&2,Nat>>, +k: Nat,
             ok: {condition(inside,first,ys,k) == S.bit(True{}) : S.Value}) ->
  A.Truth(inside) & A.Truth(path(ys,k,first)):
  match inside:
    case True{}:
      (Unit{},truth(path(ys,k,first),ok))
    case False{}:
      Empty.absurd(A.Truth(False{}) & A.Truth(path(ys,k,first)),T.yes(S.bit(False{}),ok))

# Produce a genuine empty chain without unfolding a large unary
# constant. The sign bit of 2^31 is set at the stored width.
def reflexive(+i: Nat) -> {Nat.is_ge(i,i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+n: reflexive(n)

def high(+n: Nat) -> {Z.high(n,Z.weight(n)) == True{} : Bool}:
  Equal.trans(Bool,Z.high(n,Z.weight(n)),Nat.is_ge(Z.weight(n),Z.weight(n)),True{},
    Z.sign_threshold(n,Z.weight(n)),reflexive(Z.weight(n)))

def negative(+n: Nat, sign: {Z.high(31n,n) == True{} : Bool}) ->
  {Z.compare(wide(n),0n) == LT{} : Cmp}:
  %J.zero(n) : {_ == LT{} : Cmp}
  %Equal.sym(Bool,Z.high(31n,n),True{},sign) :
    {Z.order(_,False{},n,0n) == LT{} : Cmp}
  {==}

def empty(+i: Nat, +k: Nat, signed: {Z.compare(wide(i),0n) == LT{} : Cmp}) ->
  {condition(True{},i,Nil{},k) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(wide(i),0n),LT{},signed) :
    {S.bit(Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(wide(i),0n),False{}))) == S.bit(True{}) : S.Value}
  {==}
