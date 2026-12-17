import Base
import ./Semantics.bend as S
import ./TypeRow.bend as R
import ./ArrayDecision.bend as D

def yes() -> S.Value:
  S.bit(True{})

def no() -> S.Value:
  S.bit(False{})

def branch(test: Bool, x: S.Value, y: S.Value) -> S.Value:
  S.choose(S.bit(test),x,y)

def reads(x: Bool, y: Bool, next: S.Value) -> S.Value:
  branch(x,branch(y,next,S.Fault{}),S.Fault{})

def last(nested: Bool, d: Bool, same: Bool, next: S.Value) -> S.Value:
  match nested:
    case True{}: branch(d,no(),branch(Bool.not(same),next,no()))
    case False{}: branch(Bool.not(d),next,no())

def guard(nested: Bool, a: Bool, b: Bool, c: Bool, d: Bool, same: Bool, next: S.Value) -> S.Value:
  branch(a,no(),branch(b,no(),branch(c,no(),last(nested,d,same,next))))

def licensed(+nested: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +x: Cmp, +y: Cmp, +same: Bool,
             +out: Bool, f: @+u:Cmp -> @+v:Cmp -> S.Value,
             lhs: R.Legal(a,c,Cmp.is_lt(x)), rhs: R.Legal(b,d,Cmp.is_lt(y)), ok: {f(LT{},LT{}) == S.bit(out) : S.Value}) ->
  {guard(nested,a,b,c,d,same,reads(Cmp.is_lt(x),Cmp.is_lt(y),f(x,y))) ==
   S.bit(Bool.pick(Bool,D.reject(a,b,c,d,Bool.and(nested,same)),False{},out)) : S.Value}:
  match nested a b c d x y:
    case True{} True{} _ _ _ _ _: {==}
    case True{} False{} True{} _ _ _ _: {==}
    case True{} False{} False{} True{} _ _ _: {==}
    case True{} False{} False{} False{} True{} _ _: {==}
    case False{} True{} _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} False{} True{} _ _: {==}
    case _ False{} False{} False{} False{} EQ{} _:
      match lhs:
    case _ False{} False{} False{} False{} GT{} _:
      match lhs:
    case _ False{} False{} False{} False{} LT{} EQ{}:
      match rhs:
    case _ False{} False{} False{} False{} LT{} GT{}:
      match rhs:
    case False{} False{} False{} False{} False{} LT{} LT{}: ok
    case True{} False{} False{} False{} False{} LT{} LT{}:
      match same:
        case True{}: {==}
        case False{}: ok

def checked(+nested: Bool, +n: Nat, +i: Nat, +j: Nat, next: S.Value) -> S.Value:
  guard(nested,R.negative(i),R.negative(j),R.past(i,n),R.past(j,n),Nat.is_eq(i,j),
    reads(Nat.is_lt(i,n),Nat.is_lt(j,n),next))

def safe(+nested: Bool, +n: Nat, +i: Nat, +j: Nat, +out: Bool,
         f: @+u:Cmp -> @+v:Cmp -> S.Value, ok: {f(LT{},LT{}) == S.bit(out) : S.Value}) ->
  {checked(nested,n,i,j,f(Nat.cmp(i,n),Nat.cmp(j,n))) ==
   S.bit(D.permit(n,i,j,Bool.and(nested,Nat.is_eq(i,j)),out)) : S.Value}:
  licensed(nested,R.negative(i),R.negative(j),R.past(i,n),R.past(j,n),Nat.cmp(i,n),Nat.cmp(j,n),
    Nat.is_eq(i,j),out,f,R.legal(i,n),R.legal(j,n),ok)

# The optimizer tests the two possible slice/array orders before
# rechecking both array tags and reading the element columns.
def dispatch(a: Bool, +b: Bool, +c: Bool, d: Bool, rest: S.Value) -> S.Value:
  +pair = branch(Bool.not(c),no(),branch(b,rest,no()))
  +other = branch(Bool.not(c),pair,branch(Bool.not(d),pair,yes()))
  branch(Bool.not(a),other,branch(b,yes(),other))

def forms(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +x: S.Value, +out: Bool, ok: {x == S.bit(out) : S.Value}) ->
  {dispatch(a,b,c,d,x) ==
   S.bit(Bool.or(Bool.and(a,b),Bool.or(Bool.and(c,d),Bool.and(c,Bool.and(b,out))))) : S.Value}:
  match a b c d:
    case True{} True{} _ _: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case False{} _ False{} _: {==}
    case False{} _ True{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: ok

def pair(+a: Nat, +b: Nat, u: Bool, v: Bool, next: S.Value) -> S.Value:
  dispatch(Nat.is_eq(a,6n),Nat.is_eq(b,5n),Nat.is_eq(a,5n),Nat.is_eq(b,6n),reads(u,v,next))

def arrays(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, next: S.Value) -> S.Value:
  +n = S.rows(xs)
  checked(False{},n,i,j,pair(S.cell(S.row_at(xs,i),0n),S.cell(S.row_at(xs,j),0n),Nat.is_lt(i,n),Nat.is_lt(j,n),next))

def select(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +next: S.Value,
           ok: {next == S.bit(D.elements(xs,S.cell(S.row_at(xs,i),1n),S.cell(S.row_at(xs,j),1n),w)) : S.Value}) ->
  {arrays(xs,i,j,next) == S.bit(D.answer(xs,i,j,w)) : S.Value}:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  +a = S.cell(x,0n)
  +b = S.cell(y,0n)
  +out = D.elements(xs,S.cell(x,1n),S.cell(y,1n),w)
  safe(False{},S.rows(xs),i,j,D.forms(a,b,out),+u => +v => pair(a,b,Cmp.is_lt(u),Cmp.is_lt(v),next),
    forms(Nat.is_eq(a,6n),Nat.is_eq(b,5n),Nat.is_eq(a,5n),Nat.is_eq(b,6n),next,out,ok))

def kinds(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, next: S.Value) -> S.Value:
  same = Nat.is_eq(S.cell(S.row_at(xs,i),0n),S.cell(S.row_at(xs,j),0n))
  checked(True{},S.rows(xs),i,j,branch(same,next,yes()))
