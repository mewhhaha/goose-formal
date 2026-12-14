import Base
import ./LAWS.bend as L
import ./Lookup.bend as D
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Tables.bend as T
import ./Target.bend as Target
import ./TypeQuery.bend as K
import ./TypeRow.bend as R

def branch(b: Bool, yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(b),yes,no)

def one_of(+k: Nat, a: Nat, b: Nat, c: Nat, d: Nat, +yes: S.Value, no: S.Value) -> S.Value:
  branch(Nat.is_eq(k,a),yes,branch(Nat.is_eq(k,b),yes,branch(Nat.is_eq(k,c),yes,
    branch(Nat.is_ne(k,d),no,yes))))

def remaining(+k: Nat, wide: Bool) -> S.Value:
  addr = branch(Bool.not(wide),S.word(127n),S.word(126n))
  default = one_of(k,7n,5n,8n,9n,addr,S.word(127n))
  branch(Nat.is_ne(k,4n),one_of(k,0n,11n,12n,13n,S.word(0n),default),S.word(124n))

def machine(+order: Cmp, +k: Nat, +n: Nat, +wide: Bool) -> S.Value:
  +other = remaining(k,wide)
  +short = branch(Bool.not(Nat.is_eq(n,32n)),other,S.word(125n))
  +float = branch(Nat.is_eq(k,4n),Q.load(1n,order,short),other)
  +fn_type = branch(Bool.not(Nat.is_eq(k,10n)),float,S.word(126n))
  long = branch(Nat.is_eq(n,64n),S.word(126n),fn_type)
  rest = branch(Nat.is_eq(k,3n),Q.load(1n,order,long),fn_type)
  slice = branch(Bool.not(wide),S.word(126n),S.word(123n))
  branch(Nat.is_ne(k,1n),branch(Nat.is_ne(k,6n),rest,slice),S.word(64n))

def swap(+b: Bool, +yes: Nat, +no: Nat) ->
  {branch(Bool.not(b),S.word(no),S.word(yes)) == S.word(Bool.pick(Nat,b,yes,no)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def dispatch(+k: Nat, +n: Nat, +wide: Bool) ->
  {machine(LT{},k,n,wide) == S.word(L.code(k,n,wide)) : S.Value}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      P.pick(Nat.is_eq(n,64n),126n,127n)
    case 4n:
      swap(Nat.is_eq(n,32n),125n,124n)
    case 5n:
      swap(wide,126n,127n)
    case 6n:
      swap(wide,123n,126n)
    case 7n:
      swap(wide,126n,127n)
    case 8n:
      swap(wide,126n,127n)
    case 9n:
      swap(wide,126n,127n)
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n+other:
      {==}

def checked(+order: Cmp, +tag: Nat, +count: Nat, +wide: Bool, +p: S.Policy) ->
  {S.within(Cmp.is_lt(order),machine(order,tag,count,wide)) ==
   P.source(S.within(Cmp.is_lt(order),S.word(tag)),S.within(Cmp.is_lt(order),S.word(count)),wide,p) : S.Value}:
  match order:
    case LT{}:
      +v = S.word(L.code(tag,count,wide))
      +goal = P.source(S.word(tag),S.word(count),wide,p)
      Equal.trans(S.Value,machine(LT{},tag,count,wide),v,goal,
        dispatch(tag,count,wide),Equal.sym(S.Value,goal,v,P.present(tag,count,wide,p)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def path(+neg: Bool, +past: Bool, +checks: Nat, +order: Cmp, +tag: Nat, +count: Nat, +wide: Bool, +p: S.Policy) ->
  {K.branches(neg,past,S.word(0n),Q.load(checks,order,machine(order,tag,count,wide))) ==
   P.source(K.lookup(neg,past,Cmp.is_lt(order),tag),S.within(Cmp.is_lt(order),S.word(count)),wide,p) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      +body = machine(order,tag,count,wide)
      +hit = Cmp.is_lt(order)
      %Equal.sym(S.Value,Q.load(checks,order,body),S.within(hit,body),D.checked(checks,order,body)) :
        {_ == P.source(S.within(hit,S.word(tag)),S.within(hit,S.word(count)),wide,p) : S.Value}
      checked(order,tag,count,wide,p)

def Target.execution(xs,id,wide,program,data,header,m):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  path(R.negative(id),R.past(id,size),T.helper_checks(Target.code()),Nat.cmp(id,size),
    D.field(xs,id,0n),D.field(xs,id,2n),wide,S.Modulo{m})
