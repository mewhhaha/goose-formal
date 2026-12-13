import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q

# Both generators recognize A_GROW and A_GROWSHRINK. Wasm also
# recognizes A_VAR and A_LIMITED with a negative (dynamic) count.
def cases(wasm: Bool, +array: Nat, count: Nat) -> Q.Test:
  match wasm:
    case False{}:
      Q.Either{Q.Given{Nat.is_eq(array,3n)},Q.Given{Nat.is_eq(array,4n)}}
    case True{}:
      Q.Either{Q.Either{Q.Either{Q.Given{Nat.is_eq(array,1n)},Q.Given{Nat.is_eq(array,3n)}},
        Q.Given{Nat.is_eq(array,4n)}},Q.Both{Q.Given{Nat.is_eq(array,2n)},Q.Negative{count}}}

def rejected(wasm: Bool, id: Nat) -> Bool:
  Bool.and(wasm,Cmp.is_lt(Z.compare(id,13n)))

def owner(wasm: Bool, small: Bool, neg: Bool, huge: Bool, inside: Bool, kind: Nat,
  array: Nat, count: Nat) -> Bool:
  Bool.and(Bool.not(small),Bool.and(K.valid(neg,huge,inside),
    Bool.and(Nat.is_eq(kind,5n),Q.matches(cases(wasm,array,count)))))

def answer(+wasm: Bool, +xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  owner(wasm,rejected(wasm,id),Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n),
    S.cell(row,0n),S.cell(row,9n),S.cell(row,2n))

def check(wasm: Bool, +v: S.Value, count: Nat, inside: Bool, +p: S.Policy) -> S.Value:
  match wasm:
    case False{}:
      S.binary(S.Or{},p,S.binary(S.Eq{},p,v,S.word(3n)),S.binary(S.Eq{},p,v,S.word(4n)))
    case True{}:
      a = S.binary(S.Or{},p,S.binary(S.Eq{},p,v,S.word(1n)),S.binary(S.Eq{},p,v,S.word(3n)))
      b = S.binary(S.Or{},p,a,S.binary(S.Eq{},p,v,S.word(4n)))
      limited = S.binary(S.And{},p,S.binary(S.Eq{},p,v,S.word(2n)),
        S.binary(S.SignedLt{},p,S.within(inside,S.word(count)),S.word(0n)))
      S.binary(S.Or{},p,b,limited)

def field(+wasm: Bool, +array: Nat, +count: Nat, +inside: Bool, +p: S.Policy) -> S.Value:
  S.bind(S.within(inside,S.word(array)), +v => check(wasm,v,count,inside,p))

def source(wasm: Bool, small: Bool, neg: Bool, past: Bool, +inside: Bool,
  kind: Nat, array: Nat, count: Nat, +p: S.Policy) -> S.Value:
  other = S.binary(S.Ne{},p,K.lookup(neg,past,inside,kind),S.word(5n))
  S.choose(S.choose(S.bit(small),S.bit(True{}),other),S.bit(False{}),field(wasm,array,count,inside,p))

def known(+array_type: Bool, +wasm: Bool, +array: Nat, +count: Nat) ->
  {S.choose(S.bit(Bool.not(array_type)),S.bit(False{}),field(wasm,array,count,True{},S.Exact{})) ==
    S.bit(Bool.and(array_type,Q.matches(cases(wasm,array,count)))) : S.Value}:
  match array_type wasm:
    case False{} _:
      {==}
    case True{} True{}:
      Q.present(cases(True{},array,count))
    case True{} False{}:
      Q.present(cases(False{},array,count))

def checked(+order: Cmp, +wasm: Bool, +kind: Nat, +array: Nat, +count: Nat) ->
  {source(wasm,False{},False{},Cmp.is_ge(order),Cmp.is_lt(order),kind,array,count,S.Exact{}) ==
    S.bit(owner(wasm,False{},False{},False{},Cmp.is_lt(order),kind,array,count)) : S.Value}:
  match order:
    case LT{}:
      known(Nat.is_eq(kind,5n),wasm,array,count)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+small: Bool, +neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +wasm: Bool,
  +kind: Nat, +array: Nat, +count: Nat) ->
  {source(wasm,small,Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),
    Nat.is_lt(id,size),kind,array,count,S.Exact{}) ==
    S.bit(owner(wasm,small,neg,huge,Nat.is_lt(id,size),kind,array,count)) : S.Value}:
  match small neg huge id:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} 0n:
      {==}
    case False{} False{} True{} 1n+n:
      {==}
    case False{} False{} False{} 0n:
      checked(Nat.cmp(0n,size),wasm,kind,array,count)
    case False{} False{} False{} 1n+n:
      checked(Nat.cmp(1n+n,size),wasm,kind,array,count)

# The optimized branch takes eqz of an inequality. The direct call
# uses equality. In either case no field is read for a non-array.
def taken(explicit: Nat, array_type: Bool) -> Bool:
  match explicit:
    case 0n:
      Bool.not(Bool.not(array_type))
    case 1n+n:
      array_type

def load(+wasm: Bool, +array: Nat, +count: Nat, +order: Cmp, +extra: Nat, +rest: Q.Rest) -> S.Value:
  Q.load(1n,order,Q.control(cases(wasm,array,count),order,extra,rest))

def enter(explicit: Nat, array_type: Bool, body: S.Value, rest: Q.Rest) -> S.Value:
  S.choose(S.bit(taken(explicit,array_type)),body,Q.resume(S.bit(False{}),rest))

def run(wasm: Bool, small: Bool, neg: Bool, past: Bool, +explicit: Nat, +order: Cmp, extra: Nat,
  kind: Nat, array: Nat, count: Nat, +rest: Q.Rest) -> S.Value:
  +no = Q.resume(S.bit(False{}),rest)
  +body = load(wasm,array,count,order,extra,rest)
  S.choose(S.bit(small),no,K.branches(neg,past,no,
    Q.load(explicit,order,enter(explicit,Nat.is_eq(kind,5n),body,rest))))

def field_correct(+wasm: Bool, +array: Nat, +count: Nat, +extra: Nat, +rest: Q.Rest, +p: S.Policy) ->
  {load(wasm,array,count,LT{},extra,rest) ==
    Q.resume(field(wasm,array,count,True{},p),rest) : S.Value}:
  match wasm:
    case True{}:
      +tests = cases(True{},array,count)
      %Equal.sym(S.Value,Q.source(tests,True{},p),Q.wrapped(Q.outcome(tests,True{})),Q.normalized(tests,True{},p)) :
        {Q.control(tests,LT{},extra,rest) == Q.resume(_,rest) : S.Value}
      Q.evaluated(tests,LT{},extra,rest)
    case False{}:
      +tests = cases(False{},array,count)
      %Equal.sym(S.Value,Q.source(tests,True{},p),Q.wrapped(Q.outcome(tests,True{})),Q.normalized(tests,True{},p)) :
        {Q.control(tests,LT{},extra,rest) == Q.resume(_,rest) : S.Value}
      Q.evaluated(tests,LT{},extra,rest)

def entered(+explicit: Nat, +array_type: Bool, +wasm: Bool, +array: Nat, +count: Nat,
  +extra: Nat, +rest: Q.Rest, +p: S.Policy) ->
  {enter(explicit,array_type,load(wasm,array,count,LT{},extra,rest),rest) ==
   Q.resume(S.choose(S.bit(Bool.not(array_type)),S.bit(False{}),
     field(wasm,array,count,True{},p)),rest) : S.Value}:
  match explicit array_type:
    case 0n False{}:
      {==}
    case 1n+n False{}:
      {==}
    case 0n True{}:
      field_correct(wasm,array,count,extra,rest,p)
    case 1n+n True{}:
      field_correct(wasm,array,count,extra,rest,p)

def stopped(+rest: Q.Rest) -> {S.Fault{} == Q.resume(S.Fault{},rest) : S.Value}:
  match rest:
    case Q.Finish{}:
      {==}
    case Q.ContinueWith{_,_}:
      {==}

# The rest of the caller can use the owner bit directly or branch
# on it. If the helper fails, neither continuation may run.
def compiled(+small: Bool, +neg: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +extra: Nat,
  +wasm: Bool, +kind: Nat, +array: Nat, +count: Nat, +rest: Q.Rest, +p: S.Policy) ->
  {run(wasm,small,neg,past,explicit,order,extra,kind,array,count,rest) ==
   Q.resume(source(wasm,small,neg,past,Cmp.is_lt(order),kind,array,count,p),rest) : S.Value}:
  match small neg past explicit order:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} 0n LT{}:
      entered(0n,Nat.is_eq(kind,5n),wasm,array,count,extra,rest,p)
    case False{} False{} False{} 1n+n LT{}:
      entered(1n+n,Nat.is_eq(kind,5n),wasm,array,count,extra,rest,p)
    case False{} False{} False{} 0n EQ{}:
      stopped(rest)
    case False{} False{} False{} 0n GT{}:
      stopped(rest)
    case False{} False{} False{} 1n+n EQ{}:
      stopped(rest)
    case False{} False{} False{} 1n+n GT{}:
      stopped(rest)
