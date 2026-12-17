import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Scalar.bend as U

# The relative-type test requires a nonnegative length_storage.
# Zero already implies that condition, so only two cases remain.
def eligible(storage: Nat, kind: Nat, length: Nat) -> Bool:
  Bool.or(Nat.is_eq(storage,1n),Bool.and(Nat.is_eq(kind,7n),Nat.is_eq(length,0n)))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n)),
    eligible(S.cell(row,10n),S.cell(row,0n),S.cell(row,11n)))


def source(neg: Bool, past: Bool, +inside: Bool, storage: Nat, relative: S.Value,
  length: Nat, +p: S.Policy) -> S.Value:
  encoded = S.binary(S.Eq{},p,S.within(inside,S.word(storage)),S.word(1n))
  zero = S.binary(S.Eq{},p,S.within(inside,S.word(length)),S.word(0n))
  S.choose(S.choose(S.bit(neg),S.bit(True{}),S.bit(past)),S.bit(False{}),
    S.binary(S.Or{},p,encoded,S.binary(S.And{},p,relative,zero)))

def same(b: Bool) ->
  {S.choose(S.bit(b),S.bit(False{}),S.bit(False{})) == S.bit(False{}) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def reduced(+reference: Bool, +length: Nat) ->
  {S.choose(S.bit(Bool.and(reference,Cmp.is_ge(Z.compare(length,0n)))),
    S.bit(Nat.is_eq(length,0n)),S.bit(False{})) ==
   S.bit(Bool.and(reference,Nat.is_eq(length,0n))) : S.Value}:
  match reference length:
    case False{} _:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n+n:
      same(Cmp.is_ge(Z.compare(1n+n,0n)))

def either(+special: Bool, +reference: Bool, +length: Nat) ->
  {S.choose(S.bit(special),S.bit(True{}),
    S.choose(S.bit(Bool.and(reference,Cmp.is_ge(Z.compare(length,0n)))),
      S.bit(Nat.is_eq(length,0n)),S.bit(False{}))) ==
    S.bit(Bool.or(special,Bool.and(reference,Nat.is_eq(length,0n)))) : S.Value}:
  match special:
    case True{}:
      {==}
    case False{}:
      reduced(reference,length)

def relative(ok: Bool, kind: Nat, length: Nat) -> Bool:
  Bool.and(ok,Bool.and(Nat.is_eq(kind,7n),Cmp.is_ge(Z.compare(length,0n))))

def guarded(+order: Cmp, +storage: Nat, +kind: Nat, +length: Nat) ->
  {source(False{},Cmp.is_ge(order),Cmp.is_lt(order),storage,
    S.bit(relative(Cmp.is_lt(order),kind,length)),length,S.Exact{}) ==
    S.bit(Bool.and(Cmp.is_lt(order),eligible(storage,kind,length))) : S.Value}:
  match order:
    case LT{}:
      either(Nat.is_eq(storage,1n),Nat.is_eq(kind,7n),length)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +storage: Nat, +kind: Nat, +length: Nat) ->
  {source(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),
    Nat.is_lt(id,size),storage,S.bit(relative(K.valid(neg,huge,Nat.is_lt(id,size)),kind,length)),
    length,S.Exact{}) ==
    S.bit(Bool.and(K.valid(neg,huge,Nat.is_lt(id,size)),eligible(storage,kind,length))) : S.Value}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      guarded(Nat.cmp(0n,size),storage,kind,length)
    case False{} False{} 1n+n:
      guarded(Nat.cmp(1n+n,size),storage,kind,length)

def query(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  source(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),Nat.is_lt(id,n),S.cell(row,10n),
    U.source(xs,id,U.relative(row),S.Exact{}),S.cell(row,11n),S.Exact{})

def correct(+xs: List<&2,List<&2,Nat>>, +id: Nat) ->
  {query(xs,id) == S.bit(answer(xs,id)) : S.Value}:
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +rule = U.relative(row)
  +storage = S.cell(row,10n)
  +len = S.cell(row,11n)
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +inside = Nat.is_lt(id,n)
  %Equal.sym(S.Value,U.source(xs,id,rule,S.Exact{}),S.bit(U.result(xs,id,rule)),
    U.correct(xs,id,rule,S.Exact{},{==})) :
    {source(neg,past,inside,storage,_,len,S.Exact{}) == S.bit(answer(xs,id)) : S.Value}
  safe(Z.high(63n,id),Z.high(63n,n),id,n,storage,S.cell(row,0n),len)
