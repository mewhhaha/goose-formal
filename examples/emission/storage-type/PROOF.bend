import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StorageTypeText.bend as T

# The entry condition mirrors the branch that actually executes the
# multiplication. Invalid IDs short-circuit both column reads.
def condition(a: Cmp,b: Cmp,+c: Cmp,k: Nat,n: Nat) -> S.Value:
  lo = S.bit(Cmp.is_ge(a))
  hi = S.bit(Cmp.is_lt(b))
  kind = S.within(Cmp.is_lt(c),S.word(k))
  +size = S.within(Cmp.is_lt(c),S.word(n))
  valid = S.choose(lo,hi,S.bit(False{}))
  relative = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(7n)),
    S.binary(S.SignedGe{},S.Exact{},size,S.word(0n)))
  S.choose(S.binary(S.And{},S.Exact{},valid,relative),
    S.choose(S.binary(S.Eq{},S.Exact{},size,S.word(0n)),S.bit(True{}),
      S.binary(S.SignedMul{True{}},S.Exact{},size,S.word(8n))),S.bit(True{}))

def live(+kind: Bool,+nonnegative: Bool,+zero: Bool,+safe: Bool) ->
  {S.choose(S.choose(S.bit(kind),S.bit(nonnegative),S.bit(False{})),
    S.choose(S.bit(zero),S.bit(True{}),S.bit(safe)),S.bit(True{})) ==
    T.guard(Bool.and(kind,nonnegative),zero,safe) : S.Value}:
  match kind:
    case True{}: {==}
    case False{}: {==}

def entry(+a: Cmp,+b: Cmp,+c: Cmp,+k: Nat,+n: Nat,ok: T.readable(a,b,c)) ->
  {condition(a,b,c,k,n) == T.guard(T.select(a,b,k,n),Nat.is_eq(n,0n),S.product_fits(n,8n)) : S.Value}:
  match a b:
    case LT{} _: {==}
    case EQ{} LT{}:
      %Equal.sym(Cmp,c,LT{},ok) :
        {condition(EQ{},LT{},_,k,n) == T.guard(T.select(EQ{},LT{},k,n),Nat.is_eq(n,0n),S.product_fits(n,8n)) : S.Value}
      live(Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)),Nat.is_eq(n,0n),S.product_fits(n,8n))
    case GT{} LT{}:
      %Equal.sym(Cmp,c,LT{},ok) :
        {condition(GT{},LT{},_,k,n) == T.guard(T.select(GT{},LT{},k,n),Nat.is_eq(n,0n),S.product_fits(n,8n)) : S.Value}
      live(Nat.is_eq(k,7n),Cmp.is_ge(Z.compare(n,0n)),Nat.is_eq(n,0n),S.product_fits(n,8n))
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def claim(xs: List<&2,List<&2,Nat>>,pre: List<&2,Nat>,id: Nat) -> S.Value:
  G.eval(Requires.entry(),C.inputs(xs,pre,id),S.Exact{})

def modeled(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+id: Nat) ->
  {Model.run(xs,pre,id) == T.raw(xs,pre,S.bits64(id),S.Exact{}) : S.Value}:
  {==}

# This covers failures as well as successes. The only possible fault
# is the signed overflow excluded by the entry condition.
def exact(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+id: Nat) ->
  {Model.run(xs,pre,id) == S.choose(claim(xs,pre,id),T.text(xs,pre,id),S.Fault{}) : S.Value}:
  +i = S.bits64(id)
  +size = S.rows(xs)
  +row = S.row_at(xs,i)
  +k = S.cell(row,0n)
  +n = S.cell(row,11n)
  +a = Z.compare(i,0n)
  +b = Z.compare(i,size)
  +c = Nat.cmp(i,size)
  +check = T.guard(T.select(a,b,k,n),Nat.is_eq(n,0n),S.product_fits(n,8n))
  %Equal.sym(S.Value,claim(xs,pre,id),check,entry(a,b,c,k,n,T.allowed(i,size))) :
    {Model.run(xs,pre,id) == S.choose(_,T.text(xs,pre,id),S.Fault{}) : S.Value}
  Equal.trans(S.Value,Model.run(xs,pre,id),T.raw(xs,pre,i,S.Exact{}),
    S.choose(check,T.text(xs,pre,id),S.Fault{}),modeled(xs,pre,id),
    T.paths(a,b,c,k,pre,i,n,S.Exact{},T.allowed(i,size)))

def L.emit(xs,pre,id,ok):
  +xs = xs
  +pre = pre
  +id = id
  %ok :
    {Model.run(xs,pre,id) == S.choose(_,T.text(xs,pre,id),S.Fault{}) : S.Value}
  exact(xs,pre,id)

def Safety.total(xs,pre,id,ok):
  +xs = xs
  +pre = pre
  +id = id
  (S.Buffer{pre,T.suffix(xs,S.bits64(id))},L.emit(xs,pre,id,ok))

def Safety.satisfiable():
  # A nonempty reference cell exercises the guarded multiplication.
  ([[7n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n]],([],(0n,{==})))
