import Base
import ./LAWS.bend as L
import ./Lookup.bend as D
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TypeQuery.bend as K
import ./TypeRow.bend as R

def eq(v: S.Value, tag: Nat, p: S.Policy) -> S.Value:
  S.binary(S.Eq{},p,v,S.word(tag))

def one_of(+v: S.Value, a: Nat, b: Nat, c: Nat, d: Nat, +p: S.Policy) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.Or{},p,S.binary(S.Or{},p,eq(v,a,p),eq(v,b,p)),eq(v,c,p)),eq(v,d,p))

def source(+v: S.Value, +count: S.Value, +wide: Bool, +p: S.Policy) -> S.Value:
  long = S.binary(S.And{},p,eq(v,3n,p),eq(count,64n,p))
  single = S.binary(S.And{},p,eq(v,4n,p),eq(count,32n,p))
  S.seq(v,S.choose(eq(v,1n,p),S.word(64n),
    S.choose(eq(v,6n,p),S.choose(S.bit(wide),S.word(123n),S.word(126n)),
    S.choose(S.binary(S.Or{},p,long,eq(v,10n,p)),S.word(126n),
    S.choose(single,S.word(125n),
    S.choose(eq(v,4n,p),S.word(124n),
    S.choose(one_of(v,0n,11n,12n,13n,p),S.word(0n),
    S.choose(one_of(v,7n,5n,8n,9n,p),S.choose(S.bit(wide),S.word(126n),S.word(127n)),
      S.word(127n)))))))))

def pick(+b: Bool, +yes: Nat, +no: Nat) ->
  {S.choose(S.bit(b),S.word(yes),S.word(no)) == S.word(Bool.pick(Nat,b,yes,no)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def long(+b: Bool) ->
  {S.choose(S.choose(S.bit(b),S.bit(True{}),S.bit(False{})),S.word(126n),S.word(127n)) ==
   S.word(Bool.pick(Nat,b,126n,127n)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def present(+tag: Nat, +count: Nat, +wide: Bool, p: S.Policy) ->
  {source(S.word(tag),S.word(count),wide,p) == S.word(L.code(tag,count,wide)) : S.Value}:
  match tag:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      long(Nat.is_eq(count,64n))
    case 4n:
      pick(Nat.is_eq(count,32n),125n,124n)
    case 5n:
      pick(wide,126n,127n)
    case 6n:
      pick(wide,123n,126n)
    case 7n:
      pick(wide,126n,127n)
    case 8n:
      pick(wide,126n,127n)
    case 9n:
      pick(wide,126n,127n)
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

def select(+neg: Bool, +past: Bool, +hit: Bool, +tag: Nat, +count: Nat, +wide: Bool, p: S.Policy,
           ok: R.Legal(neg,past,hit)) ->
  {source(K.lookup(neg,past,hit,tag),S.within(hit,S.word(count)),wide,p) ==
   S.word(Bool.pick(Nat,R.present(neg,past),L.code(tag,count,wide),0n)) : S.Value}:
  match neg past hit:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} False{}:
      match ok:
    case False{} False{} True{}:
      present(tag,count,wide,p)

def L.wasm_type(xs,id,wide):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  select(R.negative(id),R.past(id,size),D.inside(xs,id),D.field(xs,id,0n),D.field(xs,id,2n),
    wide,S.Exact{},R.legal(id,size))

def Safety.total(xs,id,wide):
  +xs = xs
  +id = id
  +wide = wide
  (S.Word{L.answer(xs,id,wide)},L.wasm_type(xs,id,wide))
