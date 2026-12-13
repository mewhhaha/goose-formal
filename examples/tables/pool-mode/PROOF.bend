import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Query.bend as Q
import ./Lookup.bend as D
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def inspect(value: S.Value, +p: S.Policy) -> S.Value:
  S.bind(value,+v =>
    S.choose(S.binary(S.Eq{},p,S.binary(S.BitAnd{64n},p,v,S.power(17n)),S.word(0n)),
      S.word(0n),
      S.choose(S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,v,S.power(18n)),S.word(0n)),
        S.word(2n),S.word(1n))))

def classify(+pool: Bool, +slices: Bool) ->
  {S.choose(S.bit(Nat.is_eq(B.place(17n,pool),0n)),S.word(0n),
    S.choose(S.bit(Nat.is_ne(B.place(18n,slices),0n)),S.word(2n),S.word(1n))) ==
    S.word(L.mode(pool,slices)) : S.Value}:
  match pool slices:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def flags(+missing: Bool, +hit: Bool, +v: Nat) ->
  {S.choose(S.bit(missing),S.word(0n),inspect(S.within(hit,S.word(v)),S.Exact{})) ==
   S.within(Bool.or(missing,hit),
     S.word(Bool.pick(Nat,missing,0n,L.mode(B.test(17n,v),B.test(18n,v))))) : S.Value}:
  match missing hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      classify(B.test(17n,v),B.test(18n,v))

def source(neg: Bool, hit: Bool, node: Nat, nodes: List<&2,List<&2,Nat>>, +p: S.Policy) -> S.Value:
  +v = S.within(hit,S.word(node))
  S.choose(S.choose(S.bit(neg),S.bit(True{}),S.binary(S.SignedLt{},p,v,S.word(0n))),
    S.word(0n),inspect(D.read(nodes,v,1n),p))

def select(+neg: Bool, +hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>) ->
  {source(neg,hit,node,nodes,S.Exact{}) ==
    S.within(L.valid(neg,hit,node,nodes),S.word(L.answer(neg,node,nodes))) : S.Value}:
  match neg hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      flags(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node),D.field(nodes,node,1n))

def L.pool_mode(nodes,symbols,id):
  +id = id
  +symbols = symbols
  select(Cmp.is_lt(Z.compare(id,0n)),D.inside(symbols,id),D.field(symbols,id,2n),nodes)

def condition(neg: Bool, +hit: Bool, node: Nat, nodes: List<&2,List<&2,Nat>>) -> S.Value:
  +v = S.within(hit,S.word(node))
  +p : S.Policy = S.Exact{}
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(hit),
    S.binary(S.Or{},p,S.binary(S.SignedLt{},p,v,S.word(0n)),S.binary(S.Lt{},p,v,S.word(S.rows(nodes)))),
    S.bit(False{})))

def condition_ok(+neg: Bool, +hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>) ->
  {condition(neg,hit,node,nodes) == S.bit(L.valid(neg,hit,node,nodes)) : S.Value}:
  match neg hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      Q.disjunction(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node))

def Safety.total(nodes,symbols,id,ok):
  +nodes = nodes
  +symbols = symbols
  +id = id
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +hit = D.inside(symbols,id)
  +node = D.field(symbols,id,2n)
  +answer = L.answer(neg,node,nodes)
  (S.Word{answer},D.defined(Model.run(nodes,symbols,id),L.valid(neg,hit,node,nodes),answer,
    condition(neg,hit,node,nodes),L.pool_mode(nodes,symbols,id),condition_ok(neg,hit,node,nodes),ok))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (Nil{} <> Nil{}, (0n, {==})))
