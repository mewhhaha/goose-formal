import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Query.bend as Q
import ./Lookup.bend as D
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def width(wide: Bool) -> S.Value:
  S.choose(S.bit(wide),S.word(8n),S.word(4n))

def inspect(value: S.Value, wide: Bool, +p: S.Policy) -> S.Value:
  S.bind(value,+v =>
    S.choose(S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,v,S.power(18n)),S.word(0n)),
      S.word(512n),
      S.choose(S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,v,S.power(17n)),S.word(0n)),
        width(wide),S.word(0n))))

def classify(+slices: Bool, +pool: Bool, +wide: Bool) ->
  {S.choose(S.bit(Nat.is_ne(B.place(18n,slices),0n)),S.word(512n),
    S.choose(S.bit(Nat.is_ne(B.place(17n,pool),0n)),width(wide),S.word(0n))) ==
    S.word(L.stride(slices,pool,wide)) : S.Value}:
  match slices pool wide:
    case True{} _ _:
      {==}
    case False{} False{} _:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}

def flags(+negative: Bool, +hit: Bool, +v: Nat, +wide: Bool) ->
  {S.choose(S.bit(negative),S.word(0n),inspect(S.within(hit,S.word(v)),wide,S.Exact{})) ==
   S.within(Bool.or(negative,hit),S.word(Bool.pick(Nat,negative,0n,
     L.stride(B.test(18n,v),B.test(17n,v),wide)))) : S.Value}:
  match negative hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      classify(B.test(18n,v),B.test(17n,v),wide)

def reached(hit: Bool, node: Nat, nodes: List<&2,List<&2,Nat>>, wide: Bool, +p: S.Policy) -> S.Value:
  S.bind(S.within(hit,S.word(node)),+v =>
    S.choose(S.binary(S.SignedLt{},p,v,S.word(0n)),S.word(0n),inspect(D.read(nodes,v,1n),wide,p)))

def select(+skip: Bool, +hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>, +wide: Bool) ->
  {S.choose(S.bit(skip),S.word(0n),reached(hit,node,nodes,wide,S.Exact{})) ==
    S.within(L.valid(skip,hit,node,nodes),S.word(L.answer(skip,node,nodes,wide))) : S.Value}:
  match skip hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      flags(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node),D.field(nodes,node,1n),wide)

def disabled(off: Bool, neg: Bool, past: Bool, +p: S.Policy) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.Or{},p,S.bit(off),S.bit(neg)),S.bit(past))

def excluded(+off: Bool, +neg: Bool, +past: Bool) ->
  {disabled(off,neg,past,S.Exact{}) == S.bit(Bool.or(Bool.or(off,neg),past)) : S.Value}:
  match off neg:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.pool_stride(nodes,symbols,pool,id,wide):
  +nodes = nodes
  +symbols = symbols
  +pool = pool
  +id = id
  +wide = wide
  +skip = L.skip(pool,id,S.rows(symbols))
  +node = D.field(symbols,id,2n)
  +hit = D.inside(symbols,id)
  +off = disabled(Cmp.is_lt(Z.compare(pool,0n)),Cmp.is_lt(Z.compare(id,0n)),
    Cmp.is_ge(Z.compare(id,S.rows(symbols))),S.Exact{})
  %Equal.sym(S.Value,off,S.bit(skip),excluded(Cmp.is_lt(Z.compare(pool,0n)),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(symbols))))) :
    {S.choose(_,S.word(0n),reached(hit,node,nodes,wide,S.Exact{})) ==
      S.within(L.valid(skip,hit,node,nodes),S.word(L.answer(skip,node,nodes,wide))) : S.Value}
  select(skip,hit,node,nodes,wide)

def condition(first: S.Value, +hit: Bool, node: Nat, nodes: List<&2,List<&2,Nat>>) -> S.Value:
  +v = S.within(hit,S.word(node))
  +p : S.Policy = S.Exact{}
  S.binary(S.Or{},p,first,S.binary(S.And{},p,S.bit(hit),
    S.binary(S.Or{},p,S.binary(S.SignedLt{},p,v,S.word(0n)),S.binary(S.Lt{},p,v,S.word(S.rows(nodes))))))

def condition_ok(+skip: Bool, +hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>) ->
  {condition(S.bit(skip),hit,node,nodes) == S.bit(L.valid(skip,hit,node,nodes)) : S.Value}:
  match skip hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      Q.disjunction(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node))

def domain(+off: Bool, +neg: Bool, +past: Bool, +hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>) ->
  {condition(disabled(off,neg,past,S.Exact{}),hit,node,nodes) ==
    S.bit(L.valid(Bool.or(Bool.or(off,neg),past),hit,node,nodes)) : S.Value}:
  +skip = Bool.or(Bool.or(off,neg),past)
  %Equal.sym(S.Value,disabled(off,neg,past,S.Exact{}),S.bit(skip),excluded(off,neg,past)) :
    {condition(_,hit,node,nodes) == S.bit(L.valid(skip,hit,node,nodes)) : S.Value}
  condition_ok(skip,hit,node,nodes)

def Safety.total(nodes,symbols,pool,id,wide,ok):
  +nodes = nodes
  +symbols = symbols
  +pool = pool
  +id = id
  +wide = wide
  +off = Cmp.is_lt(Z.compare(pool,0n))
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,S.rows(symbols)))
  +skip = L.skip(pool,id,S.rows(symbols))
  +hit = D.inside(symbols,id)
  +node = D.field(symbols,id,2n)
  +answer = L.answer(skip,node,nodes,wide)
  (S.Word{answer},D.defined(Model.run(nodes,symbols,pool,id,wide),L.valid(skip,hit,node,nodes),answer,
    condition(disabled(off,neg,past,S.Exact{}),hit,node,nodes),L.pool_stride(nodes,symbols,pool,id,wide),
    domain(off,neg,past,hit,node,nodes),ok))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (Nil{} <> Nil{}, (0n, (0n, (False{}, {==})))))
