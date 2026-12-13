import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Lookup.bend as D
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety

def tail(+missing: Bool, +found: Bool, +id: Nat, +types: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(missing),S.word(0n),D.read(types,S.within(found,S.word(id)),1n)) ==
   S.within(Bool.or(missing,Bool.and(found,D.inside(types,id))),
     S.word(Bool.pick(Nat,missing,0n,D.field(types,id,1n)))) : S.Value}:
  match missing found:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}

def chain(+negative: Bool, +exists: Bool, +symbol: Nat,
          +symbols: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(negative),S.word(0n),
    S.bind(S.within(exists,S.word(symbol)), +v =>
      S.choose(S.binary(S.SignedLt32{},S.Exact{},v,S.word(0n)),S.word(0n),
        D.read(types,D.read(symbols,S.widen32(v),1n),1n)))) ==
   S.within(L.valid(negative,exists,symbol,symbols,types),
     S.word(L.answer(negative,symbol,symbols,types))) : S.Value}:
  match negative exists:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      +i = L.index(symbol)
      tail(Cmp.is_lt(Z.compare32(symbol,0n)),D.inside(symbols,i),D.field(symbols,i,1n),types)

def L.result_type(nodes,types,symbols,id):
  +nodes = nodes
  +id = id
  chain(Cmp.is_lt(Z.compare(id,0n)),D.inside(nodes,id),D.field(nodes,id,11n),symbols,types)

def guard(negative: Bool, +exists: Bool, symbol: Nat, +symbols: List<&2,List<&2,Nat>>,
          types: List<&2,List<&2,Nat>>) -> S.Value:
  +v = S.within(exists,S.word(symbol))
  +i = S.widen32(v)
  +p : S.Policy = S.Exact{}
  S.choose(S.bit(negative),S.bit(True{}),
    S.choose(S.bit(exists),
      S.binary(S.Or{},p,S.binary(S.SignedLt32{},p,v,S.word(0n)),
        S.binary(S.And{},p,S.binary(S.Lt{},p,i,S.word(S.rows(symbols))),
          S.binary(S.Lt{},p,D.read(symbols,i,1n),S.word(S.rows(types))))),S.bit(False{})))

def last_guard(+missing: Bool, +found: Bool, +id: Nat, +n: Nat) ->
  {S.choose(S.bit(missing),S.bit(True{}),
    S.choose(S.bit(found),S.binary(S.Lt{},S.Exact{},S.within(found,S.word(id)),S.word(n)),S.bit(False{}))) ==
   S.bit(Bool.or(missing,Bool.and(found,Nat.is_lt(id,n)))) : S.Value}:
  match missing found:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}

def domain(+neg: Bool, +hit: Bool, +symbol: Nat,
           +symbols: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>) ->
  {guard(neg,hit,symbol,symbols,types) == S.bit(L.valid(neg,hit,symbol,symbols,types)) : S.Value}:
  match neg hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      +i = L.index(symbol)
      last_guard(Cmp.is_lt(Z.compare32(symbol,0n)),D.inside(symbols,i),D.field(symbols,i,1n),S.rows(types))

def Safety.total(nodes,types,symbols,id,ok):
  +nodes = nodes
  +types = types
  +symbols = symbols
  +id = id
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +hit = D.inside(nodes,id)
  +symbol = D.field(nodes,id,11n)
  +answer = L.answer(neg,symbol,symbols,types)
  (S.Word{answer},D.defined(Model.run(nodes,types,symbols,id),L.valid(neg,hit,symbol,symbols,types),
    answer,guard(neg,hit,symbol,symbols,types),L.result_type(nodes,types,symbols,id),
    domain(neg,hit,symbol,symbols,types),ok))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (Nil{} <> Nil{}, (Nil{} <> Nil{}, (0n, {==}))))
