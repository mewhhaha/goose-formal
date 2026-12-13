import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Lookup.bend as D
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Target.bend as Target

# The compiler branches to the next load on a nonnegative ID and
# returns the void sentinel on the other path.
def branch(+sign: Cmp, +path: S.Value, +body: S.Value, ok: {path == body : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),path,S.word(0n)) ==
   S.choose(S.bit(Cmp.is_lt(sign)),S.word(0n),body) : S.Value}:
  match sign:
    case LT{}:
      {==}
    case EQ{}:
      ok
    case GT{}:
      ok

def next(+symbol: Nat, +symbols: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>) -> S.Value:
  +i = L.index(symbol)
  +id = D.field(symbols,i,1n)
  S.choose(S.bit(Cmp.is_ge(Z.compare32(symbol,0n))),
    Q.load(1n,Nat.cmp(i,S.rows(symbols)),
      Q.load(1n,Nat.cmp(id,S.rows(types)),S.word(D.field(types,id,1n)))),S.word(0n))

def body(hit: Bool, symbol: Nat, symbols: List<&2,List<&2,Nat>>,
         types: List<&2,List<&2,Nat>>, p: S.Policy) -> S.Value:
  S.bind(S.within(hit,S.word(symbol)), +v =>
    S.choose(S.binary(S.SignedLt32{},p,v,S.word(0n)),S.word(0n),
      D.read(types,D.read(symbols,S.widen32(v),1n),1n)))

def chain(+order: Cmp, +symbol: Nat, +symbols: List<&2,List<&2,Nat>>,
          +types: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {Q.load(1n,order,next(symbol,symbols,types)) ==
   body(Cmp.is_lt(order),symbol,symbols,types,p) : S.Value}:
  match order:
    case EQ{}:
      {==}
    case GT{}:
      {==}
    case LT{}:
      +i = L.index(symbol)
      +id = D.field(symbols,i,1n)
      +first = Nat.cmp(i,S.rows(symbols))
      branch(Z.compare32(symbol,0n),Q.load(1n,first,
        Q.load(1n,Nat.cmp(id,S.rows(types)),S.word(D.field(types,id,1n)))),
        D.read(types,S.within(Cmp.is_lt(first),S.word(id)),1n),
        D.twice(first,1n,types,id,1n))

def Target.execution(nodes,types,symbols,id,p,ns,nh,ts,th,ss,sh,m):
  +nodes = nodes
  +types = types
  +symbols = symbols
  +id = id
  +order = Nat.cmp(id,S.rows(nodes))
  +symbol = D.field(nodes,id,11n)
  +policy : S.Policy = S.Modulo{m}
  branch(Z.compare(id,0n),Q.load(1n,order,next(symbol,symbols,types)),
    body(Cmp.is_lt(order),symbol,symbols,types,policy),
    chain(order,symbol,symbols,types,policy))
