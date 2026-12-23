import Base
import ./Semantics.bend as S

# The search of a linear table by a function that borrows both tables.
# The slots are field 6 of its record and the rows are field 8.
def root(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(6n,S.table(xs),S.put(8n,S.table(ys),S.blank()))

def get(p: S.Value, field: Nat, v: S.Value) -> S.Value:
  S.apply(~S.column,S.member(p,field),S.apply(~S.pair,v,S.word(0n)))

def with_index(p: S.Value, id: S.Value, entry: S.Value, +policy: S.Policy, index: S.Value) -> S.Value:
  S.binary(S.Or{},policy,S.binary(S.Eq{},policy,entry,S.word(0n)),
    S.binary(S.Eq{},policy,S.widen32(get(p,8n,index)),id))

def lookup(p: S.Value, id: S.Value, +entry: S.Value, +policy: S.Policy) -> S.Value:
  with_index(p,id,entry,policy,S.widen32(S.calculate_at(31n,S.Minus{},False{},policy,entry,S.word(1n))))

def guard(+p: S.Value, id: S.Value, cursor: S.Value, policy: S.Policy) -> S.Value:
  S.bind(get(p,6n,cursor), +entry => lookup(p,id,entry,policy))

def step(m: S.Value, cursor: S.Value, +policy: S.Policy) -> S.Value:
  S.binary(S.BitAnd{64n},policy,S.calculate(S.Plus{},False{},policy,cursor,S.word(1n)),m)

def round(p: S.Value, id: S.Value, m: S.Value, +v: S.Value, +policy: S.Policy, rest: S.Value) -> S.Value:
  S.choose(guard(p,id,v,policy),v,S.seq(step(m,v,policy),rest))

def walk(n: Nat, +p: S.Value, +id: S.Value, +m: S.Value, +v: S.Value, +policy: S.Policy) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+t:
      round(p,id,m,v,policy,walk(t,p,id,m,step(m,v,policy),policy))

def mask(n: Nat, policy: S.Policy) -> S.Value:
  S.calculate(S.Minus{},False{},policy,S.word(n),S.word(1n))

# The multiplicative hash of a key, masked to the capacity.
def bucket(+id: Nat, +m: S.Value) -> S.Value:
  +v : S.Value = S.binary(S.Multiply{64n},S.Exact{},S.word(id),S.magnitude([21n,120n,41n,122n,23n,55n,94n,27n,30n,1n]))
  S.seq(S.word(id),S.seq(m,S.seq(v,S.binary(S.BitAnd{64n},S.Exact{},S.binary(S.BitXor{64n},S.Exact{},v,S.apply(~S.shr,v,S.word(32n))),m))))

def start(n: Nat, p: S.Value, +id: Nat, +m: S.Value, policy: S.Policy) -> S.Value:
  S.seq(m,S.bind(bucket(id,m),+v => walk(n,p,S.word(id),m,v,policy)))
