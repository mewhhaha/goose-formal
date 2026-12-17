import Base
import ./Model.bend as Model
import ./ParserBounds.bend as P
import ./Semantics.bend as S
import ./TokenWindow.bend as X

def inline_name() -> List<&2,Nat>:
  [105n,110n,108n,105n,110n,101n]

def checkfree() -> List<&2,Nat>:
  [99n,104n,101n,99n,107n,102n,114n,101n,101n]

def trusted() -> List<&2,Nat>:
  [116n,114n,117n,115n,116n,101n,100n]

def deprecated() -> List<&2,Nat>:
  [100n,101n,112n,114n,101n,99n,97n,116n,101n,100n]

def coro() -> List<&2,Nat>:
  [99n,111n,114n,111n]

def either(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def equal(value: S.Value, kind: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},value,S.word(kind))

def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  P.both(equal(S.choose(S.bit(half),S.word(40n),S.word(kind)),1n),value)

# fn, recursive, threadfn, simd, extern and export each admit trusted.
def immediate(+v: S.Value) -> S.Value:
  either(either(either(either(either(equal(v,61n),equal(v,65n)),equal(v,62n)),equal(v,64n)),equal(v,68n)),equal(v,63n))

def names(a: S.Value, b: S.Value, c: S.Value, d: S.Value, e: S.Value) -> S.Value:
  either(either(either(either(a,b),c),d),e)

# Other identifiers require one of the five exact spellings.
def dispatch(+next: S.Value, text: S.Value) -> S.Value:
  S.seq(next,S.choose(immediate(next),S.bit(True{}),P.both(equal(next,1n),text)))

def follows(result: S.Value) -> S.Value:
  result

def test(left: S.Value, right: S.Value) -> S.Value:
  S.choose(S.invert(left),S.bit(False{}),right)

def alternatives(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  names(P.query(p,data,rows,id,inline_name()),P.query(p,data,rows,id,checkfree()),P.query(p,data,rows,id,trusted()),
    P.query(p,data,rows,id,deprecated()),P.query(p,data,rows,id,coro()))

def expression(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  test(check(kind,half,X.same(data,rows,id,trusted())),
    dispatch(P.look(p,id,end,kinds,1n),alternatives(p,data,rows,id)))

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +end: Nat
  for +kinds: List<&2,List<&2,Nat>>
  for +kind: Nat
  for +half: Bool
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(expression(S.Exact{},data,rows,id,end,kinds,kind,half)) : Maybe<&2,Bool>}
