import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./NodeWalk.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def goal(+sign: Cmp, inside: Bool, +hit: Bool, follow: Bool, sym: Nat, v: S.Value) -> S.Value:
  +no : S.Atom = S.Limit{True{},1n}
  +end = Bool.pick(S.Atom,Cmp.is_lt(sign),no,Bool.pick(S.Atom,hit,S.Word{sym},no))
  P.pick(Cmp.is_lt(sign),inside,Bool.and(Bool.not(hit),follow),S.Good{end},v)

def symbol(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,11n))

def any(+a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(a,b),c),d)

def gate(+tag: Nat) -> Bool:
  any(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),Nat.is_eq(tag,23n),Nat.is_eq(tag,18n))

def joined(a: Bool, b: Bool, c: Bool, d: Bool) -> S.Value:
  P.disj(P.disj(P.disj(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d))

def split(hit: Bool, a: Bool, b: Bool, c: Bool, d: Bool, +sym: Nat, +again: S.Value) ->
  {S.choose(S.choose(S.bit(hit),S.bit(True{}),S.invert(joined(a,b,c,d))),
    S.choose(S.bit(hit),S.word(sym),S.boundary(True{},1n)),again) ==
   goal(EQ{},True{},hit,any(a,b,c,d),sym,again) : S.Value}:
  match hit a b c d:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

def stop(+v: S.Value) -> S.Value:
  S.choose(P.is_tag(v,17n),S.bit(True{}),S.invert(
    P.disj(P.disj(P.disj(P.is_tag(v,21n),P.is_tag(v,22n)),P.is_tag(v,23n)),P.is_tag(v,18n))))

def answer(+v: S.Value) -> S.Value:
  S.choose(P.is_tag(v,17n),S.widen32(S.member(v,11n)),S.boundary(True{},1n))

def branch(+row: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.bind(row,+x => stop(x)),S.bind(row,+x => answer(x)),S.bind(S.bind(row,+x => P.load(x)),f))

def compare(sign: Cmp, inside: Bool, +r: List<&2,Nat>, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),branch(S.within(inside,S.Good{S.Row{r}}),f),S.boundary(True{},1n)) ==
   goal(sign,inside,Nat.is_eq(P.tag(r),17n),gate(P.tag(r)),symbol(r),
     f(S.word(S.link(True{},S.cell(r,7n))))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +k = P.tag(r)
      split(Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),
        symbol(r),f(S.word(S.link(True{},S.cell(r,7n)))))
    case GT{} True{}:
      +k = P.tag(r)
      split(Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),
        symbol(r),f(S.word(S.link(True{},S.cell(r,7n)))))

def step(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {P.state(1n+n,xs,a,i) == P.decision(xs,i,P.state(n,xs,a,P.next(xs,i))) : S.Value}:
  compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),
    +v => Model.walk(n,S.put(4n,S.table(xs),S.blank()),S.word(a),v))

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {Model.run(xs,a) == G.eval(T.tree(),T.inputs(xs,a),S.Exact{}) : S.Value}:
  P.translation(xs,a)

def Laws.resolves(xs,i,ok):
  P.resolves(~step,xs,i,ok)

def Laws.necessary(xs,i,ok):
  P.necessary(~step,xs,i,ok)

def Laws.cutoff(n,xs,i):
  P.cutoff(~step,n,xs,i)

def Safety.total(xs,a,ok):
  +xs = xs
  +a = a
  P.total(xs,a,Laws.resolves(xs,a,ok))

# A member followed by a name whose unused link points back to itself.
def Safety.satisfiable():
  ([[0n,0n,21n,0n,0n,0n,0n,1n],[0n,0n,17n,0n,0n,0n,0n,1n,0n,0n,0n,42n]],0n,{==})

# Whether this projection reads the symbol after the node kind.
def symbol_column() -> Bool:
  True{}
