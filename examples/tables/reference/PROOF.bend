import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./NodeWalk.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def any(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.or(Bool.or(a,b),c)

def goal(+sign: Cmp, inside: Bool, +x: Bool, +y: Bool, follow: Bool, v: S.Value) -> S.Value:
  end = Bool.pick(Nat,Cmp.is_lt(sign),0n,Bool.pick(Nat,Bool.or(x,y),1n,0n))
  active = Bool.and(Bool.and(Bool.not(x),Bool.not(y)),follow)
  P.pick(Cmp.is_lt(sign),inside,active,S.word(end),v)

def split(+x: Bool, +y: Bool, a: Bool, b: Bool, c: Bool, +again: S.Value) ->
  {S.choose(S.choose(P.disj(S.bit(x),S.bit(y)),S.bit(True{}),
      S.invert(P.disj(P.disj(S.bit(a),S.bit(b)),S.bit(c)))),
    S.choose(P.disj(S.bit(x),S.bit(y)),S.word(1n),S.word(0n)),again) ==
   goal(EQ{},True{},x,y,any(a,b,c),again) : S.Value}:
  match x y a b c:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

def hit(+v: S.Value) -> S.Value:
  P.disj(P.is_tag(v,22n),P.is_tag(v,23n))

def stop(+v: S.Value) -> S.Value:
  S.choose(hit(v),S.bit(True{}),
    S.invert(P.disj(P.disj(P.is_tag(v,21n),P.is_tag(v,18n)),P.is_tag(v,45n))))

def branch(+row: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.bind(row,+x => stop(x)),
    S.bind(row,+x => S.choose(hit(x),S.word(1n),S.word(0n))),
    S.bind(S.bind(row,+x => P.load(x)),f))

def compare(sign: Cmp, inside: Bool, +r: List<&2,Nat>, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),branch(S.within(inside,S.Good{S.Row{r}}),f),S.word(0n)) ==
   goal(sign,inside,Nat.is_eq(P.tag(r),22n),Nat.is_eq(P.tag(r),23n),
     any(Nat.is_eq(P.tag(r),21n),Nat.is_eq(P.tag(r),18n),Nat.is_eq(P.tag(r),45n)),
     f(S.word(S.link(True{},S.cell(r,7n))))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +k = P.tag(r)
      split(Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,21n),Nat.is_eq(k,18n),Nat.is_eq(k,45n),
        f(S.word(S.link(True{},S.cell(r,7n)))))
    case GT{} True{}:
      +k = P.tag(r)
      split(Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,21n),Nat.is_eq(k,18n),Nat.is_eq(k,45n),
        f(S.word(S.link(True{},S.cell(r,7n)))))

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

def Safety.satisfiable():
  ([[0n,0n,45n,0n,0n,0n,0n,1n],[0n,0n,22n,0n,0n,0n,0n,1n]],0n,{==})

# Whether this projection reads the symbol after the node kind.
def symbol_column() -> Bool:
  False{}
