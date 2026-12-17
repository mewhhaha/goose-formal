import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Refine.bend as R
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./Query.bend as Q

def test(+v: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  +k = S.widen32(S.member(v,2n))
  flags = S.binary(S.BitAnd{64n},p,S.member(v,1n),S.power(36n))
  a = S.binary(S.Ne{},p,flags,S.word(0n))
  b = S.binary(S.Eq{},p,k,S.word(33n))
  c = S.binary(S.Eq{},p,k,S.word(34n))
  d = S.binary(S.Eq{},p,k,S.word(35n))
  S.binary(S.Or{},p,S.binary(S.Or{},p,S.binary(S.Or{},p,a,b),c),d)

def load(+v: S.Value) -> S.Value:
  S.seq(v,S.choose(test(v),S.bit(True{}),S.bit(False{})))

def identity(+b: Bool) -> {S.choose(S.bit(b),S.bit(True{}),S.bit(False{})) == S.bit(b) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def child(+inside: Bool, +row: List<&2,Nat>) ->
  {load(S.within(inside,S.Good{S.Row{row}})) == S.within(inside,S.bit(Q.matches(L.stop(row)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +q = L.stop(row)
      %Equal.sym(S.Value,Q.source(q,True{},S.Exact{}),S.bit(Q.matches(q)),Q.present(q)) :
        {S.choose(_,S.bit(True{}),S.bit(False{})) == S.bit(Q.matches(q)) : S.Value}
      identity(Q.matches(q))

def guard(block: Bool, valid: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(block),S.bit(valid))

def decide(+hit: Bool, +block: Bool, +valid: Bool, +tail: S.Value) ->
  {S.choose(S.bit(hit),S.bit(True{}),S.choose(guard(block,valid),tail,S.bit(False{}))) ==
   L.branch(hit,block,valid,tail) : S.Value}:
  match hit block valid:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def visit(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  block = S.binary(S.Eq{},p,S.widen32(S.member(v,2n)),S.word(11n))
  valid = S.binary(S.SignedGe32{},p,S.member(v,5n),S.word(0n))
  read = S.apply(~S.index,S.table(xs),S.widen32(S.member(v,5n)))
  S.seq(v,S.choose(test(v),S.bit(True{}),S.choose(S.binary(S.And{},p,block,valid),load(read),S.bit(False{}))))

def read(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {visit(xs,S.Good{S.Row{row}}) == L.visit(xs,row) : S.Value}:
  +q = L.stop(row)
  +j = L.last(row)
  +i = B.extend(31n,32n,j)
  +block = Nat.is_eq(L.kind(row),11n)
  +valid = Cmp.is_ge(Z.compare32(j,0n))
  +tail = L.child(xs,i)
  +raw = load(S.within(Nat.is_lt(i,S.rows(xs)),S.Good{S.Row{S.row_at(xs,i)}}))
  %Equal.sym(S.Value,Q.source(q,True{},S.Exact{}),S.bit(Q.matches(q)),Q.present(q)) :
    {S.choose(_,S.bit(True{}),S.choose(guard(block,valid),raw,S.bit(False{}))) == L.visit(xs,row) : S.Value}
  %Equal.sym(S.Value,raw,tail,child(Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i))) :
    {S.choose(S.bit(Q.matches(q)),S.bit(True{}),S.choose(guard(block,valid),_,S.bit(False{}))) == L.visit(xs,row) : S.Value}
  decide(Q.matches(q),block,valid,tail)

def start(+negative: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {S.choose(S.bit(negative),S.bit(False{}),visit(xs,S.within(inside,S.Good{S.Row{row}}))) ==
   Bool.pick(S.Value,negative,S.bit(False{}),S.within(inside,L.visit(xs,row))) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: read(xs,row)

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,i),S.Modulo{0n}) == L.result(xs,i) : S.Value}:
  start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),xs,S.row_at(xs,i))

def L.cold(xs,i):
  +xs = xs
  +i = i
  %start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),xs,S.row_at(xs,i)) :
    {Model.run(xs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def gate(negative: Bool, +inside: Bool, kind: Nat, +last: Nat, count: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  +raw = S.within(inside,S.word(last))
  tag = S.widen32(S.within(inside,S.word(kind)))
  other = S.binary(S.Ne{},p,tag,S.word(11n))
  invalid = S.binary(S.SignedLt32{},p,raw,S.word(0n))
  available = S.binary(S.Lt{},p,S.widen32(raw),S.word(count))
  S.binary(S.Or{},p,S.bit(negative),S.binary(S.And{},p,S.bit(inside),
    S.binary(S.Or{},p,other,S.binary(S.Or{},p,invalid,available))))

def permitted(+hit: Bool, +block: Bool, +sign: Cmp, +inside: Bool, +cold: Bool,
      ok: T.Active(S.binary(S.Or{},S.Exact{},S.bit(Bool.not(block)),
                   S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(sign)),S.bit(inside))))) ->
  R.HasAnswer(S.predicate(L.branch(hit,block,Cmp.is_ge(sign),S.within(inside,S.bit(cold))))):
  match hit block sign inside:
    case True{} _ _ _: Unit{}
    case False{} False{} _ _: Unit{}
    case False{} True{} LT{} _: Unit{}
    case False{} True{} EQ{} True{}: Unit{}
    case False{} True{} GT{} True{}: Unit{}
    case False{} True{} EQ{} False{}: match ok:
    case False{} True{} GT{} False{}: match ok:

def safe(+neg: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
         ok: T.Active(gate(neg,inside,S.cell(row,2n),L.last(row),S.rows(xs)))) ->
  R.HasAnswer(S.predicate(Bool.pick(S.Value,neg,S.bit(False{}),S.within(inside,L.visit(xs,row))))):
  match neg inside:
    case True{} _: Unit{}
    case False{} False{}: match ok:
    case False{} True{}:
      +j = L.last(row)
      +at = B.extend(31n,32n,j)
      permitted(Q.matches(L.stop(row)),Nat.is_eq(L.kind(row),11n),Z.compare32(j,0n),Nat.is_lt(at,S.rows(xs)),
        Q.matches(L.stop(S.row_at(xs,at))),ok)

def Safety.total(xs,i,ok):
  +xs = xs
  +i = i
  R.bit_result(Model.run(xs,i),
    %Equal.sym(Maybe<&2,Bool>,Model.run(xs,i),S.predicate(L.result(xs,i)),L.cold(xs,i)) : R.HasAnswer(_)
    safe(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),xs,S.row_at(xs,i),
      T.yes(G.eval(E.entry(),C.inputs(xs,i),S.Exact{}),ok)))

def Safety.satisfiable():
  ([[0n,0n,11n,0n,0n,1n],[0n,0n,33n]],0n,{==})
