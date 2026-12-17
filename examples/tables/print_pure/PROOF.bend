import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A
import ./Query.bend as Q
import ./Safety.bend as Safety

def eq(v: S.Value, k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def either(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def tags(+v: S.Value) -> S.Value:
  either(either(eq(v,3n),eq(v,4n)),eq(v,2n))

def tags_ok(+k: Nat) -> {tags(S.word(k)) == S.bit(L.scalar(k)) : S.Value}:
  Q.present(Q.Either{Q.Either{Q.EqualTo{k,3n},Q.EqualTo{k,4n}},Q.EqualTo{k,2n}})

def small(+active: Bool, +o: Cmp, +k: Nat, ok: A.Covered(active,o)) ->
  {S.choose(S.bit(active),S.bind(S.within(Cmp.is_lt(o),S.word(k)),tags),S.bit(False{})) ==
    S.bit(Bool.and(active,L.scalar(k))) : S.Value}:
  match active o:
    case False{} _: {==}
    case True{} LT{}: tags_ok(k)
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:

def test(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  a = S.binary(S.SignedGe{},p,v,S.word(0n))
  b = S.binary(S.SignedLt{},p,v,S.word(S.rows(xs)))
  k = S.apply(~S.column,S.table(xs),S.apply(~S.pair,v,S.word(0n)))
  S.choose(S.binary(S.And{},p,a,b),S.bind(k,tags),S.bit(False{}))

def child(+xs: List<&2,List<&2,Nat>>, +j: Nat) ->
  {test(xs,S.word(j)) == S.bit(L.element(xs,j)) : S.Value}:
  +n = S.rows(xs)
  +k = L.kind(xs,j)
  +lo = Z.compare(j,0n)
  +hi = Z.compare(j,n)
  %Equal.sym(S.Value,A.positive(lo,hi),S.bit(A.inside(j,n)),Q.conjunction(Cmp.is_ge(lo),Cmp.is_lt(hi))) :
    {S.choose(_,S.bind(S.within(Nat.is_lt(j,n),S.word(k)),tags),S.bit(False{})) ==
      S.bit(L.element(xs,j)) : S.Value}
  small(A.inside(j,n),Nat.cmp(j,n),k,A.covered(j,n))

def decide(+a: Bool, +b: Bool, +c: Bool) ->
  {S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(c),S.bit(False{}))) ==
    S.bit(Bool.or(a,Bool.and(b,c))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def inspect(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +k = S.member(v,0n)
  S.choose(tags(k),S.bit(True{}),
    S.choose(either(eq(k,6n),eq(k,5n)),S.bind(S.member(v,1n),+j => test(xs,j)),S.bit(False{})))

def row(+xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) ->
  {inspect(xs,S.Good{S.Row{r}}) == S.bit(Bool.or(L.scalar(S.cell(r,0n)),
    Bool.and(L.sequence(S.cell(r,0n)),L.element(xs,S.cell(r,1n))))) : S.Value}:
  +k = S.cell(r,0n)
  +j = S.cell(r,1n)
  +seq = either(eq(S.word(k),6n),eq(S.word(k),5n))
  +answer = S.bit(Bool.or(L.scalar(k),Bool.and(L.sequence(k),L.element(xs,j))))
  %Equal.sym(S.Value,tags(S.word(k)),S.bit(L.scalar(k)),tags_ok(k)) :
    {S.choose(_,S.bit(True{}),S.choose(seq,test(xs,S.word(j)),S.bit(False{}))) == answer : S.Value}
  %Equal.sym(S.Value,seq,S.bit(L.sequence(k)),Q.disjunction(Nat.is_eq(k,6n),Nat.is_eq(k,5n))) :
    {S.choose(S.bit(L.scalar(k)),S.bit(True{}),S.choose(_,test(xs,S.word(j)),S.bit(False{}))) == answer : S.Value}
  %Equal.sym(S.Value,test(xs,S.word(j)),S.bit(L.element(xs,j)),child(xs,j)) :
    {S.choose(S.bit(L.scalar(k)),S.bit(True{}),S.choose(S.bit(L.sequence(k)),_,S.bit(False{}))) == answer : S.Value}
  decide(L.scalar(k),L.sequence(k),L.element(xs,j))

def entered(+active: Bool, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>, ok: A.Covered(active,o)) ->
  {S.choose(S.bit(active),S.bind(S.within(Cmp.is_lt(o),S.Good{S.Row{r}}),+v => inspect(xs,v)),S.bit(False{})) ==
    S.bit(Bool.and(active,Bool.or(L.scalar(S.cell(r,0n)),
      Bool.and(L.sequence(S.cell(r,0n)),L.element(xs,S.cell(r,1n)))))) : S.Value}:
  match active o:
    case False{} _: {==}
    case True{} LT{}: row(xs,r)
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:

def follow(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  a = S.binary(S.SignedLt{},p,v,S.word(0n))
  b = S.binary(S.SignedGe{},p,v,S.word(S.rows(xs)))
  r = S.apply(~S.index,S.table(xs),v)
  S.seq(v,S.choose(either(a,b),S.bit(False{}),S.bind(r,+r => inspect(xs,r))))

def accept(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {follow(xs,S.word(i)) == S.bit(L.accept(xs,i)) : S.Value}:
  +n = S.rows(xs)
  +r = S.row_at(xs,i)
  +tail = S.bind(S.within(Nat.is_lt(i,n),S.Good{S.Row{r}}),+v => inspect(xs,v))
  Equal.trans(S.Value,follow(xs,S.word(i)),S.choose(S.bit(A.inside(i,n)),tail,S.bit(False{})),S.bit(L.accept(xs,i)),
    A.reject(Z.compare(i,0n),Z.compare(i,n),tail,S.bit(False{})),
    entered(A.inside(i,n),Nat.cmp(i,n),xs,r,A.covered(i,n)))

def unwrap(active: S.Value, +inside: Bool, k: Nat, yes: S.Value, no: S.Value) -> S.Value:
  same = eq(S.within(inside,S.word(k)),7n)
  S.choose(S.binary(S.And{},S.Exact{},active,same),S.within(inside,yes),no)

def dispatch(+hit: Bool, +yes: S.Value, +no: S.Value, -f: @+v:S.Value -> S.Value) ->
  {f(S.choose(S.bit(hit),yes,no)) == Bool.pick(S.Value,hit,f(yes),f(no)) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def route(+active: Bool, +o: Cmp, +k: Nat, +yes: S.Value, +no: S.Value, -f: @+v:S.Value -> S.Value,
          ok: A.Covered(active,o)) ->
  {f(unwrap(S.bit(active),Cmp.is_lt(o),k,yes,no)) ==
    Bool.pick(S.Value,Bool.and(active,Nat.is_eq(k,7n)),f(yes),f(no)) : S.Value}:
  match active o:
    case False{} _: {==}
    case True{} LT{}: dispatch(Nat.is_eq(k,7n),yes,no,f)
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:

def bit_pick(+hit: Bool, +a: Bool, +b: Bool) ->
  {Bool.pick(S.Value,hit,S.bit(a),S.bit(b)) == S.bit(Bool.pick(Bool,hit,a,b)) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def start(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(xs)
  gate = A.positive(Z.compare(i,0n),Z.compare(i,n))
  follow(xs,unwrap(gate,Nat.is_lt(i,n),L.kind(xs,i),S.word(L.child(xs,i)),S.word(i)))

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {start(xs,i) == S.bit(L.result(xs,i)) : S.Value}:
  +n = S.rows(xs)
  +k = L.kind(xs,i)
  +j = L.child(xs,i)
  +lo = Z.compare(i,0n)
  +hi = Z.compare(i,n)
  +hit = Bool.and(A.inside(i,n),Nat.is_eq(k,7n))
  %Equal.sym(S.Value,A.positive(lo,hi),S.bit(A.inside(i,n)),Q.conjunction(Cmp.is_ge(lo),Cmp.is_lt(hi))) :
    {follow(xs,unwrap(_,Nat.is_lt(i,n),k,S.word(j),S.word(i))) == S.bit(L.result(xs,i)) : S.Value}
  %Equal.sym(S.Value,follow(xs,unwrap(S.bit(A.inside(i,n)),Nat.is_lt(i,n),k,S.word(j),S.word(i))),
    Bool.pick(S.Value,hit,follow(xs,S.word(j)),follow(xs,S.word(i))),
    route(A.inside(i,n),Nat.cmp(i,n),k,S.word(j),S.word(i),(+v => follow(xs,v)),A.covered(i,n))) :
    {_ == S.bit(L.result(xs,i)) : S.Value}
  %Equal.sym(S.Value,follow(xs,S.word(j)),S.bit(L.accept(xs,j)),accept(xs,j)) :
    {Bool.pick(S.Value,hit,_,follow(xs,S.word(i))) == S.bit(L.result(xs,i)) : S.Value}
  %Equal.sym(S.Value,follow(xs,S.word(i)),S.bit(L.accept(xs,i)),accept(xs,i)) :
    {Bool.pick(S.Value,hit,S.bit(L.accept(xs,j)),_) == S.bit(L.result(xs,i)) : S.Value}
  bit_pick(hit,L.accept(xs,j),L.accept(xs,i))

def L.pure(xs,i):
  %Equal.sym(S.Value,start(xs,i),S.bit(L.result(xs,i)),source(xs,i)) : {S.predicate(_) == Some{L.result(xs,i)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,i):
  (L.result(xs,i),L.pure(xs,i))
