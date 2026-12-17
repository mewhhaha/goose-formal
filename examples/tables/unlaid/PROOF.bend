import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Query.bend as Q
import ./Refine.bend as R
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A
import ./Token.bend as T

def both(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def either(a: S.Value, b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def eq(v: S.Value, k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def ge(v: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},v,S.word(0n))

def named(+v: S.Value) -> S.Value:
  either(eq(v,8n),eq(v,9n))

def named_ok(+k: Nat) -> {named(S.word(k)) == S.bit(L.named(k)) : S.Value}:
  Q.disjunction(Nat.is_eq(k,8n),Nat.is_eq(k,9n))

def link(+v: S.Value) -> S.Value:
  either(either(eq(v,7n),eq(v,6n)),eq(v,5n))

def link_ok(+k: Nat) -> {link(S.word(k)) == S.bit(L.link(k)) : S.Value}:
  Q.present(Q.Either{Q.Either{Q.EqualTo{k,7n},Q.EqualTo{k,6n}},Q.EqualTo{k,5n}})

def pending(v: S.Value, size: S.Value) -> S.Value:
  both(eq(v,5n),S.binary(S.SignedLt{},S.Exact{},size,S.word(0n)))

def pending_ok(+k: Nat, +s: Nat) -> {pending(S.word(k),S.word(s)) == S.bit(L.pending(k,s)) : S.Value}:
  Q.conjunction(Nat.is_eq(k,5n),Cmp.is_lt(Z.compare(s,0n)))

def flag(v: S.Value) -> S.Value:
  eq(S.binary(S.BitAnd{64n},S.Exact{},v,S.word(256n)),0n)

def third(v: S.Value) -> S.Value:
  S.binary(S.SignedLt32{},S.Exact{},v,S.word(0n))

def signal(head: S.Value, flags: S.Value, last: S.Value) -> S.Value:
  both(both(head,flag(flags)),third(last))

def combine(+a: Bool, +b: Bool) ->
  {both(S.bit(a),S.bit(b)) == S.choose(S.bit(Bool.and(a,b)),S.bit(True{}),S.bit(False{})) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def direct(+active: Bool, +inside: Bool, +flags: Nat, +last: Nat) ->
  {signal(S.bit(active),S.within(inside,S.word(flags)),S.within(inside,S.word(last))) ==
    L.decision(active,inside,L.clear(flags),L.before(last),S.bit(False{})) : S.Value}:
  match active inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: combine(L.clear(flags),L.before(last))

def cell(xs: List<&2,List<&2,Nat>>, d: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,d,S.word(k)))

def node(+xs: List<&2,List<&2,Nat>>, +d: S.Value) -> S.Value:
  signal(ge(d),cell(xs,d,1n),cell(xs,d,9n))

def node_ok(+xs: List<&2,List<&2,Nat>>, +d: Nat) ->
  {node(xs,S.word(d)) == L.node(xs,d,S.bit(False{})) : S.Value}:
  +r = S.row_at(xs,d)
  direct(Cmp.is_ge(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),S.cell(r,1n),S.cell(r,9n))

def branch(+a: Bool, +b: Bool, +tail: S.Value) ->
  {S.choose(both(S.bit(a),S.bit(b)),S.bit(True{}),tail) ==
    S.choose(S.bit(Bool.and(a,b)),S.bit(True{}),tail) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: {==}

def indirect(+tag: Bool, +active: Bool, +inside: Bool, +flags: Nat, +last: Nat, +tail: S.Value) ->
  {S.choose(signal(both(S.bit(tag),S.bit(active)),S.within(inside,S.word(flags)),S.within(inside,S.word(last))),
    S.bit(True{}),tail) ==
    S.choose(S.bit(tag),L.decision(active,inside,L.clear(flags),L.before(last),tail),tail) : S.Value}:
  match tag active inside:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: branch(L.clear(flags),L.before(last),tail)

def decide(+xs: List<&2,List<&2,Nat>>, tag: S.Value, +d: S.Value, tail: S.Value) -> S.Value:
  S.choose(signal(both(tag,ge(d)),cell(xs,d,1n),cell(xs,d,9n)),S.bit(True{}),tail)

def child(xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +k = S.member(v,0n)
  tail = S.choose(pending(k,S.member(v,7n)),S.bit(True{}),S.bit(False{}))
  decide(xs,named(k),S.member(v,3n),tail)

def bit(+b: Bool) -> {S.choose(S.bit(b),S.bit(True{}),S.bit(False{})) == S.bit(b) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def child_ok(+xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) ->
  {child(xs,S.Good{S.Row{r}}) == L.child(xs,r) : S.Value}:
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +s = S.cell(r,7n)
  +n = S.row_at(xs,d)
  +tail = S.choose(pending(S.word(k),S.word(s)),S.bit(True{}),S.bit(False{}))
  %Equal.sym(S.Value,named(S.word(k)),S.bit(L.named(k)),named_ok(k)) :
    {decide(xs,_,S.word(d),tail) == L.child(xs,r) : S.Value}
  %Equal.sym(S.Value,pending(S.word(k),S.word(s)),S.bit(L.pending(k,s)),pending_ok(k,s)) :
    {decide(xs,S.bit(L.named(k)),S.word(d),S.choose(_,S.bit(True{}),S.bit(False{}))) == L.child(xs,r) : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(L.pending(k,s)),S.bit(True{}),S.bit(False{})),S.bit(L.pending(k,s)),
    bit(L.pending(k,s))) : {decide(xs,S.bit(L.named(k)),S.word(d),_) == L.child(xs,r) : S.Value}
  indirect(L.named(k),Cmp.is_ge(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),S.cell(n,1n),S.cell(n,9n),S.bit(L.pending(k,s)))

def follow(tag: S.Value, +v: S.Value, n: Nat) -> S.Value:
  both(both(tag,ge(v)),S.binary(S.SignedLt{},S.Exact{},v,S.word(n)))

def follow_if(+tag: Bool, +lo: Cmp, +hi: Cmp, +yes: S.Value, +no: S.Value) ->
  {S.choose(both(both(S.bit(tag),S.bit(Cmp.is_ge(lo))),S.bit(Cmp.is_lt(hi))),yes,no) ==
    S.choose(S.bit(tag),S.choose(S.bit(A.valid(lo,hi)),yes,no),no) : S.Value}:
  match tag lo:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def valid(+active: Bool, +o: Cmp, +no: S.Value, -read: @+v:Bool -> S.Value, ok: A.Covered(active,o)) ->
  {S.choose(S.bit(active),read(Cmp.is_lt(o)),no) == S.choose(S.bit(active),read(True{}),no) : S.Value}:
  match active o:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:

def visit(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, tag: S.Value, +j: S.Value) -> S.Value:
  r = S.apply(~S.index,S.table(ys),j)
  S.choose(follow(tag,j,S.rows(ys)),S.bind(r,+v => child(xs,v)),S.bit(False{}))

def visit_ok(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat) ->
  {visit(xs,ys,link(S.word(k)),S.word(j)) ==
    S.choose(S.bit(L.link(k)),L.element(xs,ys,j),S.bit(False{})) : S.Value}:
  +n = S.rows(ys)
  +r = S.row_at(ys,j)
  +o = Nat.cmp(j,n)
  +a = A.inside(j,n)
  +tag = S.bit(L.link(k))
  +no = S.bit(False{})
  +read = S.bind(S.within(Cmp.is_lt(o),S.Good{S.Row{r}}),+v => child(xs,v))
  +goal = S.choose(tag,L.element(xs,ys,j),no)
  %Equal.sym(S.Value,link(S.word(k)),tag,link_ok(k)) : {visit(xs,ys,_,S.word(j)) == goal : S.Value}
  %Equal.sym(S.Value,visit(xs,ys,tag,S.word(j)),S.choose(tag,S.choose(S.bit(a),read,no),no),
    follow_if(L.link(k),Z.compare(j,0n),Z.compare(j,n),read,no)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(a),read,no),S.choose(S.bit(a),child(xs,S.Good{S.Row{r}}),no),
    valid(a,o,no,(+b => S.bind(S.within(b,S.Good{S.Row{r}}),+v => child(xs,v))),A.covered(j,n))) :
    {S.choose(tag,_,no) == goal : S.Value}
  %child_ok(xs,r) :
    {S.choose(tag,S.choose(S.bit(a),child(xs,S.Good{S.Row{r}}),no),no) == S.choose(tag,S.choose(S.bit(a),_,no),no) : S.Value}
  {==}

def inspect(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +k = S.member(v,0n)
  next = visit(xs,ys,link(k),S.member(v,1n))
  S.choose(named(k),node(xs,S.member(v,3n)),S.choose(pending(k,S.member(v,7n)),S.bit(True{}),next))

def row(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) ->
  {inspect(xs,ys,S.Good{S.Row{r}}) == L.inspect(xs,ys,r) : S.Value}:
  +k = S.cell(r,0n)
  +j = S.cell(r,1n)
  +d = S.cell(r,3n)
  +s = S.cell(r,7n)
  +decl = node(xs,S.word(d))
  +late = pending(S.word(k),S.word(s))
  +next = visit(xs,ys,link(S.word(k)),S.word(j))
  +goal = L.inspect(xs,ys,r)
  %Equal.sym(S.Value,named(S.word(k)),S.bit(L.named(k)),named_ok(k)) :
    {S.choose(_,decl,S.choose(late,S.bit(True{}),next)) == goal : S.Value}
  %Equal.sym(S.Value,decl,L.node(xs,d,S.bit(False{})),node_ok(xs,d)) :
    {S.choose(S.bit(L.named(k)),_,S.choose(late,S.bit(True{}),next)) == goal : S.Value}
  %Equal.sym(S.Value,late,S.bit(L.pending(k,s)),pending_ok(k,s)) :
    {S.choose(S.bit(L.named(k)),L.node(xs,d,S.bit(False{})),S.choose(_,S.bit(True{}),next)) == goal : S.Value}
  %Equal.sym(S.Value,next,S.choose(S.bit(L.link(k)),L.element(xs,ys,j),S.bit(False{})),visit_ok(xs,ys,k,j)) :
    {S.choose(S.bit(L.named(k)),L.node(xs,d,S.bit(False{})),S.choose(S.bit(L.pending(k,s)),S.bit(True{}),_)) ==
      goal : S.Value}
  {==}

def start(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(ys)
  r = S.apply(~S.index,S.table(ys),S.word(i))
  S.choose(A.negative(Z.compare(i,0n),Z.compare(i,n)),S.bit(False{}),S.bind(r,+v => inspect(xs,ys,v)))

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {start(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  +n = S.rows(ys)
  +r = S.row_at(ys,i)
  +o = Nat.cmp(i,n)
  +a = A.inside(i,n)
  +no = S.bit(False{})
  +read = S.bind(S.within(Cmp.is_lt(o),S.Good{S.Row{r}}),+v => inspect(xs,ys,v))
  %Equal.sym(S.Value,start(xs,ys,i),S.choose(S.bit(a),read,no),A.reject(Z.compare(i,0n),Z.compare(i,n),read,no)) :
    {_ == L.result(xs,ys,i) : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(a),read,no),S.choose(S.bit(a),inspect(xs,ys,S.Good{S.Row{r}}),no),
    valid(a,o,no,(+b => S.bind(S.within(b,S.Good{S.Row{r}}),+v => inspect(xs,ys,v))),A.covered(i,n))) :
    {_ == L.result(xs,ys,i) : S.Value}
  %row(xs,ys,r) : {S.choose(S.bit(a),inspect(xs,ys,S.Good{S.Row{r}}),no) == S.choose(S.bit(a),_,no) : S.Value}
  {==}

def L.unlaid(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  %source(xs,ys,i) : {Model.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

# Entry checks expose only the node bounds needed on the selected path.
def permit(+d: S.Value, count: Nat) -> S.Value:
  either(S.binary(S.SignedLt{},S.Exact{},d,S.word(0n)),S.binary(S.Lt{},S.Exact{},d,S.word(count)))

def child_gate(+ys: List<&2,List<&2,Nat>>, +j: S.Value, count: Nat) -> S.Value:
  S.choose(named(cell(ys,j,0n)),permit(cell(ys,j,3n),count),S.bit(True{}))

def gate(+ys: List<&2,List<&2,Nat>>, +i: S.Value, +count: Nat) -> S.Value:
  +k = cell(ys,i,0n)
  +j = cell(ys,i,1n)
  next = S.choose(follow(link(k),j,S.rows(ys)),child_gate(ys,j,count),S.bit(True{}))
  S.choose(named(k),permit(cell(ys,i,3n),count),S.choose(pending(k,cell(ys,i,7n)),S.bit(True{}),next))

def answer(+hit: Bool, +no: S.Value, alt: R.HasAnswer(S.predicate(no))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(hit),S.bit(True{}),no))):
  match hit:
    case True{}: Unit{}
    case False{}: alt

def allowed_node(+sign: Cmp, +inside: Bool, +clear: Bool, +early: Bool, +no: S.Value,
    ok: T.Active(either(S.bit(Cmp.is_lt(sign)),S.bit(inside))), alt: R.HasAnswer(S.predicate(no))) ->
  R.HasAnswer(S.predicate(L.decision(Cmp.is_ge(sign),inside,clear,early,no))):
  match sign inside:
    case LT{} _: alt
    case EQ{} False{}: match ok:
    case GT{} False{}: match ok:
    case EQ{} True{}: answer(Bool.and(clear,early),no,alt)
    case GT{} True{}: answer(Bool.and(clear,early),no,alt)

def valid_node(+xs: List<&2,List<&2,Nat>>, +d: Nat, +no: S.Value,
    ok: T.Active(permit(S.word(d),S.rows(xs))), alt: R.HasAnswer(S.predicate(no))) ->
  R.HasAnswer(S.predicate(L.node(xs,d,no))):
  +r = S.row_at(xs,d)
  allowed_node(Z.compare(d,0n),Nat.is_lt(d,S.rows(xs)),L.clear(S.cell(r,1n)),L.before(S.cell(r,9n)),no,ok,alt)

def valid_child(+named: Bool, +xs: List<&2,List<&2,Nat>>, +d: Nat, +alt: Bool,
    ok: T.Active(S.choose(S.bit(named),permit(S.word(d),S.rows(xs)),S.bit(True{})))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(named),L.node(xs,d,S.bit(alt)),S.bit(alt)))):
  match named:
    case True{}: valid_node(xs,d,S.bit(alt),ok,Unit{})
    case False{}: Unit{}

def valid_element(+active: Bool, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>,
    bound: A.Covered(active,o),
    ok: T.Active(S.choose(S.bit(active),S.choose(named(S.within(Cmp.is_lt(o),S.word(S.cell(r,0n)))),
      permit(S.within(Cmp.is_lt(o),S.word(S.cell(r,3n))),S.rows(xs)),S.bit(True{})),S.bit(True{})))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(active),L.child(xs,r),S.bit(False{})))):
  match active o:
    case False{} _: Unit{}
    case True{} EQ{}: match bound:
    case True{} GT{}: match bound:
    case True{} LT{}:
      +k = S.cell(r,0n)
      +d = S.cell(r,3n)
      valid_child(L.named(k),xs,d,L.pending(k,S.cell(r,7n)),
        %named_ok(k) : T.Active(S.choose(_,permit(S.word(d),S.rows(xs)),S.bit(True{}))) ok)

def after(+linked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat,
    ok: T.Active(S.choose(S.bit(linked),S.choose(S.bit(A.inside(j,S.rows(ys))),
      child_gate(ys,S.word(j),S.rows(xs)),S.bit(True{})),S.bit(True{})))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(linked),L.element(xs,ys,j),S.bit(False{})))):
  match linked:
    case False{}: Unit{}
    case True{}:
      +n = S.rows(ys)
      valid_element(A.inside(j,n),Nat.cmp(j,n),xs,S.row_at(ys,j),A.covered(j,n),ok)

def rule(ys: List<&2,List<&2,Nat>>, +n: Nat, tag: S.Value, +j: Nat, count: Nat) -> S.Value:
  S.choose(follow(tag,S.word(j),n),child_gate(ys,S.word(j),count),S.bit(True{}))

def allowed_link(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat,
    ok: T.Active(rule(ys,S.rows(ys),link(S.word(k)),j,S.rows(xs)))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(L.link(k)),L.element(xs,ys,j),S.bit(False{})))):
  +n = S.rows(ys)
  +count = S.rows(xs)
  +rest = child_gate(ys,S.word(j),count)
  after(L.link(k),xs,ys,j,
    %follow_if(L.link(k),Z.compare(j,0n),Z.compare(j,n),rest,S.bit(True{})) : T.Active(_)
    %link_ok(k) : T.Active(rule(ys,n,_,j,count)) ok)

def valid_row(+named: Bool, +late: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
    +k: Nat, +j: Nat, +d: Nat,
    ok: T.Active(S.choose(S.bit(named),permit(S.word(d),S.rows(xs)),
      S.choose(S.bit(late),S.bit(True{}),rule(ys,S.rows(ys),link(S.word(k)),j,S.rows(xs)))))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(named),L.node(xs,d,S.bit(False{})),
    S.choose(S.bit(late),S.bit(True{}),S.choose(S.bit(L.link(k)),L.element(xs,ys,j),S.bit(False{})))))):
  match named late:
    case True{} _: valid_node(xs,d,S.bit(False{}),ok,Unit{})
    case False{} True{}: Unit{}
    case False{} False{}: allowed_link(xs,ys,k,j,ok)

def read_gate(ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>, +inside: Bool, +n: Nat, +count: Nat) -> S.Value:
  +k = S.within(inside,S.word(S.cell(r,0n)))
  +j = S.within(inside,S.word(S.cell(r,1n)))
  d = S.within(inside,S.word(S.cell(r,3n)))
  s = S.within(inside,S.word(S.cell(r,7n)))
  next = S.choose(follow(link(k),j,n),child_gate(ys,j,count),S.bit(True{}))
  S.choose(named(k),permit(d,count),S.choose(pending(k,s),S.bit(True{}),next))

def safe(+active: Bool, +o: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>,
    bound: A.Covered(active,o),
    ok: T.Active(S.choose(S.bit(active),read_gate(ys,r,Cmp.is_lt(o),S.rows(ys),S.rows(xs)),S.bit(True{})))) ->
  R.HasAnswer(S.predicate(S.choose(S.bit(active),L.inspect(xs,ys,r),S.bit(False{})))):
  match active o:
    case False{} _: Unit{}
    case True{} EQ{}: match bound:
    case True{} GT{}: match bound:
    case True{} LT{}:
      +k = S.cell(r,0n)
      +j = S.cell(r,1n)
      +d = S.cell(r,3n)
      +s = S.cell(r,7n)
      +next = rule(ys,S.rows(ys),link(S.word(k)),j,S.rows(xs))
      +allowed = permit(S.word(d),S.rows(xs))
      valid_row(L.named(k),L.pending(k,s),xs,ys,k,j,d,
        %pending_ok(k,s) : T.Active(S.choose(S.bit(L.named(k)),allowed,S.choose(_,S.bit(True{}),next)))
        %named_ok(k) : T.Active(S.choose(_,allowed,S.choose(pending(S.word(k),S.word(s)),S.bit(True{}),next))) ok)

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +n = S.rows(ys)
  +allowed = gate(ys,S.word(i),S.rows(xs))
  R.bit_result(Model.run(xs,ys,i),
    %Equal.sym(Maybe<&2,Bool>,Model.run(xs,ys,i),S.predicate(L.result(xs,ys,i)),L.unlaid(xs,ys,i)) :
      R.HasAnswer(_)
    safe(A.inside(i,n),Nat.cmp(i,n),xs,ys,S.row_at(ys,i),A.covered(i,n),
      %A.reject(Z.compare(i,0n),Z.compare(i,n),allowed,S.bit(True{})) : T.Active(_)
      T.yes(G.eval(E.entry(),C.inputs(xs,ys,i),S.Exact{}),ok)))

def Safety.satisfiable():
  ([[0n,0n]],[[7n,1n],[8n,0n,0n,0n]],0n,{==})
