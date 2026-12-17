import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A
import ./Target.bend as Target

# The inlined node read performs the bounds check twice. The second
# read of the same row is skipped whenever the checked bit is set.
def load(active: Bool, +o: Cmp, clear: Bool, last: S.Value, +no: S.Value) -> S.Value:
  row = S.choose(S.bit(clear),Q.load(1n,o,last),no)
  S.choose(S.bit(active),Q.load(1n,o,row),no)

def load_ok(+active: Bool, +o: Cmp, +clear: Bool, +early: Bool, +last: S.Value, +no: S.Value,
            ok: {last == S.choose(S.bit(early),S.bit(True{}),no) : S.Value}) ->
  {load(active,o,clear,last,no) == L.decision(active,Cmp.is_lt(o),clear,early,no) : S.Value}:
  match active o clear:
    case False{} _ _: {==}
    case True{} LT{} True{}: ok
    case True{} LT{} False{}: {==}
    case True{} EQ{} _: {==}
    case True{} GT{} _: {==}

def direct(+xs: List<&2,List<&2,Nat>>, +d: Nat) -> S.Value:
  +r = S.row_at(xs,d)
  load(Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),L.clear(S.cell(r,1n)),
    S.bit(L.before(S.cell(r,9n))),S.bit(False{}))

def direct_ok(+xs: List<&2,List<&2,Nat>>, +d: Nat) ->
  {direct(xs,d) == L.node(xs,d,S.bit(False{})) : S.Value}:
  +r = S.row_at(xs,d)
  +b = L.before(S.cell(r,9n))
  load_ok(Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),L.clear(S.cell(r,1n)),b,S.bit(b),S.bit(False{}),
    Equal.sym(S.Value,S.choose(S.bit(b),S.bit(True{}),S.bit(False{})),S.bit(b),P.bit(b)))

def last(early: Bool, no: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(early)),no,S.bit(True{}))

def last_ok(+early: Bool, +no: S.Value) ->
  {last(early,no) == S.choose(S.bit(early),S.bit(True{}),no) : S.Value}:
  match early:
    case True{}: {==}
    case False{}: {==}

def nested(+xs: List<&2,List<&2,Nat>>, +d: Nat, +no: S.Value) -> S.Value:
  +r = S.row_at(xs,d)
  load(Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),L.clear(S.cell(r,1n)),
    last(L.before(S.cell(r,9n)),no),no)

def nested_ok(+xs: List<&2,List<&2,Nat>>, +d: Nat, +no: S.Value) ->
  {nested(xs,d,no) == L.node(xs,d,no) : S.Value}:
  +r = S.row_at(xs,d)
  +b = L.before(S.cell(r,9n))
  load_ok(Cmp.is_ge(Z.compare(d,0n)),Nat.cmp(d,S.rows(xs)),L.clear(S.cell(r,1n)),b,last(b,no),no,last_ok(b,no))

def late(array: Bool, sign: Cmp, +no: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(array)),no,S.choose(S.bit(Cmp.is_ge(sign)),no,S.bit(True{})))

def late_ok(+array: Bool, +sign: Cmp, +no: S.Value) ->
  {late(array,sign,no) == S.choose(S.bit(Bool.and(array,Cmp.is_lt(sign))),S.bit(True{}),no) : S.Value}:
  match array sign:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def child_end(+k: Nat, +s: Nat) ->
  {late(Nat.is_eq(k,5n),Z.compare(s,0n),S.bit(False{})) == S.bit(L.pending(k,s)) : S.Value}:
  %P.bit(L.pending(k,s)) : {late(Nat.is_eq(k,5n),Z.compare(s,0n),S.bit(False{})) == _ : S.Value}
  late_ok(Nat.is_eq(k,5n),Z.compare(s,0n),S.bit(False{}))

def named(a: Bool, b: Bool, +yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,no))

def named_ok(+a: Bool, +b: Bool, +yes: S.Value, +no: S.Value) ->
  {named(a,b,yes,no) == S.choose(S.bit(Bool.or(a,b)),yes,no) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def branch(+k: Nat, xs: List<&2,List<&2,Nat>>, d: Nat, +no: S.Value) -> S.Value:
  named(Nat.is_eq(k,8n),Nat.is_eq(k,9n),nested(xs,d,no),no)

def child(xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) -> S.Value:
  +k = S.cell(r,0n)
  fallback = late(Nat.is_eq(k,5n),Z.compare(S.cell(r,7n),0n),S.bit(False{}))
  branch(k,xs,S.cell(r,3n),fallback)

def child_ok(+xs: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) ->
  {child(xs,r) == L.child(xs,r) : S.Value}:
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +s = S.cell(r,7n)
  +no = S.bit(L.pending(k,s))
  %Equal.sym(S.Value,late(Nat.is_eq(k,5n),Z.compare(s,0n),S.bit(False{})),no,child_end(k,s)) :
    {branch(k,xs,d,_) == L.child(xs,r) : S.Value}
  %nested_ok(xs,d,no) : {branch(k,xs,d,no) == S.choose(S.bit(L.named(k)),_,no) : S.Value}
  named_ok(Nat.is_eq(k,8n),Nat.is_eq(k,9n),nested(xs,d,no),no)

def visit(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  +n = S.rows(ys)
  A.allow(Z.compare(j,0n),Z.compare(j,n),Q.load(1n,Nat.cmp(j,n),child(xs,S.row_at(ys,j))))

def visit_ok(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) ->
  {visit(xs,ys,j) == L.element(xs,ys,j) : S.Value}:
  +n = S.rows(ys)
  +r = S.row_at(ys,j)
  +o = Nat.cmp(j,n)
  +a = S.bit(A.inside(j,n))
  +no = S.bit(False{})
  +read = Q.load(1n,o,child(xs,r))
  %child_ok(xs,r) : {visit(xs,ys,j) == S.choose(a,_,no) : S.Value}
  %A.safe_load(A.inside(j,n),o,child(xs,r),no,A.covered(j,n)) : {visit(xs,ys,j) == _ : S.Value}
  A.allow_ok(Z.compare(j,0n),Z.compare(j,n),read)

def link(a: Bool, b: Bool, c: Bool, +v: S.Value) -> S.Value:
  S.choose(S.bit(a),v,S.choose(S.bit(b),v,S.choose(S.bit(c),v,S.bit(False{}))))

def link_ok(+a: Bool, +b: Bool, +c: Bool, +v: S.Value) ->
  {link(a,b,c,v) == S.choose(S.bit(Bool.or(Bool.or(a,b),c)),v,S.bit(False{})) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def choose(a: Bool, b: Bool, +yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(a),yes,S.choose(S.bit(Bool.not(b)),no,yes))

def choose_ok(+a: Bool, +b: Bool, +yes: S.Value, +no: S.Value) ->
  {choose(a,b,yes,no) == S.choose(S.bit(Bool.or(a,b)),yes,no) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def inspect(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) -> S.Value:
  +k = S.cell(r,0n)
  next = link(Nat.is_eq(k,7n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),visit(xs,ys,S.cell(r,1n)))
  tail = late(Nat.is_eq(k,5n),Z.compare(S.cell(r,7n),0n),next)
  choose(Nat.is_eq(k,8n),Nat.is_eq(k,9n),direct(xs,S.cell(r,3n)),tail)

def row(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: List<&2,Nat>) ->
  {inspect(xs,ys,r) == L.inspect(xs,ys,r) : S.Value}:
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +j = S.cell(r,1n)
  +s = S.cell(r,7n)
  +a = S.bit(L.named(k))
  +b = S.bit(L.pending(k,s))
  +v = visit(xs,ys,j)
  +yes = direct(xs,d)
  +next = link(Nat.is_eq(k,7n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),v)
  +tail = late(Nat.is_eq(k,5n),Z.compare(s,0n),next)
  %direct_ok(xs,d) :
    {inspect(xs,ys,r) == S.choose(a,_,S.choose(b,S.bit(True{}),
      S.choose(S.bit(L.link(k)),L.element(xs,ys,j),S.bit(False{})))) : S.Value}
  %visit_ok(xs,ys,j) :
    {inspect(xs,ys,r) == S.choose(a,yes,S.choose(b,S.bit(True{}),S.choose(S.bit(L.link(k)),_,S.bit(False{})))) : S.Value}
  %link_ok(Nat.is_eq(k,7n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),v) :
    {inspect(xs,ys,r) == S.choose(a,yes,S.choose(b,S.bit(True{}),_)) : S.Value}
  %late_ok(Nat.is_eq(k,5n),Z.compare(s,0n),next) :
    {inspect(xs,ys,r) == S.choose(a,yes,_) : S.Value}
  choose_ok(Nat.is_eq(k,8n),Nat.is_eq(k,9n),yes,tail)

def machine(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(ys)
  A.guard(Z.compare(i,0n),Z.compare(i,n),Q.load(1n,Nat.cmp(i,n),inspect(xs,ys,S.row_at(ys,i))),S.bit(False{}))

def target(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {machine(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  +n = S.rows(ys)
  +r = S.row_at(ys,i)
  +o = Nat.cmp(i,n)
  +no = S.bit(False{})
  +read = Q.load(1n,o,inspect(xs,ys,r))
  %row(xs,ys,r) : {machine(xs,ys,i) == S.choose(S.bit(A.inside(i,n)),_,no) : S.Value}
  %A.safe_load(A.inside(i,n),o,inspect(xs,ys,r),no,A.covered(i,n)) : {machine(xs,ys,i) == _ : S.Value}
  A.guard_ok(Z.compare(i,0n),Z.compare(i,n),read,no)

def Target.execution(xs,ys,i,record,d,h,d1,h1,m):
  +xs = xs
  +ys = ys
  +i = i
  +result = L.result(xs,ys,i)
  +source = G.eval(C.tree(),C.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,machine(xs,ys,i),result,source,target(xs,ys,i),
    Equal.sym(S.Value,source,result,P.source(xs,ys,i)))
