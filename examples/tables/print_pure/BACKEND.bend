import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAccess.bend as A
import ./Query.bend as Q
import ./Target.bend as Target

def tags(a: Bool, b: Bool, c: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(True{}),S.bit(c)))

def scalar(+k: Nat) -> S.Value:
  tags(Nat.is_eq(k,3n),Nat.is_eq(k,4n),Nat.is_eq(k,2n))

def tags_ok(+a: Bool, +b: Bool, +c: Bool) ->
  {tags(a,b,c) == S.bit(Bool.or(Bool.or(a,b),c)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def loaded(+active: Bool, +o: Cmp, +v: S.Value, +answer: Bool, ok: A.Covered(active,o),
           read: {v == S.bit(answer) : S.Value}) ->
  {S.choose(S.bit(active),Q.load(1n,o,v),S.bit(False{})) == S.bit(Bool.and(active,answer)) : S.Value}:
  match active o:
    case False{} _: {==}
    case True{} LT{}: read
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:

def test(+xs: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  +n = S.rows(xs)
  A.allow(Z.compare(j,0n),Z.compare(j,n),Q.load(1n,Nat.cmp(j,n),scalar(L.kind(xs,j))))

def child(+xs: List<&2,List<&2,Nat>>, +j: Nat) ->
  {test(xs,j) == S.bit(L.element(xs,j)) : S.Value}:
  +n = S.rows(xs)
  +k = L.kind(xs,j)
  +o = Nat.cmp(j,n)
  +tail = Q.load(1n,o,scalar(k))
  Equal.trans(S.Value,test(xs,j),S.choose(S.bit(A.inside(j,n)),tail,S.bit(False{})),S.bit(L.element(xs,j)),
    A.allow_ok(Z.compare(j,0n),Z.compare(j,n),tail),
    loaded(A.inside(j,n),o,scalar(k),L.scalar(k),A.covered(j,n),
      tags_ok(Nat.is_eq(k,3n),Nat.is_eq(k,4n),Nat.is_eq(k,2n))))

def classify(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, +v: S.Value) -> S.Value:
  +yes = S.bit(True{})
  tail = S.choose(S.bit(d),v,S.choose(S.bit(Bool.not(e)),S.bit(False{}),v))
  S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,S.choose(S.bit(Bool.not(c)),tail,yes)))

def classify_ok(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +v: Bool) ->
  {classify(a,b,c,d,e,S.bit(v)) ==
    S.bit(Bool.or(Bool.or(Bool.or(a,b),c),Bool.and(Bool.or(d,e),v))) : S.Value}:
  match a b c d e:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

def inspect(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +k = L.kind(xs,i)
  classify(Nat.is_eq(k,3n),Nat.is_eq(k,4n),Nat.is_eq(k,2n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),test(xs,L.child(xs,i)))

def row(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {inspect(xs,i) == S.bit(Bool.or(L.scalar(L.kind(xs,i)),
    Bool.and(L.sequence(L.kind(xs,i)),L.element(xs,L.child(xs,i))))) : S.Value}:
  +k = L.kind(xs,i)
  +j = L.child(xs,i)
  +answer = S.bit(Bool.or(L.scalar(k),Bool.and(L.sequence(k),L.element(xs,j))))
  %Equal.sym(S.Value,test(xs,j),S.bit(L.element(xs,j)),child(xs,j)) :
    {classify(Nat.is_eq(k,3n),Nat.is_eq(k,4n),Nat.is_eq(k,2n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),_) == answer : S.Value}
  classify_ok(Nat.is_eq(k,3n),Nat.is_eq(k,4n),Nat.is_eq(k,2n),Nat.is_eq(k,6n),Nat.is_eq(k,5n),L.element(xs,j))

def visit(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(xs)
  A.guard(Z.compare(i,0n),Z.compare(i,n),Q.load(1n,Nat.cmp(i,n),inspect(xs,i)),S.bit(False{}))

def accept(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {visit(xs,i) == S.bit(L.accept(xs,i)) : S.Value}:
  +k = L.kind(xs,i)
  +n = S.rows(xs)
  +o = Nat.cmp(i,n)
  +tail = Q.load(1n,o,inspect(xs,i))
  hit = Bool.or(L.scalar(k),Bool.and(L.sequence(k),L.element(xs,L.child(xs,i))))
  Equal.trans(S.Value,visit(xs,i),S.choose(S.bit(A.inside(i,n)),tail,S.bit(False{})),S.bit(L.accept(xs,i)),
    A.guard_ok(Z.compare(i,0n),Z.compare(i,n),tail,S.bit(False{})),
    loaded(A.inside(i,n),o,inspect(xs,i),hit,A.covered(i,n),row(xs,i)))

def select(lo: Cmp, hi: Cmp, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(lo)),S.choose(S.bit(Cmp.is_lt(hi)),yes,no),no)

def arm(+o: Cmp, hit: Bool, yes: S.Value, no: S.Value) -> S.Value:
  Q.load(1n,o,S.choose(S.bit(Bool.not(hit)),no,Q.load(1n,o,yes)))

def choose(+lo: Cmp, +hi: Cmp, +yes: S.Value, +no: S.Value) ->
  {select(lo,hi,yes,no) == S.choose(S.bit(A.valid(lo,hi)),yes,no) : S.Value}:
  match lo:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def route(+active: Bool, +o: Cmp, +hit: Bool, +yes: S.Value, +no: S.Value, ok: A.Covered(active,o)) ->
  {S.choose(S.bit(active),arm(o,hit,yes,no),no) == Bool.pick(S.Value,Bool.and(active,hit),yes,no) : S.Value}:
  match active o hit:
    case False{} _ _: {==}
    case True{} LT{} True{}: {==}
    case True{} LT{} False{}: {==}
    case True{} EQ{} _: match ok:
    case True{} GT{} _: match ok:

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(xs)
  +no = visit(xs,i)
  tail = arm(Nat.cmp(i,n),Nat.is_eq(L.kind(xs,i),7n),visit(xs,L.child(xs,i)),no)
  select(Z.compare(i,0n),Z.compare(i,n),tail,no)

def target(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {machine(xs,i) == S.bit(L.result(xs,i)) : S.Value}:
  +n = S.rows(xs)
  +j = L.child(xs,i)
  +k = Nat.is_eq(L.kind(xs,i),7n)
  +active = A.inside(i,n)
  +hit = Bool.and(active,k)
  +yes = visit(xs,j)
  +no = visit(xs,i)
  +tail = arm(Nat.cmp(i,n),k,yes,no)
  +goal = S.bit(L.result(xs,i))
  %Equal.sym(S.Value,machine(xs,i),S.choose(S.bit(active),tail,no),choose(Z.compare(i,0n),Z.compare(i,n),tail,no)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(active),tail,no),Bool.pick(S.Value,hit,yes,no),
    route(active,Nat.cmp(i,n),k,yes,no,A.covered(i,n))) : {_ == goal : S.Value}
  %Equal.sym(S.Value,yes,S.bit(L.accept(xs,j)),accept(xs,j)) : {Bool.pick(S.Value,hit,_,no) == goal : S.Value}
  %Equal.sym(S.Value,no,S.bit(L.accept(xs,i)),accept(xs,i)) :
    {Bool.pick(S.Value,hit,S.bit(L.accept(xs,j)),_) == goal : S.Value}
  P.bit_pick(hit,L.accept(xs,j),L.accept(xs,i))

def Target.execution(xs,i,record,d,h,m):
  +xs = xs
  +i = i
  +result = S.bit(L.result(xs,i))
  +source = G.eval(C.tree(),C.inputs(xs,i),S.Modulo{m})
  Equal.trans(S.Value,machine(xs,i),result,source,target(xs,i),
    Equal.sym(S.Value,source,result,P.source(xs,i)))
