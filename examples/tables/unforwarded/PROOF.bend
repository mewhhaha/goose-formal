import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Scalar.bend as U
import ./TypeQuery.bend as K
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

# The element ID argument must be evaluated before entering the
# scalar helper. It may itself name a missing type.
def call(xs: List<&2,List<&2,Nat>>, inside: Bool, element: Nat, p: S.Policy) -> S.Value:
  record = S.put(5n,S.table(xs),S.blank())
  S.bind(S.within(inside,S.word(element)), +v =>
    G.eval(C.body1(),G.Bind{3n,v,G.Bind{2n,record,G.EmptyEnv{}}},p))

def element(+inside: Bool, +xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {call(xs,inside,id,p) == S.within(inside,S.bit(Laws.scalar(xs,id))) : S.Value}:
  match inside:
    case True{}:
      U.correct(xs,id,U.scalar(S.row_at(xs,id)),p,{==})
    case False{}:
      {==}

def choose(first: S.Value, fixed: S.Value, item: S.Value, p: S.Policy) -> S.Value:
  S.choose(first,S.bit(True{}),S.binary(S.And{},p,fixed,item))

def eligible(neg: Bool, huge: Bool, inside: Bool, fixed: Bool) -> Bool:
  Bool.and(K.valid(neg,huge,inside),fixed)

def combine(+scalar: Bool, +neg: Bool, +huge: Bool, +inside: Bool, +fixed: Bool, +child: Bool,
  p: S.Policy) ->
  {choose(S.bit(scalar),S.bit(eligible(neg,huge,inside,fixed)),S.within(inside,S.bit(child)),p) ==
    S.bit(Bool.or(scalar,Bool.and(eligible(neg,huge,inside,fixed),child))) : S.Value}:
  match scalar neg huge inside fixed:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} False{} _:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}

def source(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) -> S.Value:
  +row = S.row_at(xs,id)
  choose(U.source(xs,id,U.scalar(row),p),U.source(xs,id,U.fixed(row),p),
    call(xs,Nat.is_lt(id,S.rows(xs)),S.cell(row,1n),p),p)

def exact(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {source(xs,id,p) == S.bit(Laws.answer(xs,id)) : S.Value}:
  +n = S.rows(xs)
  +inside = Nat.is_lt(id,n)
  +row = S.row_at(xs,id)
  +e = S.cell(row,1n)
  +a = U.scalar(row)
  +b = U.fixed(row)
  %Equal.sym(S.Value,U.source(xs,id,a,p),S.bit(U.result(xs,id,a)),U.correct(xs,id,a,p,{==})) :
    {choose(_,U.source(xs,id,b,p),call(xs,inside,e,p),p) == S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,U.source(xs,id,b,p),S.bit(U.result(xs,id,b)),U.correct(xs,id,b,p,{==})) :
    {choose(S.bit(U.result(xs,id,a)),_,call(xs,inside,e,p),p) == S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,call(xs,inside,e,p),S.within(inside,S.bit(Laws.scalar(xs,e))),element(inside,xs,e,p)) :
    {choose(S.bit(U.result(xs,id,a)),S.bit(U.result(xs,id,b)),_,p) == S.bit(Laws.answer(xs,id)) : S.Value}
  combine(U.result(xs,id,a),Z.high(63n,id),Z.high(63n,n),inside,K.test(b,S.cell(row,0n)),
    Laws.scalar(xs,e),p)

def Laws.unforwarded(xs,id):
  +xs = xs
  +id = id
  %Equal.sym(S.Value,source(xs,id,S.Exact{}),S.bit(Laws.answer(xs,id)),exact(xs,id,S.Exact{})) :
    {S.predicate(_) == Some{Laws.answer(xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id),Laws.unforwarded(xs,id))
