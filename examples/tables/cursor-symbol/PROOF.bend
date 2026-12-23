import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Chains.bend as C
import ./Links.bend as K
import ./Goose.bend as G
import ./Capture.bend as T
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./WalkFinish.bend as F

def state(n: Nat, xs: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  M.walk(n,S.put(4n,S.table(xs),S.blank()),S.word(a),S.word(i))

def tag(sign: Cmp, inside: Bool, k: Nat, want: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),
    S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(k))),S.word(want)),S.bit(False{}))

def test(sign: Cmp, +inside: Bool, k: Nat, op: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},tag(sign,inside,k,18n),
    S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(op)),S.word(23n)))

# The final statements, read at the exit cursor.
def after(sign: Cmp, +inside: Bool, k: Nat, sym: Nat) -> S.Value:
  S.choose(tag(sign,inside,k,17n),S.widen32(S.within(inside,S.word(sym))),S.boundary(True{},0n))

def named(b: Bool, +j: Nat) ->
  {S.choose(S.bit(b),S.word(j),S.boundary(True{},0n)) ==
   Bool.pick(S.Value,b,S.word(j),S.boundary(True{},0n)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def settled(sign: Cmp, inside: Bool, +k: Nat, +sym: Nat) ->
  {after(sign,inside,k,sym) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.boundary(True{},0n),S.within(inside,
     Bool.pick(S.Value,Nat.is_eq(S.link(True{},k),17n),S.word(S.link(True{},sym)),S.boundary(True{},0n)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: named(Nat.is_eq(S.link(True{},k),17n),S.link(True{},sym))
    case GT{} True{}: named(Nat.is_eq(S.link(True{},k),17n),S.link(True{},sym))

def last(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +row = S.row_at(xs,i)
  after(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.cell(row,2n),S.cell(row,11n))

def exit(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> {last(xs,i) == L.answer(xs,i) : S.Value}:
  +row = S.row_at(xs,i)
  settled(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.cell(row,2n),S.cell(row,11n))

def combine(a: Bool, b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: S.Value, +v: S.Value, +y: S.Value,
            go: {x == L.finish(xs,v) : S.Value}, stop: {y == L.answer(xs,i) : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),x,y) ==
   L.finish(xs,Bool.pick(S.Value,Bool.and(a,b),v,S.word(i))) : S.Value}:
  match a b:
    case True{} True{}: go
    case True{} False{}: stop
    case False{} _: stop

def step(sign: Cmp, inside: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +op: Nat, +left: Nat,
         +v: S.Value, +y: S.Value, f: @+x:S.Value -> S.Value,
         go: {f(S.word(S.link(True{},left))) == L.finish(xs,v) : S.Value},
         stop: {y == L.answer(xs,i) : S.Value}) ->
  {S.choose(test(sign,inside,k,op),S.bind(S.widen32(S.within(inside,S.word(left))),f),y) ==
   L.finish(xs,C.select(Cmp.is_lt(sign),inside,
     Bool.and(Nat.is_eq(S.link(True{},k),18n),Nat.is_eq(op,23n)),i,v)) : S.Value}:
  match sign inside:
    case LT{} _: stop
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      combine(Nat.is_eq(S.link(True{},k),18n),Nat.is_eq(op,23n),xs,i,f(S.word(S.link(True{},left))),v,y,go,stop)
    case GT{} True{}:
      combine(Nat.is_eq(S.link(True{},k),18n),Nat.is_eq(op,23n),xs,i,f(S.word(S.link(True{},left))),v,y,go,stop)

def connect(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {state(n,xs,a,i) == L.finish(xs,L.follow(n,xs,i)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +j = S.link(True{},S.cell(row,7n))
      +root = S.put(4n,S.table(xs),S.blank())
      step(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,i,S.cell(row,2n),S.cell(row,0n),S.cell(row,7n),
        L.follow(k,xs,j),last(xs,i),+v => M.walk(k,root,S.word(a),v),connect(k,xs,a,j),exit(xs,i))

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,a),p) == M.run(xs,a) : S.Value}:
  F.translate(1n+S.rows(xs),T.inputs(xs,a),S.word(a),p)

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {M.run(xs,a) == G.eval(T.tree(),T.inputs(xs,a),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Exact{}),M.run(xs,a),source(xs,a,S.Exact{}))

def L.symbol(xs,i):
  +xs = xs
  +i = i
  connect(1n+S.rows(xs),xs,i,i)

def Good(v: S.Value) -> Type:
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value})

# An admitted walk ends at a sentinel or an existing row. Both have an answer.
def settle(sign: Bool, inside: Bool, seen: Bool, active: Bool, name: Bool, +j: Nat,
           done: C.Done(sign,inside,seen,active)) ->
  Good(Bool.pick(S.Value,sign,S.boundary(True{},0n),S.within(inside,
    Bool.pick(S.Value,name,S.word(j),S.boundary(True{},0n))))):
  match sign inside name:
    case True{} _ _: (S.Limit{True{},0n},{==})
    case False{} False{} _:
      match done:
    case False{} True{} True{}: (S.Word{j},{==})
    case False{} True{} False{}: (S.Limit{True{},0n},{==})

def ends(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +visited: List<&2,Nat>, +i: Nat, +j: Nat,
         path: C.Path(ids,xs,7n,True{},L.gate(),visited,i,j)) -> Good(L.answer(xs,j)):
  match ids:
    case Nil{}:
      (eq,done) = path
      +row = S.row_at(xs,i)
      %eq : Good(L.answer(xs,_))
      settle(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(L.gate(),i,row),Nat.is_eq(S.link(True{},S.cell(row,2n)),17n),S.link(True{},S.cell(row,11n)),done)
    case x <> tail:
      (eq,step,rest) = path
      ends(tail,xs,i <> visited,K.next(xs,7n,True{},i),j,rest)

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat,
          found: C.Answer(1n+S.rows(xs),xs,7n,True{},L.gate(),Nil{},i,L.follow(1n+S.rows(xs),xs,i))) ->
  Good(L.result(xs,i)):
  (ids,+j,path,len,end) = found
  %Equal.sym(S.Value,L.follow(1n+S.rows(xs),xs,i),S.word(j),end) : Good(L.finish(xs,_))
  ends(ids,xs,Nil{},i,j,path)

def Safety.total(xs,i,ok):
  +xs = xs
  +i = i
  %Equal.sym(S.Value,M.run(xs,i),L.result(xs,i),L.symbol(xs,i)) : Good(_)
  total(xs,i,C.finite(xs,7n,True{},L.gate(),i,ok))

# *p where p is a name with symbol 5.
def Safety.satisfiable():
  ([[23n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,17n,0n,0n,0n,0n,0n,0n,0n,0n,5n]],0n,{==})
