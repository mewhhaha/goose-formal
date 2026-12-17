import Base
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

def source(active: Bool, +inside: Bool, kind: Nat, key: Nat, yes: S.Value, no: S.Value) -> S.Value:
  test = S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(key))
  S.choose(S.binary(S.And{},S.Exact{},S.bit(active),test),S.within(inside,yes),no)

def follow(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +t = S.table(xs)
  k = S.apply(~S.column,t,S.apply(~S.pair,v,S.word(0n)))
  field = S.apply(~S.column,t,S.apply(~S.pair,v,S.word(1n)))
  valid = S.binary(S.SignedGe{},S.Exact{},v,S.word(0n))
  S.seq(v,S.choose(S.binary(S.And{},S.Exact{},valid,S.binary(S.Eq{},S.Exact{},k,S.word(5n))),
    field,S.boundary(True{},0n)))

def identity(+x: S.Value) -> S.Value:
  x

def expand(+active: Bool, +inside: Bool, +hit: Bool, +kind: Nat, +key: Nat, +yes: S.Value, +no: S.Value,
           same: {Nat.is_eq(kind,key) == hit : Bool}, -f: @+v:S.Value -> S.Value,
           fault: {f(S.Fault{}) == S.Fault{} : S.Value}) ->
  {f(source(active,inside,kind,key,yes,no)) == L.select(active,inside,hit,f(yes),f(no)) : S.Value}:
  match active inside hit:
    case False{} _ _: {==}
    case True{} False{} _: fault
    case True{} True{} True{}:
      %Equal.sym(Bool,Nat.is_eq(kind,key),True{},same) :
        {f(S.choose(S.bit(_),yes,no)) == f(yes) : S.Value}
      {==}
    case True{} True{} False{}:
      %Equal.sym(Bool,Nat.is_eq(kind,key),False{},same) :
        {f(S.choose(S.bit(_),yes,no)) == f(no) : S.Value}
      {==}

def read(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {follow(xs,S.word(i)) == L.element(xs,i) : S.Value}:
  +kind = L.kind(xs,i)
  expand(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(kind,5n),kind,5n,
    S.word(L.child(xs,i)),S.boundary(True{},0n),{==},identity,{==})

def L.lookup(xs,i):
  +xs = xs
  +i = i
  +kind = L.kind(xs,i)
  +j = L.child(xs,i)
  %read(xs,i) : {Model.run(xs,i) == L.at(xs,i,7n,L.element(xs,j),_) : S.Value}
  %read(xs,j) : {Model.run(xs,i) == L.at(xs,i,7n,_,follow(xs,S.word(i))) : S.Value}
  expand(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(kind,7n),kind,7n,
    S.word(j),S.word(i),{==},(+v => follow(xs,v)),{==})


def accessible(neg: Bool, inside: Bool) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.bit(inside))

def permitted(+sign: Cmp, +inside: Bool, +hit: Bool, +v: Nat,
    ok: T.Active(accessible(Cmp.is_lt(sign),inside))) ->
  R.Defined(L.select(Cmp.is_ge(sign),inside,hit,S.word(v),S.boundary(True{},0n))):
  match sign inside hit:
    case LT{} _ _: Unit{}
    case EQ{} False{} _: match ok:
    case GT{} False{} _: match ok:
    case EQ{} True{} True{}: Unit{}
    case EQ{} True{} False{}: Unit{}
    case GT{} True{} True{}: Unit{}
    case GT{} True{} False{}: Unit{}

def linked(+hit: Bool, +array: Bool, +xs: List<&2,List<&2,Nat>>, +j: Nat,
    ok: T.Active(S.choose(S.bit(Bool.not(hit)),S.bit(True{}),
      accessible(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)))))) ->
  R.Defined(L.select(True{},True{},hit,L.element(xs,j),
    L.select(True{},True{},array,S.word(j),S.boundary(True{},0n)))):
  match hit array:
    case False{} True{}: Unit{}
    case False{} False{}: Unit{}
    case True{} _:
      permitted(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),Nat.is_eq(L.kind(xs,j),5n),L.child(xs,j),ok)

def condition(sign: Cmp, +inside: Bool, k: Nat, +j: Nat, n: Nat) -> S.Value:
  +child = S.within(inside,S.word(j))
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(sign)),
    S.binary(S.And{},S.Exact{},S.bit(inside),
      S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(k)),S.word(7n)),
        S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},child,S.word(0n)),
          S.binary(S.Lt{},S.Exact{},child,S.word(n))))))

def safe(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +k: Nat, +j: Nat,
    ok: T.Active(condition(sign,inside,k,j,S.rows(xs)))) ->
  R.Defined(L.select(Cmp.is_ge(sign),inside,Nat.is_eq(k,7n),L.element(xs,j),
    L.select(Cmp.is_ge(sign),inside,Nat.is_eq(k,5n),S.word(j),S.boundary(True{},0n)))):
  match sign inside:
    case LT{} _: Unit{}
    case EQ{} False{}: match ok:
    case GT{} False{}: match ok:
    case EQ{} True{}: linked(Nat.is_eq(k,7n),Nat.is_eq(k,5n),xs,j,ok)
    case GT{} True{}: linked(Nat.is_eq(k,7n),Nat.is_eq(k,5n),xs,j,ok)

def Safety.total(xs,i,ok):
  +xs = xs
  +i = i
  R.value_result(Model.run(xs,i),
    %Equal.sym(S.Value,Model.run(xs,i),L.result(xs,i),L.lookup(xs,i)) : R.Defined(_)
    safe(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,L.kind(xs,i),L.child(xs,i),
      T.yes(G.eval(E.entry(),C.inputs(xs,i),S.Exact{}),ok)))

def Safety.satisfiable():
  ([[7n,1n],[5n,2n]],0n,{==})
