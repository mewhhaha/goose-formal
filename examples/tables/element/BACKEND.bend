import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

# Each optimized stage has a signed test, a guarded kind read and,
# on a hit only, a second guarded load of the element.
def route(active: Bool, +order: Cmp, hit: Bool, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(active),Q.load(1n,order,
    S.choose(S.bit(Bool.not(hit)),no,Q.load(1n,order,yes))),no)

def select(+active: Bool, +order: Cmp, +hit: Bool, +yes: S.Value, +no: S.Value) ->
  {route(active,order,hit,yes,no) == L.select(active,Cmp.is_lt(order),hit,yes,no) : S.Value}:
  match active order hit:
    case False{} _ _: {==}
    case True{} EQ{} _: {==}
    case True{} GT{} _: {==}
    case True{} LT{} True{}: {==}
    case True{} LT{} False{}: {==}

def stage(+xs: List<&2,List<&2,Nat>>, +i: Nat, k: Nat, yes: S.Value, no: S.Value) -> S.Value:
  route(Cmp.is_ge(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),Nat.is_eq(L.kind(xs,i),k),yes,no)

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  stage(xs,i,5n,S.word(L.child(xs,i)),S.boundary(True{},0n))

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  stage(xs,i,7n,load(xs,L.child(xs,i)),load(xs,i))

def read(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {load(xs,i) == L.element(xs,i) : S.Value}:
  select(Cmp.is_ge(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),Nat.is_eq(L.kind(xs,i),5n),
    S.word(L.child(xs,i)),S.boundary(True{},0n))

def target(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {machine(xs,i) == L.result(xs,i) : S.Value}:
  +j = L.child(xs,i)
  %read(xs,i) : {machine(xs,i) == L.at(xs,i,7n,L.element(xs,j),_) : S.Value}
  %read(xs,j) : {machine(xs,i) == L.at(xs,i,7n,_,load(xs,i)) : S.Value}
  select(Cmp.is_ge(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),Nat.is_eq(L.kind(xs,i),7n),
    load(xs,j),load(xs,i))

def Target.execution(xs,i,record,data,header,m):
  +xs = xs
  +i = i
  Equal.trans(S.Value,machine(xs,i),L.result(xs,i),Model.run(xs,i),
    target(xs,i),Equal.sym(S.Value,Model.run(xs,i),L.result(xs,i),L.lookup(xs,i)))
