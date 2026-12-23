import Base
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./RunFrame.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as K
import ./StageEntry.bend as O
import ./StageFrame.bend as W
import ./StageRule.bend as Rule

def Success(r: Rule.Reply) -> Type:
  match r:
    case Rule.Failed{}: Empty
    case Rule.Staged{_,_}: Unit

def graded(+r: D.Reply,good: K.Good(r)) -> Success(Rule.graded(r)):
  match r:
    case D.Failed{}: match good:
    case D.Sized{_,_}: Unit{}

def imaged(+r: X.Reply,good: T.Success(r)) -> Success(Rule.imaged(r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{_,_}: Unit{}

# The self query keeps the row count and the element, so the size query
# on its rows still satisfies the contract checked at entry.
def element(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+zs: List<&2,List<&2,Nat>>,
            +same: W.Done(S.Exact{},xs,ys,i,zs,False{}),+ok: O.Allowed(xs,ys,i),
            +out: {X.outside(i,ys) == False{} : Bool},+grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool}) ->
  Success(Rule.graded(Rule.element(S.Exact{},xs,zs,i))):
  +r = X.classify(xs,zs,S.cell(S.row_at(zs,i),1n),S.Exact{})
  +live = Equal.trans(Bool,Nat.is_lt(i,S.rows(zs)),Nat.is_lt(i,S.rows(ys)),True{},
    (%Equal.sym(Nat,S.rows(zs),S.rows(ys),W.stable(S.Exact{},xs,ys,i,zs,False{},same)(F.Count{},{==})) :
      {Nat.is_lt(i,_) == Nat.is_lt(i,S.rows(ys)) : Bool} {==}),O.inside(xs,ys,i,ok,out))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},live) : Success(Rule.graded(Bool.pick(D.Reply,_,r,D.Failed{})))
  graded(r,W.fallthrough(xs,ys,i,zs,same,O.element(xs,ys,i,ok,out,grow)))

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,
          +same: {U.run(S.Exact{},xs,ys,i) == r : X.Reply},good: T.Success(r),+ok: O.Allowed(xs,ys,i),
          +out: {X.outside(i,ys) == False{} : Bool},+grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool}) ->
  Success(Rule.after(S.Exact{},xs,i,r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{True{},_}: Unit{}
    case X.Flagged{False{},+zs}: element(xs,ys,i,zs,same,ok,out,grow)

def select(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+ok: O.Allowed(xs,ys,i),
           +out: {X.outside(i,ys) == False{} : Bool},+grow: {Rule.growing(S.row_at(ys,i)) == b : Bool}) ->
  Success(Bool.pick(Rule.Reply,b,Rule.after(S.Exact{},xs,i,U.run(S.Exact{},xs,ys,i)),Rule.imaged(X.run(S.Exact{},xs,ys,i)))):
  match b:
    case True{}:
      after(xs,ys,i,U.run(S.Exact{},xs,ys,i),{==},R.total(xs,ys,i,O.growing(xs,ys,i,ok,out,grow)),ok,out,grow)
    case False{}: imaged(X.run(S.Exact{},xs,ys,i),T.total(xs,ys,i,O.pick(xs,ys,i,False{},ok,out,grow)))

def branch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+ok: O.Allowed(xs,ys,i),
           +out: {X.outside(i,ys) == b : Bool}) ->
  Success(Bool.pick(Rule.Reply,b,Rule.Staged{0n,ys},
    Bool.pick(Rule.Reply,Nat.is_lt(i,S.rows(ys)),Rule.select(S.Exact{},xs,ys,i),Rule.Failed{}))):
  match b:
    case True{}: Unit{}
    case False{}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},O.inside(xs,ys,i,ok,out)) :
        Success(Bool.pick(Rule.Reply,_,Rule.select(S.Exact{},xs,ys,i),Rule.Failed{}))
      select(xs,ys,i,Rule.growing(S.row_at(ys,i)),ok,out,{==})

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: O.Allowed(xs,ys,i)) ->
  Success(Rule.run(S.Exact{},xs,ys,i)):
  branch(xs,ys,i,X.outside(i,ys),ok,{==})

def observe(+xs: List<&2,List<&2,Nat>>,+v: S.Value,+r: Rule.Reply,good: Success(r),same: {v == Rule.value(xs,r) : S.Value}) ->
  (&n:Nat -> (&ys:List<&2,List<&2,Nat>> -> {v == S.Good{S.Pair{S.Word{n},D.record(xs,ys)}} : S.Value})):
  match r:
    case Rule.Failed{}: match good:
    case Rule.Staged{n,ys}: (n,(ys,same))

def answer(+xs: List<&2,List<&2,Nat>>,+v: S.Value,
           ok: (&n:Nat -> (&ys:List<&2,List<&2,Nat>> -> {v == S.Good{S.Pair{S.Word{n},D.record(xs,ys)}} : S.Value}))) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (n,rest) = ok
  (ys,same) = rest
  (S.Pair{S.Word{n},D.record(xs,ys)},same)
