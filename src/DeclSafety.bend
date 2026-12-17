import Base
import ./Bounds.bend as A
import ./Capture.bend as C
import ./DeclSource.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Cursor32.bend as D
import ./Diverges.bend as V

def Total(result: S.Value) -> Type:
  (&b:Bool -> {S.predicate(result) == Some{b} : Maybe<&2,Bool>})

def outcome(+b: Bool) ->
  {S.predicate(S.choose(S.bit(b),S.bit(True{}),S.bit(False{}))) == Some{b} : Maybe<&2,Bool>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def complete(+inside: Bool, +hit: Bool, +end: S.Value, +out: S.Value, ok: A.Truth(inside),
             witness: N.Together(end,out,S.bit(True{}),S.bit(False{}))) ->
  Total(L.decide(False{},inside,hit,out)):
  match inside hit:
    case False{} _: match ok:
    case True{} True{}: (True{},{==})
    case True{} False{}:
      (j,b,neg,done,eq) = witness
      +v : Bool = b
      +proof : {S.predicate(out) == Some{v} : Maybe<&2,Bool>} =
        %Equal.sym(S.Value,out,S.choose(S.bit(v),S.bit(True{}),S.bit(False{})),eq) :
          {S.predicate(_) == Some{v} : Maybe<&2,Bool>}
        outcome(v)
      (v,proof)

def accepted(+xs: List<&2,List<&2,Nat>>, +inside: Bool, +hit: Bool, +j: Nat,
             valid: A.Truth(inside) & A.Truth(D.path(xs,6n,j))) ->
  Total(L.decide(False{},inside,hit,L.scan(1n+S.rows(xs),xs,j))):
  (in_range,chain) = valid
  +n : Nat = 1n+S.rows(xs)
  +i = D.wide(j)
  complete(inside,hit,S.follow(n,xs,6n,True{},S.Always{},i),L.scan(n,xs,j),in_range,
    N.finite(~L.hit,n,xs,Nil{},6n,True{},Nil{},i,S.bit(True{}),S.bit(False{}),chain))

def check(+negative: Bool, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +hit: Bool, +j: Nat,
          ok: {S.choose(S.bit(negative),S.bit(True{}),D.condition(inside,j,xs,6n)) == S.bit(True{}) : S.Value}) ->
  Total(L.decide(negative,inside,hit,L.scan(1n+S.rows(xs),xs,j))):
  match negative:
    case True{}: (False{},{==})
    case False{}: accepted(xs,inside,hit,j,D.accepted(inside,j,xs,6n,ok))

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat,
          allowed: {G.eval(R.entry(),C.inputs(xs,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&answer:Bool -> {Model.run(xs,i) == Some{answer} : Maybe<&2,Bool>}):
  +row = S.row_at(xs,i)
  %Equal.sym(S.Value,P.start(xs,i),L.result(xs,i),P.agreement(xs,i)) :
    (&answer:Bool -> {S.predicate(_) == Some{answer} : Maybe<&2,Bool>})
  check(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),xs,V.selected(row),S.cell(row,8n),allowed)

def witness(+i: Nat, sign: {Z.high(63n,i) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &j:Nat -> {G.eval(R.entry(),C.inputs(xs,j),S.Exact{}) == S.bit(True{}) : S.Value}):
  +ok : {G.eval(R.entry(),C.inputs(Nil{},i),S.Exact{}) == S.bit(True{}) : S.Value} =
    %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
      {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},i,0n))),S.bit(True{}),
        D.condition(Nat.is_lt(i,0n),0n,Nil{},6n)) == S.bit(True{}) : S.Value}
    {==}
  (Nil{},i,ok)
