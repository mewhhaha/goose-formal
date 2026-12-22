import Base
import ./GuardEntry.bend as E
import ./GuardRule.bend as H
import ./ImageTypeRule.bend as X
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizePlan.bend as P

def Call() -> Type:
  @+element: S.Value -> S.Value

# The caller has three reads. The signed test protects the first one,
# and only the growing-array path enters the child with the element.
def branch(+negative: Bool,+inside: Bool,+row: List<&2,Nat>,owner: S.Value,call: Call()) -> S.Value:
  +kind = S.within(inside,S.word(S.cell(row,0n)))
  +mode = S.within(inside,S.word(S.cell(row,9n)))
  +key = S.within(inside,S.word(S.cell(row,1n)))
  S.choose(E.either(E.either(S.bit(negative),S.binary(S.Ne{},S.Exact{},kind,S.word(5n))),
    S.binary(S.Ne{},S.Exact{},mode,S.word(3n))),S.apply(~S.pair,S.bit(False{}),owner),call(key))

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,call: Call()) -> S.Value:
  branch(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),P.input(xs,ys),call)

def selected(+a: Bool,+b: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +answer: S.Value,+reply: X.Reply,
             correct: @kind: {a == False{} : Bool} -> @mode: {b == False{} : Bool} ->
               {answer == X.value(xs,reply) : S.Value}) ->
  {S.choose(E.either(S.bit(a),S.bit(b)),S.apply(~S.pair,S.bit(False{}),P.input(xs,ys)),answer) ==
   X.value(xs,Bool.pick(X.Reply,a,X.Flagged{False{},ys},
     Bool.pick(X.Reply,b,X.Flagged{False{},ys},reply))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: correct({==},{==})

def split(+negative: Bool,+inside: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +row: List<&2,Nat>,call: Call(),
          correct: @sign: {negative == False{} : Bool} -> @live: {inside == True{} : Bool} ->
            @kind: {Nat.is_ne(S.cell(row,0n),5n) == False{} : Bool} ->
            @mode: {Nat.is_ne(S.cell(row,9n),3n) == False{} : Bool} ->
              {call(S.word(S.cell(row,1n))) == H.result(p,xs,ys,S.cell(row,1n)) : S.Value}) ->
  {branch(negative,inside,row,P.input(xs,ys),call) ==
   X.value(xs,Bool.pick(X.Reply,negative,X.Flagged{False{},ys},
     Bool.pick(X.Reply,inside,R.select(p,xs,ys,row),X.Failed{}))) : S.Value}:
  match negative inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}:
      selected(Nat.is_ne(S.cell(row,0n),5n),Nat.is_ne(S.cell(row,9n),3n),xs,ys,
        call(S.word(S.cell(row,1n))),H.run(p,xs,ys,S.cell(row,1n)),correct({==},{==}))

def agree(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,call: Call(),
          correct: @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
            @live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
            @kind: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool} ->
            @mode: {Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n) == False{} : Bool} ->
              {call(S.word(S.cell(S.row_at(ys,i),1n))) == H.result(p,xs,ys,S.cell(S.row_at(ys,i),1n)) : S.Value}) ->
  {run(xs,ys,i,call) == R.result(p,xs,ys,i) : S.Value}:
  split(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),p,xs,ys,S.row_at(ys,i),call,correct)
