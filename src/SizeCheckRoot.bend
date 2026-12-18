import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./BINDINGS.bend as N
import ./SizeRoot.bend as R
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./Signed.bend as Z

def helper() -> G.Expr:
  K.guard(Q.rules(),N.root_index(),N.root())

def field(+xs: List<&2,List<&2,Nat>>, +kind: S.Value,+d: S.Value) -> S.Value:
  active = R.test(S.binary(S.Eq{},S.Exact{},kind,S.word(8n)),S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)))
  S.binary(S.Or{},S.Exact{},S.invert(active),S.binary(S.Lt{},S.Exact{},d,S.word(S.rows(xs))))

def guard(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,neg: Bool,+inside: Bool) -> S.Value:
  +kind = S.within(inside,S.word(S.cell(row,0n)))
  +d = S.within(inside,S.word(S.cell(row,3n)))
  S.binary(S.Or{},S.Exact{},S.bit(neg),R.test(S.bit(inside),field(xs,kind,d)))

def split(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {R.invoke(helper(),S.Exact{},P.input(xs,ys),i) ==
    S.choose(guard(xs,S.row_at(ys,i),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys))),
      R.invoke(N.root(),S.Exact{},P.input(xs,ys),i),S.Fault{}) : S.Value}:
  {==}

def active(+a: Bool,+b: Bool,+valid: Bool,+root: Bool) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.invert(R.test(S.bit(a),S.bit(b))),S.bit(valid)),
     S.choose(S.bit(Bool.and(a,b)),S.within(valid,S.bit(root)),S.bit(False{})),S.Fault{}) ==
   S.choose(S.bit(Bool.and(a,b)),S.within(valid,S.bit(root)),S.bit(False{})) : S.Value}:
  match a b valid:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def legal(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+inside: Bool) ->
  {S.choose(guard(xs,row,False{},inside),R.result(xs,row,inside),S.Fault{}) ==
   R.result(xs,row,inside) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +d = S.cell(row,3n)
      active(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)))

def same(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {R.invoke(helper(),S.Exact{},P.input(xs,ys),i) == R.invoke(N.root(),S.Exact{},P.input(xs,ys),i) : S.Value}:
  +row = S.row_at(ys,i)
  +in_range = Nat.is_lt(i,S.rows(ys))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +plain = R.invoke(N.root(),S.Exact{},P.input(xs,ys),i)
  +checked = R.invoke(helper(),S.Exact{},P.input(xs,ys),i)
  +test = guard(xs,row,neg,in_range)
  +reads = R.check(xs,ys,i,in_range)
  %Equal.sym(S.Value,checked,S.choose(test,plain,S.Fault{}),split(xs,ys,i)) :
    {_ == plain : S.Value}
  %Equal.sym(S.Value,plain,S.choose(S.bit(neg),S.bit(False{}),reads),R.expand(S.Exact{},xs,ys,i)) :
    {S.choose(test,_,S.Fault{}) == _ : S.Value}
  %Equal.sym(Bool,neg,False{},sign) :
    {S.choose(guard(xs,row,_,in_range),S.choose(S.bit(_),S.bit(False{}),reads),S.Fault{}) ==
      S.choose(S.bit(_),S.bit(False{}),reads) : S.Value}
  %Equal.sym(S.Value,reads,R.result(xs,row,in_range),R.lookup(xs,ys,i,in_range)) :
    {S.choose(guard(xs,row,False{},in_range),_,S.Fault{}) == _ : S.Value}
  legal(xs,row,in_range)

def promote(+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
            +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {R.promote(helper(),S.Exact{},i,D.value(xs,r)) == D.value(xs,D.override(xs,i,r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{+a,+ys}:
      +v = D.value(xs,D.override(xs,i,D.Sized{a,ys}))
      +input = P.input(xs,ys)
      +checked = R.invoke(helper(),S.Exact{},input,i)
      +plain = R.invoke(N.root(),S.Exact{},input,i)
      %Equal.sym(S.Value,checked,plain,same(xs,ys,i,sign)) :
        {R.lift(S.word(D.size(a)),input,_) == v : S.Value}
      R.promote_class(S.Exact{},xs,i,D.Sized{a,ys},sign)
