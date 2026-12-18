import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./BINDINGS.bend as N
import ./SizeMemo.bend as H
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./SizeBounds.bend as B

def setter() -> G.Expr:
  K.guard(Q.rules(),N.setter_index(),K.enforce(N.setter(),Q.rules()))

def call(+r: S.Value,+i: Nat,+v: S.Value) -> S.Value:
  S.seq(r,S.seq(v,G.execute(setter(),G.Bind{N.set_value(),v,G.Bind{N.set_shift(),S.word(0n),
    G.Bind{N.set_id(),S.word(i),G.Bind{N.set_owner(),r,G.EmptyEnv{}}}}},S.Exact{})))

def save(+i: Nat,result: S.Value) -> S.Value:
  S.chain(result,+pair =>
    S.bind(S.second(pair),+r => S.bind(S.first(pair),+c =>
      S.chain(call(r,i,H.encode(S.Exact{},c)),+after => S.apply(~S.pair,c,after)))))

# The check for cc_memo_set2 precedes the one for cc_memo_prepare.
# Both use the length of the receiver returned by the last child.
def apply(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+v: Nat,
          +in_range: Bool,small: Bool) -> S.Value:
  +guard = M.valid(in_range,small)
  first = H.prepare(xs,ys,i,S.cast32(S.Exact{},S.word(i)),in_range)
  S.choose(guard,I.after(S.choose(guard,first,S.Fault{}),i,0n,v),S.Fault{})

def split(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+v: Nat) ->
  {call(P.input(xs,ys),i,S.word(v)) == apply(xs,ys,i,v,Nat.is_lt(i,S.rows(ys)),B.small(i)) : S.Value}:
  {==}

def same(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+v: Nat,+inside: Bool) ->
  {apply(xs,ys,i,v,inside,True{}) ==
    I.after(H.prepare(xs,ys,i,S.cast32(S.Exact{},S.word(i)),inside),i,0n,v) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def setter_call(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,+v: Nat,
                ok: {B.small(i) == True{} : Bool}) ->
  {call(P.input(xs,ys),i,S.word(v)) == H.call(S.Exact{},P.input(xs,ys),i,S.word(v)) : S.Value}:
  +bound = Nat.is_lt(i,S.rows(ys))
  +tag = S.cast32(S.Exact{},S.word(i))
  +r = P.input(xs,ys)
  +plain = H.call(S.Exact{},r,i,S.word(v))
  %Equal.sym(S.Value,call(r,i,S.word(v)),apply(xs,ys,i,v,bound,B.small(i)),split(xs,ys,i,v)) :
    {_ == plain : S.Value}
  %Equal.sym(Bool,B.small(i),True{},ok) :
    {apply(xs,ys,i,v,bound,_) == plain : S.Value}
  %Equal.sym(S.Value,plain,I.after(H.prepare(xs,ys,i,tag,bound),i,0n,v),H.expand(S.Exact{},xs,ys,i,v)) :
    {apply(xs,ys,i,v,bound,True{}) == _ : S.Value}
  same(xs,ys,i,v,bound)

def commit(+xs: List<&2,List<&2,Nat>>, +i: Nat,+r: D.Reply,+small: {B.small(i) == True{} : Bool}) ->
  {save(i,D.value(xs,r)) == D.value(xs,D.write(i,r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{+c,+ys}:
      +p = P.input(xs,ys)
      +a = S.word(D.size(c))
      +v : Nat = 1n+D.size(c)
      +old : D.Reply = D.Sized{c,ys}
      +goal = D.value(xs,D.write(i,old))
      %Equal.sym(S.Value,H.encode(S.Exact{},a),S.word(v),H.plus(S.Exact{},c)) :
        {S.chain(call(p,i,_),+after => S.apply(~S.pair,a,after)) == goal : S.Value}
      %Equal.sym(S.Value,call(p,i,S.word(v)),H.call(S.Exact{},p,i,S.word(v)),setter_call(xs,ys,i,v,small)) :
        {S.chain(_,+after => S.apply(~S.pair,a,after)) == goal : S.Value}
      %H.plus(S.Exact{},c) :
        {S.chain(H.call(S.Exact{},p,i,_),+after => S.apply(~S.pair,a,after)) == goal : S.Value}
      H.commit(S.Exact{},xs,i,old,B.width(i,small))
