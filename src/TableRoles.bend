import Base
import ./ListLinks.bend as L
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Token.bend as T

# Both tables have the same row layout. Keep the entire first table,
# including unobserved values, alongside the changed second table.
def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Table{xs},S.Field{1n,S.Table{ys},S.EmptyRecord{}}}

def value(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def changed(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,1n,value(xs,i,0n))

def copied(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Atom:
  owner(xs,changed(xs,ys,i))

def result(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  S.Pair{S.Word{value(xs,i,1n)},copied(xs,ys,i)}

def valid(a: Cmp, b: Cmp) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_lt(a)),S.bit(Cmp.is_lt(b)))

def store(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, +v: S.Value) -> S.Value:
  S.seq(v,S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(i),
    S.apply(~S.pair,S.word(1n),v))),S.Good{owner(xs,ys)},1n))

def program(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  store(xs,ys,i,S.within(Nat.is_lt(i,S.rows(xs)),S.word(value(xs,i,0n))))

def across(+ok: Bool, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>) ->
  {S.update(S.within(ok,S.table(zs)),S.Good{owner(xs,ys)},1n) == S.within(ok,S.Good{owner(xs,zs)}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def updated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {store(xs,ys,i,S.word(v)) == S.within(Nat.is_lt(i,S.rows(ys)),S.Good{owner(xs,S.replaced(ys,i,1n,v))}) : S.Value}:
  +zs = S.replaced(ys,i,1n,v)
  +in_range = Nat.is_lt(i,S.rows(ys))
  %Equal.sym(S.Value,S.set_row(ys,i,1n,v),S.within(in_range,S.table(zs)),L.edit(ys,i,1n,v)) :
    {S.update(_,S.Good{owner(xs,ys)},1n) == S.within(in_range,S.Good{owner(xs,zs)}) : S.Value}
  across(in_range,xs,ys,zs)

def normalized(+a: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {store(xs,ys,i,S.within(Cmp.is_lt(a),S.word(v))) ==
   S.within(Cmp.is_lt(a),S.within(Nat.is_lt(i,S.rows(ys)),S.Good{owner(xs,S.replaced(ys,i,1n,v))})) : S.Value}:
  match a:
    case LT{}: updated(xs,ys,i,v)
    case EQ{}: {==}
    case GT{}: {==}

def outcome(a: Cmp, b: Cmp, p: S.Atom) -> S.Value:
  S.within(Cmp.is_lt(a),S.within(Cmp.is_lt(b),S.Good{p}))

def copy_checked(+a: Cmp, +b: Cmp, +p: S.Atom, ok: T.Active(valid(a,b))) ->
  {outcome(a,b,p) == S.Good{p} : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: match ok:
    case LT{} GT{}: match ok:
    case EQ{} _: match ok:
    case GT{} _: match ok:

def copy_machine(+a: Cmp, +b: Cmp, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
                 +zs: List<&2,List<&2,Nat>>) ->
  {S.update(Q.load(1n,a,Q.load(1n,b,S.table(zs))),S.Good{owner(xs,ys)},1n) ==
   outcome(a,b,owner(xs,zs)) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def again(i: Nat, p: S.Value) -> S.Value:
  S.chain(p,+v => S.apply(~S.pair,S.apply(~S.column,S.member(v,0n),
    S.apply(~S.pair,S.word(i),S.word(1n))),v))

def returns(+a: Cmp, +v: Nat, +p: S.Atom) -> S.Value:
  S.apply(~S.pair,S.within(Cmp.is_lt(a),S.word(v)),S.Good{p})

def post(+a: Cmp, b: Cmp, v: Nat, p: S.Atom) -> S.Value:
  S.within(Cmp.is_lt(a),S.within(Cmp.is_lt(b),returns(a,v,p)))

def after(+a: Cmp, +b: Cmp, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {again(i,outcome(a,b,owner(xs,zs))) ==
    S.within(Cmp.is_lt(a),S.within(Cmp.is_lt(b),returns(Nat.cmp(i,S.rows(xs)),value(xs,i,1n),owner(xs,zs)))) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def read_checked(+a: Cmp, +b: Cmp, +v: Nat, +p: S.Atom, ok: T.Active(valid(a,b))) ->
  {post(a,b,v,p) == S.Good{S.Pair{S.Word{v},p}} : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: match ok:
    case LT{} GT{}: match ok:
    case EQ{} _: match ok:
    case GT{} _: match ok:

def read_machine(+a: Cmp, +b: Cmp, +v: Nat, +p: S.Atom) ->
  {Q.load(1n,a,Q.load(1n,b,Q.load(1n,a,S.Good{S.Pair{S.Word{v},p}}))) == post(a,b,v,p) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def copied_form(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {program(xs,ys,i) == outcome(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),copied(xs,ys,i)) : S.Value}:
  normalized(Nat.cmp(i,S.rows(xs)),xs,ys,i,value(xs,i,0n))

def read_form(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {again(i,program(xs,ys,i)) == post(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),value(xs,i,1n),copied(xs,ys,i)) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  %Equal.sym(S.Value,program(xs,ys,i),outcome(a,b,copied(xs,ys,i)),copied_form(xs,ys,i)) :
    {again(i,_) == post(a,b,value(xs,i,1n),copied(xs,ys,i)) : S.Value}
  after(a,b,xs,changed(xs,ys,i),i)

# A skipped call preserves the complete initial receiver. A direct
# return forwards the callee's pair exactly once.
def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, take: Bool, fallback: Nat) -> S.Atom:
  Bool.pick(S.Atom,take,result(xs,ys,i),S.Pair{S.Word{fallback},owner(xs,ys)})

def pre(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  valid(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)))

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {pre(xs,ys,i) == S.bit(True{}) : S.Value}) ->
  {again(i,program(xs,ys,i)) == S.Good{result(xs,ys,i)} : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  %Equal.sym(S.Value,again(i,program(xs,ys,i)),post(a,b,value(xs,i,1n),copied(xs,ys,i)),read_form(xs,ys,i)) :
    {_ == S.Good{result(xs,ys,i)} : S.Value}
  read_checked(a,b,value(xs,i,1n),copied(xs,ys,i),T.yes(valid(a,b),ok))

def lowered(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Q.load(1n,Nat.cmp(i,S.rows(xs)),Q.load(1n,Nat.cmp(i,S.rows(ys)),
    Q.load(1n,Nat.cmp(i,S.rows(xs)),S.Good{result(xs,ys,i)}))) == again(i,program(xs,ys,i)) : S.Value}:
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  %Equal.sym(S.Value,again(i,program(xs,ys,i)),post(a,b,value(xs,i,1n),copied(xs,ys,i)),read_form(xs,ys,i)) :
    {Q.load(1n,a,Q.load(1n,b,Q.load(1n,a,S.Good{result(xs,ys,i)}))) == _ : S.Value}
  read_machine(a,b,value(xs,i,1n),copied(xs,ys,i))

def entered(nested: Bool, +ok: S.Value, +i: Nat, v: S.Value) -> S.Value:
  +call = S.choose(ok,again(i,S.choose(ok,v,S.Fault{})),S.Fault{})
  Bool.pick(S.Value,nested,S.choose(ok,call,S.Fault{}),call)

def required(+nested: Bool, +b: S.Value, +i: Nat, +v: S.Value, ok: {b == S.bit(True{}) : S.Value}) ->
  {entered(nested,b,i,v) == again(i,v) : S.Value}:
  match nested:
    case True{}:
      %Equal.sym(S.Value,b,S.bit(True{}),ok) : {entered(True{},_,i,v) == again(i,v) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,b,S.bit(True{}),ok) : {entered(False{},_,i,v) == again(i,v) : S.Value}
      {==}
