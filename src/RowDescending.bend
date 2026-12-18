import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Goose.bend as G
import ./LAWS.bend as L
import ./RowMatch.bend as F
import ./RowRead.bend as Read
import ./RowWalk.bend as Walk

# Select either the captured walk or the extracted scan. Their
# local bindings differ because the checked condition and result
# each carry their own immutable read.
def code(t: G.Expr, +e: G.Env, +v: S.Value, row: S.Value, p: S.Policy) -> S.Value:
  match t:
    case G.Let{s,dec,G.Let{k,load,action}}:
      G.execute(action,G.Bind{k,row,G.Bind{s,v,e}},p)
    case _: S.Fault{}

def inspect(raw: Bool, +v: S.Value, +row: S.Value, test: S.Value, hit: S.Value, tail: S.Value) -> S.Value:
  match raw:
    case True{}:
      S.choose(S.seq(v,S.seq(row,test)),S.seq(v,S.seq(row,hit)),S.seq(v,tail))
    case False{}:
      S.seq(v,S.seq(row,S.choose(test,hit,tail)))

def use(raw: Bool, +p: S.Policy, +r: S.Value, x: S.Value, y: S.Value,
        +v: S.Value, +row: S.Value, tail: S.Value) -> S.Value:
  +e : G.Env = G.Bind{2n,y,G.Bind{1n,x,G.Bind{0n,r,G.EmptyEnv{}}}}
  inspect(raw,v,row,code(Walk.code(1n),e,v,row,p),code(Walk.code(2n),e,v,row,p),tail)

def turn(raw: Bool, +p: S.Policy, +r: S.Value, x: S.Value, y: S.Value,
         +v: S.Value, tail: S.Value) -> S.Value:
  row = S.apply(~S.index,S.member(r,15n),v)
  use(raw,p,r,x,y,v,row,tail)

def policy(raw: Bool, p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def trace(raw: Bool, n: Nat, e: G.Env, v: S.Value, p: S.Policy) -> S.Value:
  match raw:
    case True{}: Walk.eval(n,e,v,p)
    case False{}: L.scan(n,e,v)

def entry(+raw: Bool, +k: Nat, +e: G.Env, +p: S.Policy, +i: Nat, sign: Bool, +v: S.Value) -> S.Value:
  +rest = trace(raw,1n+k,Walk.push(S.word(i),e),v,p)
  S.choose(S.bit(Cmp.is_gt(Z.order(sign,False{},i,0n))),
    turn(raw,policy(raw,p),G.lookup(e,0n),G.lookup(e,1n),L.ordinal(e),v,rest),
    S.boundary(True{},0n))

def one(+raw: Bool, +k: Nat, +e: G.Env, +p: S.Policy, +i: Nat) ->
  {trace(raw,2n+k,e,S.word(i),p) ==
   entry(raw,k,e,p,i,Z.high(63n,i),S.calculate_at(63n,S.Minus{},False{},policy(raw,p),S.word(i),S.word(1n))) : S.Value}:
  match raw p:
    case False{} _: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def choose(+raw: Bool, +p: S.Policy, +r: S.Value, +x: Nat, +y: Nat,
           +i: Nat, +row: List<&2,Nat>, +tail: S.Value) ->
  {use(raw,p,r,S.word(x),S.word(y),S.word(i),S.Good{S.Row{row}},tail) ==
   Read.read(L.find(x,y),False{},True{},row,tail) : S.Value}:
  match raw p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def loaded(+raw: Bool, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
           +i: Nat, +tail: S.Value, inside: Z.Below(i,S.rows(xs))) ->
  {turn(raw,p,L.owner(xs),S.word(x),S.word(y),S.word(i),tail) ==
   F.decide(L.find(x,y),S.row_at(xs,i),tail) : S.Value}:
  +q = L.find(x,y)
  +row = S.row_at(xs,i)
  %Equal.sym(Cmp,Nat.cmp(i,S.rows(xs)),LT{},O.less(i,S.rows(xs),inside)) :
    {use(raw,p,L.owner(xs),S.word(x),S.word(y),S.word(i),Read.item(Cmp.is_lt(_),row),tail) ==
     F.decide(q,row,tail) : S.Value}
  %Read.local(q,True{},row,tail) :
    {use(raw,p,L.owner(xs),S.word(x),S.word(y),S.word(i),S.Good{S.Row{row}},tail) == _ : S.Value}
  choose(raw,p,L.owner(xs),x,y,i,row,tail)
