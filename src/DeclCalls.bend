import Base
import ./Semantics.bend as S
import ./Refine.bend as Ref
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as R
import ./WalkAgreement.bend as A
import ./Cursor32.bend as D
import ./Capture.bend as C
import ./DeclSource.bend as P

def guarded() -> G.Expr:
  A.part(K.enforce(L.body(),R.rules()),1n)

def checked(n: Nat) -> G.Expr:
  G.walk(n,L.slot(),A.body(0n),guarded(),A.body(2n),A.body(3n),A.body(4n))

def valid(neg: Bool, inside: Bool) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.bit(inside))

def test(+neg: Bool, +inside: Bool, +row: List<&2,Nat>) ->
  {S.choose(valid(neg,inside),P.raw(neg,S.within(inside,S.Good{S.Row{row}})),S.Fault{}) ==
   P.raw(neg,S.within(inside,S.Good{S.Row{row}})) : S.Value}:
  match neg inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: {==}

def call(+p: S.Value, +v: S.Value) -> S.Value:
  S.seq(p,S.seq(v,S.choose(
    S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),
      S.binary(S.Lt{},S.Exact{},v,S.length(S.member(p,4n)))),
    P.raw_value(S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.apply(~S.index,S.member(p,4n),v)),S.Fault{})))

def narrow(+xs: List<&2,List<&2,Nat>>, +v: S.Value) ->
  {call(P.program(xs),S.widen32(v)) == Model.callee0(P.program(xs),S.widen32(v)) : S.Value}:
  match v:
    case S.Good{S.Word{j}}:
      +i = D.wide(j)
      test(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i))
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}
    case S.Fault{}: {==}

def guard(+env: G.Env, +v: S.Value, +xs: List<&2,List<&2,Nat>>,
          ok: {G.lookup(env,0n) == P.program(xs) : S.Value}) ->
  {G.execute(guarded(),G.Bind{7n,v,env},S.Exact{}) ==
   G.execute(A.body(1n),G.Bind{7n,v,env},S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.lookup(env,0n),P.program(xs),ok) :
    {call(_,S.widen32(v)) == Model.callee0(_,S.widen32(v)) : S.Value}
  narrow(xs,v)

def use(-P: Type, -Q: Type, both: P & P, f: P -> P -> Q) -> Q:
  (a,b) = both
  f(a,b)

def equal(n: Nat, +env: G.Env, +v: S.Value, +xs: List<&2,List<&2,Nat>>,
          ok: {G.lookup(env,0n) == P.program(xs) : S.Value}) ->
  {G.execute(checked(n),G.Bind{7n,v,env},S.Exact{}) ==
   G.execute(A.loop(n),G.Bind{7n,v,env},S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +scope : G.Env = G.Bind{7n,v,env}
      +step = A.read(env,v)
      +next : G.Env = G.Bind{7n,step,scope}
      use({G.lookup(env,0n) == P.program(xs) : S.Value},
        {G.execute(checked(1n+k),scope,S.Exact{}) == G.execute(A.loop(1n+k),scope,S.Exact{}) : S.Value},
        Ref.duplicate(S.Value,G.lookup(env,0n),P.program(xs),ok),
        once => more =>
      %equal(k,scope,step,xs,more) :
        {G.execute(checked(1n+k),scope,S.Exact{}) == A.round(env,v,_) : S.Value}
      %guard(env,v,xs,once) :
        {G.execute(checked(1n+k),scope,S.Exact{}) ==
          S.choose(G.execute(A.body(0n),scope,S.Exact{}),
            S.choose(_,S.bit(True{}),S.seq(step,G.execute(checked(k),next,S.Exact{}))),S.bit(False{})) : S.Value}
      {==})

def calls(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,i),S.Exact{}) ==
   G.eval(C.tree(),C.inputs(xs,i),S.Exact{}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +env = P.scope(xs,i)
  +first = S.member(P.read(xs,i),8n)
  +scope : G.Env = G.Bind{7n,first,env}
  +lhs = G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,i),S.Exact{})
  +neg = Cmp.is_lt(Z.compare(i,0n))
  %equal(n,env,first,xs,{==}) :
    {lhs == P.rest(xs,i,_) : S.Value}
  %test(neg,Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i)) :
    {lhs == S.choose(S.bit(neg),S.bit(False{}),S.seq(P.read(xs,i),
      S.choose(_,S.bit(True{}),S.seq(first,G.execute(checked(n),scope,S.Exact{}))))) : S.Value}
  {==}
