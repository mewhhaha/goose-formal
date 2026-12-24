import Base
import ./Capture.bend as T
import ./ComponentRoot.bend as P
import ./Contracts.bend as K
import ./FrameCases.bend as A
import ./FrameGraph.bend as E
import ./FrameOutcome.bend as O
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./RegionCache.bend as C
import ./RegionGraphFrame.bend as H
import ./RegionMagnitude.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as X
import ./TailRule.bend as U
import ./Token.bend as N

# A type that is not negative has a row, and the query accepts it.
def fails(-T: Type,bad: N.Active(S.bit(False{}))) -> T:
  match bad:

def decide(+n: Bool,+in: Bool,+ok: Bool,test: N.Active(S.choose(S.choose(S.invert(S.bit(n)),S.bit(True{}),S.bit(in)),S.bit(ok),S.bit(False{})))) ->
  {Bool.and(Bool.or(Bool.not(n),in),ok) == True{} : Bool}:
  match n in ok:
    case False{} _ True{}: {==}
    case True{} True{} True{}: {==}
    case False{} _ False{}: fails({False{} == True{} : Bool},test)
    case True{} True{} False{}: fails({False{} == True{} : Bool},test)
    case True{} False{} _: fails({False{} == True{} : Bool},test)

def present(+ys: U.Rows(),+i: Nat) -> Bool:
  Bool.or(Bool.not(D.nonnegative(i)),Nat.is_lt(i,S.rows(ys)))

def test(+n: Bool,+in: Bool,+ok: Bool) -> S.Value:
  S.choose(S.choose(S.invert(S.bit(n)),S.bit(True{}),S.bit(in)),S.bit(ok),S.bit(False{}))

# The parts of the condition are compared one at a time.
def signed(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},P.input(xs,ys,i),S.Exact{}) == S.bit(D.nonnegative(i)) : S.Value}:
  {==}

def inside(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(G.Binary{S.Lt{},G.Name{1n},G.Length{G.Member{0n,5n}}},P.input(xs,ys,i),S.Exact{}) == S.bit(Nat.is_lt(i,S.rows(ys))) : S.Value}:
  {==}

def second(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{_,_,x}: x
    case _: G.Abort{}

def ranked() -> G.Expr:
  second(Q.entry())

def framed(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {G.execute(ranked(),P.input(xs,ys,i),S.Exact{}) == S.bit(E.allowed(xs,ys,i)) : S.Value}:
  {==}

def rule(+a: G.Expr,+b: G.Expr,+c: G.Expr) -> G.Expr:
  G.Binary{S.And{},G.Binary{S.Or{},G.Not{a},b},c}

def logic(n: Bool,in: Bool,ok: Bool) ->
  {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.invert(S.bit(n)),S.bit(in)),S.bit(ok)) == test(n,in,ok) : S.Value}:
  match n in ok:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} _: {==}

def spelled(+a: G.Expr,+b: G.Expr,+c: G.Expr,+env: G.Env,+n: Bool,+in: Bool,+ok: Bool,
            x: {G.execute(a,env,S.Exact{}) == S.bit(n) : S.Value},y: {G.execute(b,env,S.Exact{}) == S.bit(in) : S.Value},
            z: {G.execute(c,env,S.Exact{}) == S.bit(ok) : S.Value}) ->
  {G.execute(rule(a,b,c),env,S.Exact{}) == test(n,in,ok) : S.Value}:
  %Equal.sym(S.Value,G.execute(a,env,S.Exact{}),S.bit(n),x) :
    {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.invert(_),G.execute(b,env,S.Exact{})),G.execute(c,env,S.Exact{})) == test(n,in,ok) : S.Value}
  %Equal.sym(S.Value,G.execute(b,env,S.Exact{}),S.bit(in),y) :
    {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.invert(S.bit(n)),_),G.execute(c,env,S.Exact{})) == test(n,in,ok) : S.Value}
  %Equal.sym(S.Value,G.execute(c,env,S.Exact{}),S.bit(ok),z) :
    {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.invert(S.bit(n)),S.bit(in)),_) == test(n,in,ok) : S.Value}
  logic(n,in,ok)

def tested(+v: S.Value,+n: Bool,+in: Bool,+ok: Bool,same: {v == test(n,in,ok) : S.Value},yes: {v == S.bit(True{}) : S.Value}) ->
  {Bool.and(Bool.or(Bool.not(n),in),ok) == True{} : Bool}:
  decide(n,in,ok,N.yes(test(n,in,ok),Equal.trans(S.Value,test(n,in,ok),v,S.bit(True{}),Equal.sym(S.Value,v,test(n,in,ok),same),yes)))

def least() -> G.Expr:
  G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}}

def below() -> G.Expr:
  G.Binary{S.Lt{},G.Name{1n},G.Length{G.Member{0n,5n}}}

def moved(+a: G.Expr,+b: G.Expr,+f: G.Env,+g: G.Env,+v: S.Value,syntax: {b == G.prepare(a,f) : G.Expr},args: {g == f : G.Env},
          ran: {G.eval(a,f,S.Exact{}) == v : S.Value}) -> {G.execute(b,g,S.Exact{}) == v : S.Value}:
  %Equal.sym(G.Expr,b,G.prepare(a,f),syntax) : {G.execute(_,g,S.Exact{}) == v : S.Value}
  %Equal.sym(G.Env,g,f,args) : {G.execute(G.prepare(a,f),_,S.Exact{}) == v : S.Value}
  ran

def written(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) -> {rule(least(),below(),ranked()) == G.prepare(Q.entry(),T.inputs(xs,ys,id)) : G.Expr}:
  {==}

def entered(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,ok: {G.eval(Q.entry(),T.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Bool.and(present(ys,S.bits64(id)),E.allowed(xs,ys,S.bits64(id))) == True{} : Bool}:
  +i = S.bits64(id)
  tested(G.execute(rule(least(),below(),ranked()),P.input(xs,ys,i),S.Exact{}),D.nonnegative(i),Nat.is_lt(i,S.rows(ys)),E.allowed(xs,ys,i),
    spelled(least(),below(),ranked(),P.input(xs,ys,i),D.nonnegative(i),Nat.is_lt(i,S.rows(ys)),E.allowed(xs,ys,i),signed(xs,ys,i),inside(xs,ys,i),framed(xs,ys,i)),
    moved(Q.entry(),rule(least(),below(),ranked()),T.inputs(xs,ys,id),P.input(xs,ys,i),S.bit(True{}),written(xs,ys,id),P.framed(xs,ys,id),ok))

def listed(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {Bool.and(present(ys,S.bits64(id)),E.allowed(xs,ys,S.bits64(id))) == True{} : Bool}) ->
  {present(ys,S.bits64(id)) == True{} : Bool}:
  X.left(present(ys,S.bits64(id)),E.allowed(xs,ys,S.bits64(id)),ok)

def accepted(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {Bool.and(present(ys,S.bits64(id)),E.allowed(xs,ys,S.bits64(id))) == True{} : Bool}) ->
  {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  X.right(present(ys,S.bits64(id)),E.allowed(xs,ys,S.bits64(id)),ok)

# The nested calls of an accepted call meet their own conditions.
def calls(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) == G.eval(T.tree(),T.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  A.joined(G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}),G.eval(T.tree(),T.inputs(xs,ys,id),S.Exact{}),
    P.result(U.Checked{},xs,ys,i),P.result(U.Plain{S.Exact{}},xs,ys,i),P.checked(xs,ys,id,ok),
    Equal.cong(C.Reply,S.Value,r => C.value(xs,R.component(ys,i,r)),A.reply(U.Checked{},xs,ys,i),A.reply(U.Plain{S.Exact{}},xs,ys,i),A.allowed(xs,ys,i,ok)),
    P.source(S.Exact{},xs,ys,id))

def bound(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Nat:
  Nat.add(10n,A.bound(xs,ys,i))

def ten(+xs: U.Rows(),+ys: U.Rows(),+n: Nat) -> O.Outcome(xs,ys,Nat.add(10n,n),C.Width{10n,ys}):
  (H.Start{},M.grow(10n,10n,Nat.add(10n,n),{==},O.before(10n,n)),{==},{==})

def answered(+xs: U.Rows(),+ys: U.Rows(),+n: Nat,+r: C.Reply,+a: Bool,+in: Bool,+t: Bool,ok: {Bool.or(Bool.not(a),in) == True{} : Bool},good: O.Outcome(xs,ys,n,r)) ->
  O.Outcome(xs,ys,Nat.add(10n,n),Bool.pick(C.Reply,a,Bool.pick(C.Reply,in,Bool.pick(C.Reply,t,C.Width{10n,ys},r),C.Failed{}),r)):
  match a in t:
    case False{} _ _: O.raised(xs,ys,n,Nat.add(10n,n),r,O.behind(10n,n),good)
    case True{} True{} True{}: ten(xs,ys,n)
    case True{} True{} False{}: O.raised(xs,ys,n,Nat.add(10n,n),r,O.behind(10n,n),good)
    case True{} False{} _: X.impossible(O.Outcome(xs,ys,Nat.add(10n,n),C.Failed{}),ok)

def total(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+in: {present(ys,i) == True{} : Bool},+ok: {E.allowed(xs,ys,i) == True{} : Bool}) ->
  O.Outcome(xs,ys,bound(xs,ys,i),P.reply(U.Plain{S.Exact{}},xs,ys,i)):
  answered(xs,ys,A.bound(xs,ys,i),A.reply(U.Plain{S.Exact{}},xs,ys,i),D.nonnegative(i),Nat.is_lt(i,S.rows(ys)),R.encoded(S.row_at(ys,i)),in,A.total(xs,ys,i,ok))
