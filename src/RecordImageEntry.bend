import Base
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./ChainEntry.bend as E
import ./FrameOwner.bend as M
import ./ByteCallSource.bend as Q
import ./FrameOwnerSafety.bend as O
import ./Goose.bend as G
import ./Requires.bend as R
import ./RecordImageSafety.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z

# The entry condition walks the tail types on the tables as they are
# before the first call.
def part(t: G.Expr,k: Nat) -> G.Expr:
  match t:
    case G.Walk{r,u,v,test,stop,found,step,finish}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def loop(n: Nat) -> G.Expr:
  +t = R.entry()
  G.walk(n,1n,part(t,0n),part(t,1n),part(t,2n),part(t,3n),part(t,4n))

def seen(k: Nat,r: S.Value,v: S.Value) -> S.Value:
  G.execute(part(R.entry(),k),G.Bind{1n,v,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{})

def round(+r: S.Value,+v: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(seen(0n,r,v),S.choose(seen(1n,r,v),S.bit(False{}),S.bind(seen(3n,r,v),next)),S.bit(True{}))

def positive(+high: Bool,+j: Nat,ok: {Cmp.is_ge(Z.order(high,False{},j,13n)) == True{} : Bool}) ->
  {Cmp.is_ge(Z.order(high,False{},j,0n)) == True{} : Bool}:
  match high j:
    case True{} _: O.impossible({False{} == True{} : Bool},ok)
    case False{} 0n: O.impossible({Cmp.is_ge(Nat.cmp(0n,0n)) == True{} : Bool},ok)
    case False{} 1n+k: {==}

def present(+size: Cmp,+here: Bool,+kind: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_lt(size)),S.binary(S.Eq{},S.Exact{},S.within(here,S.word(kind)),S.word(8n)))

def plain(+valid: Bool,+eq: Bool) -> {S.bit(Bool.and(valid,eq)) == S.bit(Bool.not(Bool.or(Bool.not(valid),Bool.not(eq)))) : S.Value}:
  match valid eq:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def reached(+g: Bool,+y: S.Value,+valid: Bool,+eq: Bool,at: {g == True{} : Bool},
            ok: {S.binary(S.And{},S.Exact{},S.bit(g),y) == S.bit(Bool.and(valid,eq)) : S.Value}) ->
  {y == S.bit(Bool.not(Bool.or(Bool.not(valid),Bool.not(eq)))) : S.Value}:
  match g:
    case True{}: Equal.trans(S.Value,y,S.bit(Bool.and(valid,eq)),S.bit(Bool.not(Bool.or(Bool.not(valid),Bool.not(eq)))),ok,plain(valid,eq))
    case False{}: O.impossible({y == S.bit(Bool.not(Bool.or(Bool.not(valid),Bool.not(eq)))) : S.Value},at)

def gated(+c: Cmp,+g: Bool,+y: S.Value,+valid: Bool,+eq: Bool,at: {Cmp.is_ge(c) == True{} : Bool} -> {g == True{} : Bool},
          ok: {S.binary(S.And{},S.Exact{},S.bit(g),y) == S.bit(Bool.and(valid,eq)) : S.Value}) ->
  {S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(c)),y) == S.bit(Bool.not(Bool.or(Cmp.is_lt(c),Bool.or(Bool.not(valid),Bool.not(eq))))) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: reached(g,y,valid,eq,at({==}),ok)
    case GT{}: reached(g,y,valid,eq,at({==}),ok)

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {seen(0n,Q.input(xs,ys),S.word(j)) == S.bit(Bool.not(D.skip(ys,j))) : S.Value}:
  +n = S.rows(ys)
  +kind = D.cell(ys,j,0n)
  +sign = Z.compare(j,0n)
  +size = Z.compare(j,n)
  +here = Nat.is_lt(j,n)
  gated(Z.compare(j,13n),Cmp.is_ge(sign),present(size,here,kind),D.valid(ys,j),Nat.is_eq(kind,8n),positive(Z.high(63n,j),j),
    Equal.trans(S.Value,E.test(sign,size,here,kind),M.record(ys,j),S.bit(O.record(ys,j)),E.same(sign,size,here,kind),O.recorded(ys,j)))

def inner(+valid: Bool,+eq: Bool,+early: Bool,ok: {Bool.not(Bool.or(early,Bool.or(Bool.not(valid),Bool.not(eq)))) == True{} : Bool}) ->
  {Bool.and(valid,eq) == True{} : Bool}:
  match valid eq early:
    case True{} True{} _: {==}
    case _ _ True{}: O.impossible({Bool.and(valid,eq) == True{} : Bool},ok)
    case False{} _ False{}: ok
    case True{} False{} False{}: ok

def inside(+ys: List<&2,List<&2,Nat>>,+j: Nat,ok: {Bool.not(D.skip(ys,j)) == True{} : Bool}) -> {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}:
  O.inside(ys,j,O.truth(O.record(ys,j),inner(D.valid(ys,j),Nat.is_eq(D.cell(ys,j,0n),8n),D.early(j),ok)))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  B.condition(False{},Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,j,1n),D.cell(ys,j,3n),D.cell(ys,j,4n),xs)

def bounds(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Bool:
  F.bounds(xs,j,S.rows(ys),D.cell(ys,j,3n),D.cell(ys,j,4n))

def followed(-P: Type,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,-next: @+v:S.Value -> S.Value,
             here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},
             ok: {S.choose(seen(1n,Q.input(xs,ys),S.word(j)),S.bit(False{}),S.bind(seen(3n,Q.input(xs,ys),S.word(j)),next)) == S.bit(True{}) : S.Value},
             leaf: {bounds(xs,ys,j) == True{} : Bool} -> {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == True{} : Bool} -> P,
             more: {bounds(xs,ys,j) == True{} : Bool} -> {Nat.is_lt(M.tail(ys,j),S.rows(xs)) == True{} : Bool} ->
               {next(S.word(M.after(xs,ys,j))) == S.bit(True{}) : S.Value} -> P) -> P:
  +t = M.tail(ys,j)
  +n = S.rows(xs)
  +a : {S.choose(E.stop(allowed(xs,ys,j),Nat.is_lt(j,S.rows(ys)),t,n),S.bit(False{}),
      S.bind(E.step(xs,Nat.is_lt(j,S.rows(ys)),t),next)) == S.bit(True{}) : S.Value} = ok
  +b : {S.choose(E.stop(allowed(xs,ys,j),True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %here : {S.choose(E.stop(allowed(xs,ys,j),_,t,n),S.bit(False{}),S.bind(E.step(xs,_,t),next)) == S.bit(True{}) : S.Value} a
  c : {S.choose(E.stop(S.bit(bounds(xs,ys,j)),True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %E.bits(False{},Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,j,1n),D.cell(ys,j,3n),D.cell(ys,j,4n),xs) :
      {S.choose(E.stop(_,True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} b
  E.decided(P,bounds(xs,ys,j),Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,n),t,D.cell(xs,t,10n),next,c,leaf,more)

def denied(+b: Bool,ok: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Equal.sym(Bool,True{},False{},ok)

def off(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,skip: {Bool.not(D.skip(ys,j)) == False{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  E.first(D.skip(ys,j),Bool.and(bounds(xs,ys,j),Bool.or(Cmp.is_lt(Z.compare(t,0n)),
    Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j))))),denied(D.skip(ys,j),skip))

def on(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
       e: {bounds(xs,ys,j) == True{} : Bool},
       tail: {Bool.or(Cmp.is_lt(Z.compare(M.tail(ys,j),0n)),Bool.and(Nat.is_lt(M.tail(ys,j),S.rows(xs)),
         F.ready(k,xs,ys,M.after(xs,ys,j)))) == True{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  E.either(D.skip(ys,j),bounds(xs,ys,j),
    Bool.or(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))),e,tail)

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env,
         +rec: {G.lookup(env,0n) == Q.input(xs,ys) : S.Value},+key: {G.lookup(env,1n) == S.word(j) : S.Value},
         ok: {G.execute(loop(n),env,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.ready(n,xs,ys,j) == True{} : Bool}:
  match n:
    case 0n: O.impossible({False{} == True{} : Bool},E.faulted(ok))
    case 1n+ +k:
      +t = M.tail(ys,j)
      +r = Q.input(xs,ys)
      +a : {round(G.lookup(env,0n),G.lookup(env,1n),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} = ok
      +b : {round(r,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} =
        %rec : {round(_,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value}
        %key : {round(G.lookup(env,0n),_,+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} a
      +body = S.choose(seen(1n,r,S.word(j)),S.bit(False{}),
        S.bind(seen(3n,r,S.word(j)),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})))
      c : {S.choose(S.bit(Bool.not(D.skip(ys,j))),body,S.bit(True{})) == S.bit(True{}) : S.Value} =
        %tested(xs,ys,j) : {S.choose(_,body,S.bit(True{})) == S.bit(True{}) : S.Value} b
      E.admitted(Bool.not(D.skip(ys,j)),{F.ready(1n+k,xs,ys,j) == True{} : Bool},body,c,
        no => off(xs,ys,j,k,no),
        yes => rest => followed({F.ready(1n+k,xs,ys,j) == True{} : Bool},xs,ys,j,
          +w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{}),inside(ys,j,yes),rest,
          e => neg => on(xs,ys,j,k,e,E.first(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j))),neg)),
          e => at => go => on(xs,ys,j,k,e,E.either(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)),at,
            walk(k,xs,ys,M.after(xs,ys,j),G.Bind{1n,S.word(M.after(xs,ys,j)),env},rec,{==},go)))))

# The captured condition grants every visit of the walk.
def entry(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          ok: {G.eval(R.entry(),G.Bind{27n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}},S.Exact{}) ==
            S.bit(True{}) : S.Value}) ->
  {F.ready(1n+S.rows(ys),xs,ys,i) == True{} : Bool}:
  +env : G.Env = G.Bind{27n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}}
  walk(1n+S.rows(ys),xs,ys,i,env,{==},{==},ok)
