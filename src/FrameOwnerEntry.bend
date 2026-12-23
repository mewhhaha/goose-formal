import Base
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./ChainEntry.bend as E
import ./FrameOwner.bend as M
import ./ByteCallSource.bend as Q
import ./FrameOwnerSafety.bend as F
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The entry condition walks the same chain, on the tables as they are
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

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {seen(0n,Q.input(xs,ys),S.word(j)) == S.bit(F.record(ys,j)) : S.Value}:
  +n = S.rows(ys)
  Equal.trans(S.Value,seen(0n,Q.input(xs,ys),S.word(j)),M.record(ys,j),S.bit(F.record(ys,j)),
    E.same(Z.compare(j,0n),Z.compare(j,n),Nat.is_lt(j,n),D.cell(ys,j,0n)),F.recorded(ys,j))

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
  +a : {S.choose(E.stop(B.allowed(xs,ys,j),Nat.is_lt(j,S.rows(ys)),t,n),S.bit(False{}),
      S.bind(E.step(xs,Nat.is_lt(j,S.rows(ys)),t),next)) == S.bit(True{}) : S.Value} = ok
  +b : {S.choose(E.stop(B.allowed(xs,ys,j),True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %here : {S.choose(E.stop(B.allowed(xs,ys,j),_,t,n),S.bit(False{}),S.bind(E.step(xs,_,t),next)) == S.bit(True{}) : S.Value} a
  c : {S.choose(E.stop(S.bit(bounds(xs,ys,j)),True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} =
    %E.bits(D.early(j),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,j,1n),D.cell(ys,j,3n),D.cell(ys,j,4n),xs) :
      {S.choose(E.stop(_,True{},t,n),S.bit(False{}),S.bind(E.step(xs,True{},t),next)) == S.bit(True{}) : S.Value} b
  E.decided(P,bounds(xs,ys,j),Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,n),t,D.cell(xs,t,10n),next,c,leaf,more)

def off(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,rec: {F.record(ys,j) == False{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  %Equal.sym(Bool,F.record(ys,j),False{},rec) :
    {Bool.or(Bool.not(_),Bool.and(bounds(xs,ys,j),Bool.or(Cmp.is_lt(Z.compare(t,0n)),
      Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))))) == True{} : Bool}
  {==}

def settled(+b: Bool) -> {Bool.or(Bool.not(b),True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def on(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
       e: {bounds(xs,ys,j) == True{} : Bool},
       tail: {Bool.or(Cmp.is_lt(Z.compare(M.tail(ys,j),0n)),Bool.and(Nat.is_lt(M.tail(ys,j),S.rows(xs)),
         F.ready(k,xs,ys,M.after(xs,ys,j)))) == True{} : Bool}) ->
  {F.ready(1n+k,xs,ys,j) == True{} : Bool}:
  +t = M.tail(ys,j)
  %Equal.sym(Bool,bounds(xs,ys,j),True{},e) :
    {Bool.or(Bool.not(F.record(ys,j)),Bool.and(_,Bool.or(Cmp.is_lt(Z.compare(t,0n)),
      Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))))) == True{} : Bool}
  %Equal.sym(Bool,Bool.or(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)))),True{},tail) :
    {Bool.or(Bool.not(F.record(ys,j)),_) == True{} : Bool}
  settled(F.record(ys,j))

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env,
         +rec: {G.lookup(env,0n) == Q.input(xs,ys) : S.Value},+key: {G.lookup(env,1n) == S.word(j) : S.Value},
         ok: {G.execute(loop(n),env,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {F.ready(n,xs,ys,j) == True{} : Bool}:
  match n:
    case 0n: F.impossible({False{} == True{} : Bool},E.faulted(ok))
    case 1n+ +k:
      +t = M.tail(ys,j)
      +r = Q.input(xs,ys)
      +a : {round(G.lookup(env,0n),G.lookup(env,1n),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} = ok
      +b : {round(r,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} =
        %rec : {round(_,S.word(j),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value}
        %key : {round(G.lookup(env,0n),_,+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})) == S.bit(True{}) : S.Value} a
      +body = S.choose(seen(1n,r,S.word(j)),S.bit(False{}),
        S.bind(seen(3n,r,S.word(j)),+w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{})))
      c : {S.choose(S.bit(F.record(ys,j)),body,S.bit(True{})) == S.bit(True{}) : S.Value} =
        %tested(xs,ys,j) : {S.choose(_,body,S.bit(True{})) == S.bit(True{}) : S.Value} b
      E.admitted(F.record(ys,j),{F.ready(1n+k,xs,ys,j) == True{} : Bool},body,c,
        no => off(xs,ys,j,k,no),
        yes => rest => followed({F.ready(1n+k,xs,ys,j) == True{} : Bool},xs,ys,j,
          +w => G.execute(loop(k),G.Bind{1n,w,env},S.Exact{}),F.inside(ys,j,F.truth(F.record(ys,j),yes)),rest,
          e => neg => on(xs,ys,j,k,e,E.first(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j))),neg)),
          e => at => go => on(xs,ys,j,k,e,E.either(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),F.ready(k,xs,ys,M.after(xs,ys,j)),at,
            walk(k,xs,ys,M.after(xs,ys,j),G.Bind{1n,S.word(M.after(xs,ys,j)),env},rec,{==},go)))))

# The captured condition grants every visit of the walk.
def entry(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          ok: {G.eval(R.entry(),G.Bind{28n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}},S.Exact{}) ==
            S.bit(True{}) : S.Value}) ->
  {F.ready(1n+S.rows(xs),xs,ys,i) == True{} : Bool}:
  +env : G.Env = G.Bind{28n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}}
  walk(1n+S.rows(xs),xs,ys,i,env,{==},{==},ok)
