import Base
import ./LayoutSchedule.bend as J
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Refine.bend as R
import ./Goose.bend as G
import ./SizePlan.bend as P
import ./QueryAgreement.bend as Q
import ./LayoutSource.bend as L

# The Wasm wrapping parameter is immaterial for size classification.
def Run() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: D.Cursor -> @+a: D.Class -> D.Reply

def action(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Run():
  +ys => +i => +a => D.run(s,S.Modulo{m},xs,ys,i,a)

def Call() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+key: Nat -> D.Reply

def trial(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Call():
  +ys => +i => D.run(s,S.Modulo{m},xs,ys,D.At{i},D.Class0{})

def query(+xs: List<&2,List<&2,Nat>>,+m: Nat,sub: Run()) -> Call():
  +ys => +i => D.query(S.Modulo{m},xs,ys,i,+j => +c => sub(ys,j,c))

def step(+xs: List<&2,List<&2,Nat>>,child: Call(),rest: Run()) -> Run():
  +ys => +i => +a =>
    D.visit(xs,ys,i,a,+k => child(ys,k),+out => +j => +c => rest(out,j,c))

def Goal(call: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,m: Nat) -> Data:
  match call:
    case True{}: {trial(s,xs,m) == trial(s,xs,0n) : Call()}
    case False{}: {action(s,xs,m) == action(s,xs,0n) : Run()}

def same(+s: S.Schedule,+call: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat,
         +valid: {J.valid(s,call) == True{} : Bool}) -> Goal(call,s,xs,m):
  match s call:
    case S.NoChild{} True{}: {==}
    case S.Exhausted{} False{}: {==}
    case S.Query{+fields} True{}:
      %same(fields,False{},xs,m,valid) : {query(xs,m,action(fields,xs,m)) == query(xs,0n,_) : Call()}
      {==}
    case S.Visit{+sub,+rest} False{}:
      +a = J.valid(sub,True{})
      +b = J.valid(rest,False{})
      %same(sub,True{},xs,m,J.head(a,b,J.both(a,b,valid))) :
        {step(xs,trial(sub,xs,m),action(rest,xs,m)) == step(xs,_,action(rest,xs,0n)) : Run()}
      %same(rest,False{},xs,m,J.tail(a,b,J.both(a,b,valid))) :
        {step(xs,trial(sub,xs,m),action(rest,xs,m)) == step(xs,trial(sub,xs,m),_) : Run()}
      {==}
    case S.NoChild{} False{}:
      J.absurd(Goal(False{},S.NoChild{},xs,m),J.impossible(valid))
    case S.Exhausted{} True{}:
      J.absurd(Goal(True{},S.Exhausted{},xs,m),J.impossible(valid))
    case S.Query{fields} False{}:
      J.absurd(Goal(False{},S.Query{fields},xs,m),J.impossible(valid))
    case S.Visit{sub,rest} True{}:
      J.absurd(Goal(True{},S.Visit{sub,rest},xs,m),J.impossible(valid))

# A successful size call produces the same receiver for the sizing
# environment. An exact fault need not determine that environment.
def stable(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  R.Refines(D.result(p,xs,ys,i),D.result(S.Modulo{0n},xs,ys,i)):
  match p:
    case S.Exact{}:
      +depth : Nat = 1n+S.rows(ys)
      +links : Nat = 1n+S.rows(xs)
      +body = Q.tree(depth,links)
      +env = P.environment(xs,ys,i,G.EmptyEnv{})
      %L.size(depth,links,S.Exact{},xs,ys,i,G.EmptyEnv{}) :
        R.Refines(_,D.result(S.Modulo{0n},xs,ys,i))
      %L.size(depth,links,S.Modulo{0n},xs,ys,i,G.EmptyEnv{}) :
        R.Refines(G.execute(body,env,S.Exact{}),_)
      R.execute_simulation(body,env,0n)
    case S.Modulo{+m}:
      +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
      %same(s,True{},xs,m,J.schedule(1n+S.rows(ys),1n+S.rows(xs))) :
        R.Refines(D.result(S.Modulo{m},xs,ys,i),D.value(xs,_(ys,i)))
      R.refl(D.result(S.Modulo{m},xs,ys,i))
