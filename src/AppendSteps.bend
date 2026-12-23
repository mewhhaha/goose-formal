import Base
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./Parts.bend as Parts
import ./Semantics.bend as S

# A captured body that rebinds its output at every append. Each step is
# one expression, together with the bytes it is known to append.
type Steps is Data:
  LastStep{run: G.Expr, bytes: List<&2,Nat>}
  MoreSteps{run: G.Expr, bytes: List<&2,Nat>, next: Steps}
  # A step that appends a name and its number.
  NameStep{run: G.Expr, bytes: List<&2,Nat>, word: List<&2,Nat>, next: Steps}

def build(+slot: Nat,steps: Steps) -> G.Expr:
  match steps:
    case LastStep{run,bytes}: run
    case MoreSteps{run,bytes,next}: G.Let{slot,run,build(slot,next)}
    case NameStep{run,bytes,word,next}: G.Let{slot,run,build(slot,next)}

def wrote(steps: Steps) -> List<&2,Nat>:
  match steps:
    case LastStep{run,bytes}: bytes
    case MoreSteps{run,bytes,next}: S.concat(bytes,wrote(next))
    case NameStep{run,bytes,word,next}: S.concat(bytes,S.concat(word,wrote(next)))

def at(+slot: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+env: G.Env) -> G.Env:
  G.Bind{slot,P.result(xs,ys),env}

# Every step appends its bytes, whatever was written before it.
def Runs(+slot: Nat,steps: Steps,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+env: G.Env) -> Type:
  match steps:
    case LastStep{+run,+bytes}:
      {G.execute(run,at(slot,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,bytes)) : S.Value}
    case MoreSteps{+run,+bytes,+next}:
      {G.execute(run,at(slot,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,bytes)) : S.Value} &
        Runs(slot,next,xs,S.concat(ys,bytes),at(slot,xs,ys,env))
    case NameStep{+run,+bytes,+word,+next}:
      {G.execute(run,at(slot,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,S.concat(bytes,word))) : S.Value} &
        Runs(slot,next,xs,S.concat(ys,S.concat(bytes,word)),at(slot,xs,ys,env))

# A call and any other expression are bound in different ways. The two
# agree once the value is known.
def known(+call: Bool,+a: S.Atom,+slot: Nat,+rest: G.Expr,+env: G.Env,+goal: S.Value,
          later: {G.execute(rest,G.Bind{slot,S.Good{a},env},S.Exact{}) == goal : S.Value}) ->
  {S.stage(call,S.Good{a},+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == goal : S.Value}:
  match call:
    case True{}: later
    case False{}: later

def continued(+call: Bool,+first: S.Value,+a: S.Atom,+slot: Nat,+rest: G.Expr,+env: G.Env,+goal: S.Value,
              done: {first == S.Good{a} : S.Value},
              later: {G.execute(rest,G.Bind{slot,S.Good{a},env},S.Exact{}) == goal : S.Value}) ->
  {S.stage(call,first,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == goal : S.Value}:
  %Equal.sym(S.Value,first,S.Good{a},done) :
    {S.stage(call,_,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) == goal : S.Value}
  known(call,a,slot,rest,env,goal,later)

law performed:
  for +steps: Steps
  for +slot: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +env: G.Env
  for ok: Runs(slot,steps,xs,ys,env)
  {G.execute(build(slot,steps),at(slot,xs,ys,env),S.Exact{}) == P.result(xs,S.concat(ys,wrote(steps))) : S.Value}

def performed(steps,slot,xs,ys,env,ok):
  match steps ok:
    case LastStep{+run,+bytes} ok: ok
    case MoreSteps{+run,+bytes,+next} ok:
      (first,later) = ok
      +here = at(slot,xs,ys,env)
      %Parts.assoc(ys,bytes,wrote(next)) :
        {G.execute(build(slot,MoreSteps{run,bytes,next}),here,S.Exact{}) == P.result(xs,_) : S.Value}
      continued(G.replaces(slot,run),G.execute(run,here,S.Exact{}),S.Buffer{xs,S.concat(ys,bytes)},slot,build(slot,next),here,
        P.result(xs,S.concat(S.concat(ys,bytes),wrote(next))),first,performed(next,slot,xs,S.concat(ys,bytes),here,later))
    case NameStep{+run,+bytes,+word,+next} ok:
      (first,later) = ok
      +here = at(slot,xs,ys,env)
      +both = S.concat(bytes,word)
      %Parts.assoc(bytes,word,wrote(next)) :
        {G.execute(build(slot,NameStep{run,bytes,word,next}),here,S.Exact{}) == P.result(xs,S.concat(ys,_)) : S.Value}
      %Parts.assoc(ys,both,wrote(next)) :
        {G.execute(build(slot,NameStep{run,bytes,word,next}),here,S.Exact{}) == P.result(xs,_) : S.Value}
      continued(G.replaces(slot,run),G.execute(run,here,S.Exact{}),S.Buffer{xs,S.concat(ys,both)},slot,build(slot,next),here,
        P.result(xs,S.concat(S.concat(ys,both),wrote(next))),first,performed(next,slot,xs,S.concat(ys,both),here,later))

# Join the parts of a proof that evaluates a whole captured body.
def prepared(+e: G.Expr,+f: G.Expr,+inputs: G.Env,+policy: S.Policy,same: {G.prepare(e,inputs) == f : G.Expr}) ->
  {G.eval(e,inputs,policy) == G.execute(f,inputs,policy) : S.Value}:
  %same : {G.execute(G.prepare(e,inputs),inputs,policy) == G.execute(_,inputs,policy) : S.Value}
  {==}

# Compare two environments without running the program in either.
def moved(+e: G.Expr,+from: G.Env,+to: G.Env,+policy: S.Policy,+out: S.Value,
          same: {from == to : G.Env},ok: {G.eval(e,from,policy) == out : S.Value}) ->
  {G.eval(e,to,policy) == out : S.Value}:
  %same : {G.eval(e,_,policy) == out : S.Value}
  ok
