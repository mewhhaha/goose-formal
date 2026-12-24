import Base
import ./ArrayRef.bend as A
import ./ArrayRefEntry.bend as Y
import ./ArrayRefModel.bend as M
import ./ArrayRefSource.bend as R
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as L
import ./Model.bend as Model
import ./BINDINGS.bend as N
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./SearchCounterModel.bend as Z
import ./Semantics.bend as S

def inputs(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+id: Nat) ->
  {C.inputs(xs,ys,os,serial,t,value,id) == R.input(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,value)) : G.Env}:
  {==}

def tree() -> {C.tree() == R.program() : G.Expr}:
  {==}

# The value of both the model and the source under the exact policy.
def both(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  A.selected(X.run(S.Exact{},xs,ys,i),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x)))

def modelled(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+id: Nat) ->
  {Model.run(xs,ys,os,serial,t,value,id) == M.after(N.model(xs,ys,id),os,B.low(64n,serial),t,B.low(64n,value)) : S.Value}:
  {==}

def runs(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat) ->
  {Model.run(xs,ys,os,serial,t,word,id) == both(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)) : S.Value}:
  Equal.trans(S.Value,Model.run(xs,ys,os,serial,t,word,id),M.after(N.model(xs,ys,id),os,B.low(64n,serial),t,B.low(64n,word)),both(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),
    modelled(xs,ys,os,serial,t,word,id),M.model(xs,ys,id,os,B.low(64n,serial),t,B.low(64n,word),P.masked(64n,serial),P.masked(64n,word)))

def sourced(+e: G.Expr,+env: G.Env,+f: G.Expr,+scope: G.Env,+k: S.Policy,+v: S.Value,same: {e == f : G.Expr},args: {env == scope : G.Env},
            run: {G.eval(f,scope,k) == v : S.Value}) -> {G.eval(e,env,k) == v : S.Value}:
  %Equal.sym(G.Expr,e,f,same) : {G.eval(_,env,k) == v : S.Value}
  %Equal.sym(G.Env,env,scope,args) : {G.eval(f,_,k) == v : S.Value}
  run

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat) ->
  {Model.run(xs,ys,os,serial,t,word,id) == G.eval(C.tree(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.run(xs,ys,os,serial,t,word,id),both(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),G.eval(C.tree(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}),
    runs(xs,ys,os,serial,t,word,id),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}),both(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),
      sourced(C.tree(),C.inputs(xs,ys,os,serial,t,word,id),R.program(),R.input(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),S.Exact{},both(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),
        tree(),inputs(xs,ys,os,serial,t,word,id),R.exact(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word),P.masked(64n,serial),P.masked(64n,word)))))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat) ->
  {G.eval(Requires.entry(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}) == Y.admits(xs,ys,B.low(64n,id),os,B.low(64n,serial),t) : S.Value}:
  {==}

def admitted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat,
             ok: {G.eval(Requires.entry(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Y.admits(xs,ys,B.low(64n,id),os,B.low(64n,serial),t) == S.bit(True{}) : S.Value}:
  %allowed(xs,ys,os,serial,t,word,id) : {_ == S.bit(True{}) : S.Value}
  ok

# Under the condition both writers have a value.
def settled(+b: Bool,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+a: S.Atom,+v: S.Value,+c: S.Atom,yes: {b == True{} : Bool},done: {v == S.Good{c} : S.Value}) ->
  {A.selected(r,xs,A.fits(b,a),v) == A.selected(r,xs,S.Good{a},S.Good{c}) : S.Value}:
  %Equal.sym(Bool,b,True{},yes) : {A.selected(r,xs,A.fits(_,a),v) == A.selected(r,xs,S.Good{a},S.Good{c}) : S.Value}
  %Equal.sym(S.Value,v,S.Good{c},done) : {A.selected(r,xs,S.Good{a},_) == A.selected(r,xs,S.Good{a},S.Good{c}) : S.Value}
  {==}

def refers(+run: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
           +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},same: {run == both(xs,ys,i,os,n,t,x) : S.Value},
           +yes: {Z.allowed(os,n,t) == S.bit(True{}) : S.Value}) ->
  {run == A.selected(X.run(S.Exact{},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},S.Good{Q.outcome(Q.found(t,x),os,n,t,x)}) : S.Value}:
  Equal.trans(S.Value,run,both(xs,ys,i,os,n,t,x),A.selected(X.run(S.Exact{},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},S.Good{Q.outcome(Q.found(t,x),os,n,t,x)}),same,
    settled(S.safe(S.Plus{},63n,n,1n),X.run(S.Exact{},xs,ys,i),xs,A.stored(os,n,t,x),N.answer(Q.entry(os,n,t),S.word(x)),Q.outcome(Q.found(t,x),os,n,t,x),
      Y.grows(os,n,t,yes),Z.referred(os,n,t,x,fn,fx,yes)))

def referred(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat,
             +ok: {G.eval(Requires.entry(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Model.run(xs,ys,os,serial,t,word,id) == A.selected(X.run(S.Exact{},xs,ys,B.low(64n,id)),xs,S.Good{A.stored(os,B.low(64n,serial),t,B.low(64n,word))},S.Good{Q.outcome(Q.found(t,B.low(64n,word)),os,B.low(64n,serial),t,B.low(64n,word))}) : S.Value}:
  refers(Model.run(xs,ys,os,serial,t,word,id),xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word),P.masked(64n,serial),P.masked(64n,word),
    runs(xs,ys,os,serial,t,word,id),Y.writes(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,admitted(xs,ys,os,serial,t,word,id,ok)))

def L.refer(nodes,types,out,serial,channels,value,id,ok):
  referred(nodes,types,out,serial,channels,value,id,ok)

def answered(+v: S.Value,+w: S.Value,same: {v == w : S.Value},ok: Y.Answer(w)) -> Y.Answer(v):
  (a,done) = ok
  (a,Equal.trans(S.Value,v,w,S.Good{a},same,done))

def succeeds(+run: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
             same: {run == A.selected(X.run(S.Exact{},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},S.Good{Q.outcome(Q.found(t,x),os,n,t,x)}) : S.Value},
             ok: {Y.admits(xs,ys,i,os,n,t) == S.bit(True{}) : S.Value}) -> Y.Answer(run):
  answered(run,A.selected(X.run(S.Exact{},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},S.Good{Q.outcome(Q.found(t,x),os,n,t,x)}),same,
    Y.total(X.run(S.Exact{},xs,ys,i),xs,A.stored(os,n,t,x),Q.outcome(Q.found(t,x),os,n,t,x),
      T.total(xs,ys,i,Y.image(xs,ys,i,os,n,t,ok)),Y.stored(os,n,t,x),Y.outcomes(Q.found(t,x),os,n,t,x,Q.shaped(t,x))))

def answers(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+word: Nat,+id: Nat,
            +ok: {G.eval(Requires.entry(),C.inputs(xs,ys,os,serial,t,word,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Y.Answer(Model.run(xs,ys,os,serial,t,word,id)):
  succeeds(Model.run(xs,ys,os,serial,t,word,id),xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word),
    referred(xs,ys,os,serial,t,word,id,ok),admitted(xs,ys,os,serial,t,word,id,ok))

def Safety.total(nodes,types,out,serial,channels,value,id,ok):
  answers(nodes,types,out,serial,channels,value,id,ok)

def Safety.satisfiable():
  (Nil{},([[3n]],(Nil{},(0n,(Nil{},(0n,(0n,{==})))))))
