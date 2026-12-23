import Base
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./Capture.bend as C
import ./Contracts.bend as K
import ./FrameOwner.bend as M
import ./ByteCallSource.bend as Q
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

def checked(k: M.Rule) -> Bool:
  match k:
    case M.Plain{_}: False{}
    case M.Checked{}: True{}

def policy(k: M.Rule) -> S.Policy:
  match k:
    case M.Plain{p}: p
    case M.Checked{}: S.Exact{}

def tree(test: Bool) -> G.Expr:
  Bool.pick(G.Expr,test,K.enforce(C.tree(),R.rules()),C.tree())

def part(t: G.Expr,k: Nat) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{s,init,G.Walk{r,u,v,test,stop,found,step,finish}}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def state(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{j},D.record(xs,ys)}}

# The five parts with the budgets of the walks inside them.
def sized(+test: Bool,k: Nat,+xs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.expand(part(tree(test),k),G.Bind{40n,state(xs,[],0n),G.EmptyEnv{}})

def loop(+test: Bool,n: Nat,+xs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.walk(n,40n,sized(test,0n,xs),sized(test,1n,xs),sized(test,2n,xs),sized(test,3n,xs),sized(test,4n,xs))

# The function with its walk left open. The walk unfolds only after
# the first kind test has been read.
def head(t: G.Expr,w: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{s,init,_}}}: G.Block{G.If{a,b,G.Let{s,init,w}}}
    case _: G.Abort{}

def inputs(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,f: Bool) -> G.Env:
  G.Bind{28n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}}

def budgeted(+test: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.prepare(tree(test),inputs(xs,ys,i,f)) == head(tree(test),loop(test,1n+S.rows(xs),xs)) : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

def before(+k: M.Rule,+w: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.execute(head(tree(checked(k)),w),inputs(xs,ys,i,f),policy(k)) ==
   S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),M.no(xs,ys),
     G.execute(w,G.Bind{40n,state(xs,ys,i),inputs(xs,ys,i,f)},policy(k))) : S.Value}:
  match k:
    case M.Plain{S.Exact{}}: {==}
    case M.Plain{S.Modulo{m}}: {==}
    case M.Checked{}: {==}

def enter(+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.eval(tree(checked(k)),inputs(xs,ys,i,f),policy(k)) ==
   S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),M.no(xs,ys),
     G.execute(loop(checked(k),1n+S.rows(xs),xs),G.Bind{40n,state(xs,ys,i),inputs(xs,ys,i,f)},policy(k))) : S.Value}:
  +t = tree(checked(k))
  +w = loop(checked(k),1n+S.rows(xs),xs)
  +env = inputs(xs,ys,i,f)
  %Equal.sym(G.Expr,G.prepare(t,env),head(t,w),budgeted(checked(k),xs,ys,i,f)) :
    {G.execute(_,env,policy(k)) ==
     S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),M.no(xs,ys),
       G.execute(w,G.Bind{40n,state(xs,ys,i),env},policy(k))) : S.Value}
  before(k,w,xs,ys,i,f)

def scope(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,env: G.Env) -> G.Env:
  G.Bind{0n,Q.input(xs,ys),G.Bind{4n,S.word(j),G.Bind{40n,state(xs,ys,j),env}}}

def answer(k: M.Rule,b: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,env: G.Env) -> S.Value:
  match k:
    case M.Plain{p}: G.execute(b,Q.frame(xs,ys,j,scope(xs,ys,j,env)),p)
    case M.Checked{}: S.choose(B.allowed(xs,ys,j),G.execute(b,Q.frame(xs,ys,j,scope(xs,ys,j,env)),S.Exact{}),S.Fault{})

def here(+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,env: G.Env) -> S.Value:
  answer(k,Q.body(checked(k),xs),xs,ys,j,env)

# Leave the body of the byte-record query open in one part of the walk.
def swap(e: G.Expr,+b: G.Expr) -> G.Expr:
  match e:
    case G.Let{s,x,next}: G.Let{s,swap(x,b),swap(next,b)}
    case G.First{x}: G.First{swap(x,b)}
    case G.Share{x}: G.Share{swap(x,b)}
    case G.Call{2n,G.Let{r,x,G.Let{k,y,G.If{test,_,stop}}}}: G.Call{2n,G.Let{r,x,G.Let{k,y,G.If{test,b,stop}}}}
    case G.Call{2n,G.Let{r,x,G.Let{k,y,_}}}: G.Call{2n,G.Let{r,x,G.Let{k,y,b}}}
    case other: other

def open(+test: Bool,n: Nat,+xs: List<&2,List<&2,Nat>>,+b: G.Expr) -> G.Expr:
  G.walk(n,40n,sized(test,0n,xs),swap(sized(test,1n,xs),b),swap(sized(test,2n,xs),b),swap(sized(test,3n,xs),b),sized(test,4n,xs))

def closed(+test: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {loop(test,n,xs) == open(test,n,xs,Q.body(test,xs)) : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

# The captured walk repeats its condition in the arms that use the
# updated receiver. Each copy is the same call on the same table.
def settled(call: S.Value,j: S.Value) -> S.Value:
  S.chain(call,+v => S.bind(S.second(v),+p => S.choose(S.first(v),S.apply(~S.pair,S.bit(True{}),p),
    S.apply(~S.pair,S.binary(S.SignedLt{},S.Exact{},T.fetch(S.member(p,5n),j,16n),S.word(0n)),p))))

def moved(+p: S.Value,+j: S.Value) -> S.Value:
  S.apply(~S.pair,S.widen32(T.fetch(S.member(p,4n),T.fetch(S.member(p,5n),j,16n),10n)),p)

def round(+c: S.Value,test: S.Value,last: S.Value,+j: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(test,S.choose(S.first(settled(c,j)),
      S.chain(settled(c,j),+v => S.bind(S.second(v),+p => S.apply(~S.pair,S.bit(False{}),p))),
      S.bind(S.chain(settled(c,j),+v => S.bind(S.second(v),+p => moved(p,j))),next)),last)

def turned(+k: M.Rule,+n: Nat,+b: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env) ->
  {G.execute(open(checked(k),1n+n,xs,b),G.Bind{40n,state(xs,ys,j),env},policy(k)) ==
   round(answer(k,b,xs,ys,j,env),M.record(ys,j),M.last(xs,ys,j),S.word(j),
     +v => G.execute(open(checked(k),n,xs,b),G.Bind{40n,v,G.Bind{40n,state(xs,ys,j),env}},policy(k))) : S.Value}:
  match k:
    case M.Plain{S.Exact{}}: {==}
    case M.Plain{S.Modulo{m}}: {==}
    case M.Checked{}: {==}

def one(+k: M.Rule,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env) ->
  {G.execute(loop(checked(k),1n+n,xs),G.Bind{40n,state(xs,ys,j),env},policy(k)) ==
   round(here(k,xs,ys,j,env),M.record(ys,j),M.last(xs,ys,j),S.word(j),
     +v => G.execute(loop(checked(k),n,xs),G.Bind{40n,v,G.Bind{40n,state(xs,ys,j),env}},policy(k))) : S.Value}:
  +b = Q.body(checked(k),xs)
  +test = checked(k)
  %Equal.sym(G.Expr,loop(test,1n+n,xs),open(test,1n+n,xs,b),closed(test,1n+n,xs)) :
    {G.execute(_,G.Bind{40n,state(xs,ys,j),env},policy(k)) ==
     round(here(k,xs,ys,j,env),M.record(ys,j),M.last(xs,ys,j),S.word(j),
       +v => G.execute(loop(test,n,xs),G.Bind{40n,v,G.Bind{40n,state(xs,ys,j),env}},policy(k))) : S.Value}
  %Equal.sym(G.Expr,loop(test,n,xs),open(test,n,xs,b),closed(test,n,xs)) :
    {G.execute(open(test,1n+n,xs,b),G.Bind{40n,state(xs,ys,j),env},policy(k)) ==
     round(here(k,xs,ys,j,env),M.record(ys,j),M.last(xs,ys,j),S.word(j),
       +v => G.execute(_,G.Bind{40n,v,G.Bind{40n,state(xs,ys,j),env}},policy(k))) : S.Value}
  turned(k,n,b,xs,ys,j,env)

def called(+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+env: G.Env,
           flag: {G.lookup(env,28n) == S.bit(f) : S.Value}) ->
  {here(k,xs,ys,j,env) == M.call(k,xs,ys,j,f) : S.Value}:
  match k:
    case M.Plain{+p}: Q.call(False{},p,xs,ys,j,f,scope(xs,ys,j,env),flag)
    case M.Checked{}:
      %Q.call(True{},S.Exact{},xs,ys,j,f,scope(xs,ys,j,env),flag) :
        {here(M.Checked{},xs,ys,j,env) == S.choose(B.allowed(xs,ys,j),_,S.Fault{}) : S.Value}
      {==}

# One visit with a completed call, first by its flag and the bound of
# the current type, then by the sign and bound of the tail field.
def arm(+c: S.Value,+j: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  round(c,S.bit(True{}),S.Fault{},j,next)

def follow(+sign: Cmp,+present: Bool,+w: Nat,+rec: S.Atom,next: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.Good{S.Pair{S.Bit{False{}},rec}},
    S.bind(S.apply(~S.pair,S.widen32(S.within(present,S.word(w))),S.Good{rec}),next))

def linked(+sign: Cmp,+present: Bool,+w: Nat,+rec: S.Atom,-next: @+v:S.Value -> S.Value) ->
  {follow(sign,present,w,rec,next) == M.step(False{},True{},sign,present,S.Good{S.Pair{S.Bit{False{}},rec}},
    next(S.Good{S.Pair{S.Word{S.link(True{},w)},rec}})) : S.Value}:
  match sign present:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

# The receiver of the updated table is the same in every copy, also
# before the test of its tail field is known.
def opened(+x: S.Value,+rec: S.Atom,+j: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  +done = S.apply(~S.pair,x,S.Good{rec})
  S.choose(S.first(done),S.chain(done,+v => S.bind(S.second(v),+p => S.apply(~S.pair,S.bit(False{}),p))),
    S.bind(S.chain(done,+v => S.bind(S.second(v),+p => moved(p,j))),next))

def direct(+x: S.Value,+rec: S.Atom,+j: S.Value,-next: @+v:S.Value -> S.Value) ->
  {opened(x,rec,j,next) == S.choose(x,S.Good{S.Pair{S.Bit{False{}},rec}},S.bind(moved(S.Good{rec},j),next)) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def bounded(+inside: Bool,+t: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,-next: @+v:S.Value -> S.Value) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},S.within(inside,S.word(t)),S.word(0n)),M.no(xs,zs),
     S.bind(S.apply(~S.pair,S.widen32(T.fetch(S.table(xs),S.within(inside,S.word(t)),10n)),S.Good{D.record(xs,zs)}),next)) ==
   M.step(False{},inside,Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),M.no(xs,zs),
     next(state(xs,zs,S.link(True{},D.cell(xs,t,10n))))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}: linked(Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),D.cell(xs,t,10n),D.record(xs,zs),next)

def visit(+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,-next: @+v:S.Value -> S.Value) ->
  {arm(H.value(xs,r),S.word(j),next) == M.turn(r,xs,j,+zs => next(state(xs,zs,M.after(xs,zs,j)))) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{True{},+zs}: {==}
    case H.Flagged{False{},+zs}:
      +x = S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(zs),S.word(j),16n),S.word(0n))
      %bounded(Nat.is_lt(j,S.rows(zs)),M.tail(zs,j),xs,zs,next) :
        {arm(H.value(xs,H.Flagged{False{},zs}),S.word(j),next) == _ : S.Value}
      direct(x,D.record(xs,zs),S.word(j),next)

# The remaining rounds are taken for the table that the call returns.
def rest(+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,f: @+zs:List<&2,List<&2,Nat>> -> S.Value,
         g: @+zs:List<&2,List<&2,Nat>> -> S.Value,
         same: @+zs:List<&2,List<&2,Nat>> -> {f(zs) == g(zs) : S.Value}) ->
  {M.turn(r,xs,j,f) == M.turn(r,xs,j,g) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{+b,+zs}:
      %same(zs) : {M.turn(H.Flagged{b,zs},xs,j,f) == M.step(b,Nat.is_lt(j,S.rows(zs)),Z.compare(M.tail(zs,j),0n),
        Nat.is_lt(M.tail(zs,j),S.rows(xs)),M.no(xs,zs),_) : S.Value}
      {==}

def walk(n: Nat,+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+env: G.Env,
         +flag: {G.lookup(env,28n) == S.bit(f) : S.Value}) ->
  {G.execute(loop(checked(k),n,xs),G.Bind{40n,state(xs,ys,j),env},policy(k)) == M.walk(n,k,xs,ys,j,f) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +value = G.execute(loop(checked(k),1n+m,xs),G.Bind{40n,state(xs,ys,j),env},policy(k))
      +call = M.call(k,xs,ys,j,f)
      +r = M.reply(call)
      +env2 : G.Env = G.Bind{40n,state(xs,ys,j),env}
      +test = M.record(ys,j)
      +last = M.last(xs,ys,j)
      %rest(r,xs,j,+zs => G.execute(loop(checked(k),m,xs),G.Bind{40n,state(xs,zs,M.after(xs,zs,j)),env2},policy(k)),
          +zs => M.walk(m,k,xs,zs,M.after(xs,zs,j),f),+zs => walk(m,k,xs,zs,M.after(xs,zs,j),f,env2,flag)) :
        {value == S.choose(test,_,last) : S.Value}
      %visit(r,xs,j,+v => G.execute(loop(checked(k),m,xs),G.Bind{40n,v,env2},policy(k))) :
        {value == S.choose(test,_,last) : S.Value}
      %M.answered(xs,S.rows(ys),call,M.proper(k,xs,ys,j,f)) :
        {value == round(_,test,last,S.word(j),+v => G.execute(loop(checked(k),m,xs),G.Bind{40n,v,env2},policy(k))) : S.Value}
      %called(k,xs,ys,j,f,env,flag) :
        {value == round(_,test,last,S.word(j),+v => G.execute(loop(checked(k),m,xs),G.Bind{40n,v,env2},policy(k))) : S.Value}
      one(k,m,xs,ys,j,env)

# The captured program and the model agree on every input, with the
# entry checks and without them.
def source(+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.eval(tree(checked(k)),inputs(xs,ys,i,f),policy(k)) == M.run(k,xs,ys,i,f) : S.Value}:
  %walk(1n+S.rows(xs),k,xs,ys,i,f,inputs(xs,ys,i,f),{==}) :
    {G.eval(tree(checked(k)),inputs(xs,ys,i,f),policy(k)) ==
     S.choose(S.binary(S.Ne{},S.Exact{},T.kind(ys,i),S.word(8n)),M.no(xs,ys),_) : S.Value}
  enter(k,xs,ys,i,f)

# Rename the program, its inputs and its arithmetic without running it.
def renamed(+t: G.Expr,+u: G.Expr,+a: G.Env,+b: G.Env,+p: S.Policy,+q: S.Policy,+v: S.Value,
            code: {t == u : G.Expr},env: {a == b : G.Env},rule: {p == q : S.Policy},ok: {G.eval(t,a,p) == v : S.Value}) ->
  {G.eval(u,b,q) == v : S.Value}:
  %code : {G.eval(_,b,q) == v : S.Value}
  %env : {G.eval(t,_,q) == v : S.Value}
  %rule : {G.eval(t,a,_) == v : S.Value}
  ok

def unchecked(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id,f),p) == M.run(M.Plain{p},xs,ys,S.bits64(id),f) : S.Value}:
  +k : M.Rule = M.Plain{p}
  +i = S.bits64(id)
  renamed(tree(checked(k)),C.tree(),inputs(xs,ys,i,f),C.inputs(xs,ys,id,f),policy(k),p,M.run(k,xs,ys,i,f),
    {==},{==},{==},source(k,xs,ys,i,f))

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,ys,id,f),S.Exact{}) ==
   M.run(M.Checked{},xs,ys,S.bits64(id),f) : S.Value}:
  +k : M.Rule = M.Checked{}
  +i = S.bits64(id)
  renamed(tree(checked(k)),K.enforce(C.tree(),R.rules()),inputs(xs,ys,i,f),C.inputs(xs,ys,id,f),policy(k),S.Exact{},
    M.run(k,xs,ys,i,f),{==},{==},{==},source(k,xs,ys,i,f))
