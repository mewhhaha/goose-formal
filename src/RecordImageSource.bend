import Base
import ./ByteBound.bend as Y
import ./ByteCallSource.bend as Q
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./Capture.bend as C
import ./Contracts.bend as K
import ./FrameOwner.bend as O
import ./Goose.bend as G
import ./ImageMemo.bend as I
import ./RecordImage.bend as X
import ./RecordImageLevel.bend as L
import ./Requires.bend as R
import ./Semantics.bend as S

def tree(test: Bool) -> G.Expr:
  Bool.pick(G.Expr,test,K.enforce(C.tree(),R.rules()),C.tree())

def level(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Ranked{_,_,_,x}}: x
    case _: G.Abort{}

# Leave the body of the byte-record query open. It is the first call
# on the path to the first test.
def swap(e: G.Expr,b: G.Expr) -> G.Expr:
  match e:
    case G.Let{s,x,next}: G.Let{s,swap(x,b),next}
    case G.Share{x}: G.Share{swap(x,b)}
    case G.If{c,x,y}: G.If{c,x,swap(y,b)}
    case G.Call{2n,G.Let{r,x,G.Let{k,y,G.If{test,_,stop}}}}: G.Call{2n,G.Let{r,x,G.Let{k,y,G.If{test,b,stop}}}}
    case G.Call{2n,G.Let{r,x,G.Let{k,y,_}}}: G.Call{2n,G.Let{r,x,G.Let{k,y,b}}}
    case other: other

def open(+test: Bool,links: Nat,b: G.Expr,c: G.Expr) -> G.Expr:
  +c = c
  G.Block{swap(G.plug(level(tree(test)),links,c),b)}

def run(test: Bool,n: Nat,+xs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.descend(n,1n+S.rows(xs),level(tree(test)))

def closed(+test: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {run(test,1n+n,xs) == open(test,1n+S.rows(xs),Q.body(test,xs),run(test,n,xs)) : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

def inputs(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,f: Bool) -> G.Env:
  G.Bind{27n,S.bit(f),G.Bind{1n,S.word(i),G.Bind{0n,Q.input(xs,ys),G.EmptyEnv{}}}}

def budgeted(+test: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.prepare(tree(test),inputs(xs,ys,i,f)) == G.Block{run(test,1n+S.rows(ys),xs)} : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

# The cache read and the cache write as they stand in the captured
# text, run on their own.
def reading(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{_,_,G.Let{_,_,G.If{_,_,G.Let{_,x,_}}}}: x
    case _: G.Abort{}

def writing(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.Let{_,_,G.If{_,G.Block{G.Return{G.Call{_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,x}}}}}}},_}}}}}}}}: x
    case _: G.Abort{}

def known(+k: O.Rule,+j: S.Value,+q: S.Value) -> S.Value:
  G.execute(reading(level(tree(X.checked(k)))),G.Bind{1n,j,G.Bind{0n,q,G.EmptyEnv{}}},X.policy(k))

def set(+k: O.Rule,+j: S.Value,+flag: S.Value,+q: S.Value,+v: S.Value) -> S.Value:
  S.seq(q,S.seq(j,S.seq(v,G.execute(writing(level(tree(X.checked(k)))),
    G.Bind{21n,v,G.Bind{20n,S.word(2n),G.Bind{19n,j,G.Bind{18n,q,G.Bind{27n,flag,G.EmptyEnv{}}}}}},X.policy(k)))))

def kind(+q: S.Value,+t: S.Value) -> S.Value:
  S.seq(q,S.seq(t,G.execute(C.body1(),G.Bind{3n,t,G.Bind{2n,q,G.EmptyEnv{}}},S.Exact{})))

def grows(+q: S.Value,+t: S.Value) -> S.Value:
  +kind = T.fetch(S.member(q,5n),t,9n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(1n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),
      S.binary(S.SignedLt{},S.Exact{},T.fetch(S.member(q,5n),t,2n),S.word(0n))))

# The bindings in front of the last test, then those in front of the
# call for the tail type.
def below(+k: O.Rule,+j: S.Value,+v: S.Value,+q: S.Value,+w: S.Value,env: G.Env) -> G.Env:
  G.Bind{39n,w,G.Bind{38n,T.fetch(S.member(q,5n),j,16n),G.Bind{37n,known(k,j,q),G.Bind{0n,q,G.Bind{36n,v,env}}}}}

def scope(+k: O.Rule,+j: S.Value,+v: S.Value,+q: S.Value,+w: S.Value,env: G.Env) -> G.Env:
  G.Bind{1n,S.widen32(w),G.Bind{0n,q,below(k,j,v,q,w,env)}}

def asking(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,env: G.Env) -> G.Env:
  G.Bind{5n,S.word(j),G.Bind{4n,Q.input(xs,ys),env}}

def answer(+k: O.Rule,b: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,env: G.Env) -> S.Value:
  match k:
    case O.Plain{p}: G.execute(b,Q.frame(xs,ys,j,env),p)
    case O.Checked{}: S.choose(Y.allowed(xs,ys,j),G.execute(b,Q.frame(xs,ys,j,env),S.Exact{}),S.Fault{})

def ask(+k: O.Rule,c: G.Expr,+j: S.Value,+env: G.Env,+v: S.Value,+q: S.Value,+w: S.Value) -> S.Value:
  +flag = G.lookup(env,27n)
  +t = S.widen32(w)
  L.last(q,S.binary(S.Eq{},S.Exact{},kind(q,t),S.word(5n)),set(k,j,flag,q,grows(q,t)),
    S.seq(q,S.seq(t,G.execute(C.body10(),G.Bind{41n,t,G.Bind{40n,q,G.EmptyEnv{}}},S.Exact{}))),+u => +v => set(k,j,flag,u,v),
    S.seq(q,S.seq(t,G.execute(c,scope(k,j,v,q,w,env),X.policy(k)))))

# Cut the level at its last test. The two parts are evaluated apart.
def tail(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.Let{_,_,x}}}}}}}: x
    case _: G.Abort{}

def cut(t: G.Expr,x: G.Expr) -> G.Expr:
  match t:
    case G.Let{a,b,G.Let{c,d,G.If{e,f,G.Let{g,h,G.If{i,j,G.Let{k,l,G.Let{m,n,_}}}}}}}:
      G.Let{a,b,G.Let{c,d,G.If{e,f,G.Let{g,h,G.If{i,j,G.Let{k,l,G.Let{m,n,x}}}}}}}
    case _: G.Abort{}

def last(test: Bool,links: Nat,c: G.Expr) -> G.Expr:
  tail(G.plug(level(tree(test)),links,c))

def parted(+test: Bool,+links: Nat,+b: G.Expr,+c: G.Expr) ->
  {open(test,links,b,c) == G.Block{cut(swap(level(tree(test)),b),last(test,links,c))} : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

# The shared cache flag is bound last at the root. Inside the query it
# lies below the bindings of the levels above.
type Place is Data:
  Root{frozen: Bool}
  Inner{}

def here(w: Place,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,env: G.Env) -> G.Env:
  match w:
    case Root{f}: G.Bind{27n,S.bit(f),G.Bind{1n,S.word(j),G.Bind{0n,Q.input(xs,ys),env}}}
    case Inner{}: G.Bind{1n,S.word(j),G.Bind{0n,Q.input(xs,ys),env}}

def started(+w: Place,+k: O.Rule,+b: G.Expr,+x: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+env: G.Env) ->
  {G.execute(G.Block{cut(swap(level(tree(X.checked(k))),b),x)},here(w,xs,ys,j,env),X.policy(k)) ==
   L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),answer(k,b,xs,ys,j,here(w,xs,ys,j,env))),
     S.word(j),+q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,here(w,xs,ys,j,env)),X.policy(k))) : S.Value}:
  match w k:
    case Root{f} O.Plain{S.Exact{}}: {==}
    case Root{f} O.Plain{S.Modulo{m}}: {==}
    case Root{f} O.Checked{}: {==}
    case Inner{} O.Plain{S.Exact{}}: {==}
    case Inner{} O.Plain{S.Modulo{m}}: {==}
    case Inner{} O.Checked{}: {==}

def ended(+u: Place,+k: O.Rule,+links: Nat,+c: G.Expr,+xs: List<&2,List<&2,Nat>>,+us: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,+w: Nat,+v: S.Value,+env: G.Env) ->
  {G.execute(last(X.checked(k),links,c),below(k,S.word(j),v,Q.input(xs,ys),S.word(w),here(u,xs,us,j,env)),X.policy(k)) ==
   ask(k,c,S.word(j),here(u,xs,us,j,env),v,Q.input(xs,ys),S.word(w)) : S.Value}:
  match u k:
    case Root{f} O.Plain{S.Exact{}}: {==}
    case Root{f} O.Plain{S.Modulo{m}}: {==}
    case Root{f} O.Checked{}: {==}
    case Inner{} O.Plain{S.Exact{}}: {==}
    case Inner{} O.Plain{S.Modulo{m}}: {==}
    case Inner{} O.Checked{}: {==}

def called(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+env: G.Env,
           flag: {G.lookup(env,27n) == S.bit(f) : S.Value}) ->
  {answer(k,Q.body(X.checked(k),xs),xs,ys,j,env) == O.call(k,xs,ys,j,f) : S.Value}:
  match k:
    case O.Plain{+p}: Q.call(False{},p,xs,ys,j,f,env,flag)
    case O.Checked{}:
      %Q.call(True{},S.Exact{},xs,ys,j,f,env,flag) :
        {answer(O.Checked{},Q.body(True{},xs),xs,ys,j,env) == S.choose(Y.allowed(xs,ys,j),_,S.Fault{}) : S.Value}
      {==}

def recalled(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {known(k,S.word(j),Q.input(xs,ys)) == I.known(ys,j,X.checked(k),X.policy(k)) : S.Value}:
  match k:
    case O.Plain{S.Exact{}}: {==}
    case O.Plain{S.Modulo{m}}: {==}
    case O.Checked{}: {==}

def stored(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool) ->
  {set(k,S.word(j),S.bit(f),Q.input(xs,ys),S.bit(b)) == X.store(k,xs,ys,j,f,b) : S.Value}:
  match k f b:
    case O.Plain{S.Exact{}} True{} True{}: {==}
    case O.Plain{S.Exact{}} True{} False{}: {==}
    case O.Plain{S.Exact{}} False{} True{}: {==}
    case O.Plain{S.Exact{}} False{} False{}: {==}
    case O.Plain{S.Modulo{m}} True{} True{}: {==}
    case O.Plain{S.Modulo{m}} True{} False{}: {==}
    case O.Plain{S.Modulo{m}} False{} True{}: {==}
    case O.Plain{S.Modulo{m}} False{} False{}: {==}
    case O.Checked{} True{} True{}: {==}
    case O.Checked{} True{} False{}: {==}
    case O.Checked{} False{} True{}: {==}
    case O.Checked{} False{} False{}: {==}

def followed(+k: O.Rule,+c: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+env: G.Env,+v: S.Value,
             +w: Nat,+deep: S.Value,+flag: {G.lookup(env,27n) == S.bit(f) : S.Value},
             same: {G.execute(c,scope(k,S.word(j),v,Q.input(xs,ys),S.word(w),env),X.policy(k)) == deep : S.Value},
             proof: H.Proper(xs,S.rows(ys),deep)) ->
  {ask(k,c,S.word(j),env,v,Q.input(xs,ys),S.word(w)) == X.rest(k,xs,ys,j,f,S.link(True{},w),deep) : S.Value}:
  +q = Q.input(xs,ys)
  +t = S.link(True{},w)
  +start = ask(k,c,S.word(j),env,v,q,S.word(w))
  +one = S.bit(f)
  %L.rest(k,xs,ys,j,f,t,deep,+q => +v => set(k,S.word(j),S.bit(f),q,v),+zs => +b => stored(k,xs,zs,j,f,b),
    stored(k,xs,ys,j,f,True{}),stored(k,xs,ys,j,f,False{}),{==},proof) : {start == _ : S.Value}
  %same : {start == L.last(q,X.array(ys,t),set(k,S.word(j),one,q,X.grows(ys,t)),X.enum(ys,t),+u => +v => set(k,S.word(j),one,u,v),_) : S.Value}
  %flag : {start == L.last(q,X.array(ys,t),set(k,S.word(j),_,q,X.grows(ys,t)),X.enum(ys,t),+u => +v => set(k,S.word(j),_,u,v),
    G.execute(c,scope(k,S.word(j),v,q,S.word(w),env),X.policy(k))) : S.Value}
  {==}

def entered(+skip: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,-call: S.Value,-turn: S.Value,
            -known: @+q:S.Value -> S.Value,-next: @+v:S.Value -> @+q:S.Value -> @+t:S.Value -> S.Value,
            ok: {T.ignore(ys,j) == S.bit(skip) : S.Value},same: {L.shape(call,S.word(j),known,next) == turn : S.Value}) ->
  {L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
   S.choose(T.ignore(ys,j),O.no(xs,ys),turn) : S.Value}:
  %same : {L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
    S.choose(T.ignore(ys,j),O.no(xs,ys),_) : S.Value}
  %Equal.sym(S.Value,T.ignore(ys,j),S.bit(skip),ok) :
    {L.shape(S.choose(_,S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),call),S.word(j),known,next) ==
     S.choose(_,O.no(xs,ys),L.shape(call,S.word(j),known,next)) : S.Value}
  L.first(skip,D.record(xs,ys),call,S.word(j),known,next)

def look(n: Nat,+w: Place,+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+env: G.Env,
         +flag: {G.lookup(here(w,xs,ys,j,env),27n) == S.bit(f) : S.Value}) ->
  {G.execute(run(X.checked(k),n,xs),here(w,xs,ys,j,env),X.policy(k)) == X.look(n,k,xs,ys,j,f) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +test = X.checked(k)
      +b = Q.body(test,xs)
      +c = run(test,m,xs)
      +links : Nat = 1n+S.rows(xs)
      +x = last(test,links,c)
      +whole : G.Expr = G.Block{cut(swap(level(tree(test)),b),x)}
      +e = here(w,xs,ys,j,env)
      +v = O.call(k,xs,ys,j,f)
      +r = O.reply(v)
      +a = answer(k,b,xs,ys,j,e)
      %Equal.sym(G.Expr,run(test,1n+m,xs),whole,Equal.trans(G.Expr,run(test,1n+m,xs),open(test,links,b,c),whole,closed(test,m,xs),
        parted(test,links,b,c))) :
        {G.execute(_,e,X.policy(k)) == X.look(1n+m,k,xs,ys,j,f) : S.Value}
      Equal.trans(S.Value,G.execute(whole,e,X.policy(k)),
        L.shape(S.choose(T.ignore(ys,j),S.apply(~S.pair,S.bit(True{}),Q.input(xs,ys)),a),
          S.word(j),+q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,e),X.policy(k))),
        X.look(1n+m,k,xs,ys,j,f),started(w,k,b,x,xs,ys,j,env),
        entered(D.skip(ys,j),xs,ys,j,a,X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)),
          +q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,e),X.policy(k)),Y.ignore(ys,j),
          (%Equal.sym(S.Value,a,v,called(k,xs,ys,j,f,e,flag)) :
            {L.shape(_,S.word(j),+q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,e),X.policy(k))) ==
             X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)) : S.Value}
          %Equal.sym(S.Value,v,H.value(xs,r),O.answered(xs,S.rows(ys),v,O.proper(k,xs,ys,j,f))) :
            {L.shape(_,S.word(j),+q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,e),X.policy(k))) ==
             X.turn(k,r,xs,j,+zs => X.go(m,k,xs,j,f,zs)) : S.Value}
          L.turned(k,r,xs,j,+q => known(k,S.word(j),q),+v => +q => +c => G.execute(x,below(k,S.word(j),v,q,c,e),X.policy(k)),+zs => X.go(m,k,xs,j,f,zs),
            +zs => recalled(k,xs,zs,j),+v => +zs =>
              +i = O.after(xs,zs,j)
              +n = D.cell(xs,O.tail(zs,j),10n)
              +q = Q.input(xs,zs)
              Equal.trans(S.Value,G.execute(x,below(k,S.word(j),v,q,S.word(n),e),X.policy(k)),ask(k,c,S.word(j),e,v,q,S.word(n)),
                X.go(m,k,xs,j,f,zs),ended(w,k,links,c,xs,ys,zs,j,n,v,env),
                followed(k,c,xs,zs,j,f,e,v,n,X.look(m,k,xs,zs,i,f),flag,look(m,Inner{},k,xs,zs,i,f,below(k,S.word(j),v,q,S.word(n),e),flag),
                  X.proper(m,k,xs,zs,i,f)))))))

def whole(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) ->
  {G.eval(tree(X.checked(k)),inputs(xs,ys,i,f),X.policy(k)) == X.run(k,xs,ys,i,f) : S.Value}:
  +test = X.checked(k)
  %Equal.sym(G.Expr,G.prepare(tree(test),inputs(xs,ys,i,f)),G.Block{run(test,1n+S.rows(ys),xs)},budgeted(test,xs,ys,i,f)) :
    {G.execute(_,inputs(xs,ys,i,f),X.policy(k)) == X.run(k,xs,ys,i,f) : S.Value}
  look(1n+S.rows(ys),Root{f},k,xs,ys,i,f,G.EmptyEnv{},{==})

def renamed(+t: G.Expr,+u: G.Expr,+env: G.Env,+env2: G.Env,+p: S.Policy,+p2: S.Policy,+out: S.Value,a: {t == u : G.Expr},
            b: {env == env2 : G.Env},c: {p == p2 : S.Policy},ok: {G.eval(t,env,p) == out : S.Value}) -> {G.eval(u,env2,p2) == out : S.Value}:
  %a : {G.eval(_,env2,p2) == out : S.Value}
  %b : {G.eval(t,_,p2) == out : S.Value}
  %c : {G.eval(t,env,_) == out : S.Value}
  ok

def unchecked(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id,f),p) == X.run(O.Plain{p},xs,ys,S.bits64(id),f) : S.Value}:
  +k : O.Rule = O.Plain{p}
  +i = S.bits64(id)
  renamed(tree(X.checked(k)),C.tree(),inputs(xs,ys,i,f),C.inputs(xs,ys,id,f),X.policy(k),p,X.run(k,xs,ys,i,f),
    {==},{==},{==},whole(k,xs,ys,i,f))

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,ys,id,f),S.Exact{}) == X.run(O.Checked{},xs,ys,S.bits64(id),f) : S.Value}:
  +k : O.Rule = O.Checked{}
  +i = S.bits64(id)
  renamed(tree(X.checked(k)),K.enforce(C.tree(),R.rules()),inputs(xs,ys,i,f),C.inputs(xs,ys,id,f),X.policy(k),S.Exact{},
    X.run(k,xs,ys,i,f),{==},{==},{==},whole(k,xs,ys,i,f))
