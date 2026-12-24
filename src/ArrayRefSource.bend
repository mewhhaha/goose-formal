import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./ArrayRefFirst.bend as Y
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeFrame.bend as F
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./SearchCounter.bend as Q
import ./SearchCounterModel.bend as Z
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizePlan.bend as P

# The body of cc_array_value_ref around its query and its two writers.
def ask(code: G.Expr) -> G.Expr:
  G.Call{1n,G.Let{N.type_owner(),G.Name{0n},G.Let{N.type_id(),G.Name{3n},code}}}

def rest(yes: G.Expr,no: G.Expr) -> G.Expr:
  G.Let{0n,G.Second{G.Name{42n}},G.If{G.First{G.Name{42n}},yes,no}}

def caller(code: G.Expr,yes: G.Expr,no: G.Expr) -> G.Expr:
  G.Block{G.Let{42n,ask(code),rest(yes,no)}}

def other(code: G.Expr) -> G.Expr:
  G.Let{76n,G.Call{14n,G.Let{N.ref_record(),G.Name{1n},G.Let{N.ref_wanted(),G.Name{2n},code}}},
    G.Return{G.Pair{G.First{G.Name{76n}},G.Pair{G.Name{0n},G.Second{G.Name{76n}}}}}}

def input(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> G.Env:
  G.Bind{3n,S.word(i),G.Bind{2n,S.word(x),G.Bind{1n,Q.entry(os,n,t),G.Bind{0n,P.input(xs,ys),G.EmptyEnv{}}}}}

def first() -> G.Expr:
  Y.writer(Y.checked(),N.naming(),N.copying())

def program() -> G.Expr:
  caller(N.classify(),first(),other(N.refer()))

# Both writers after their loops are unrolled.
def one() -> G.Expr:
  Y.writer(Y.checked(),Y.name(),Y.copy())

def two(+t: List<&2,List<&2,Nat>>) -> G.Expr:
  other(E.program(E.lookup(t),E.tail(E.checked(),Y.name(),Y.copy())))

def writers(+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.expand(rest(first(),other(N.refer())),G.Bind{42n,v,input(xs,ys,i,os,n,t,x)}) == rest(one(),two(t)) : G.Expr}:
  {==}

# Unroll the query while its own program is a variable.
def asked(+code: G.Expr,+env: G.Env,+scope: G.Env,
          first: {G.needs_expansion(G.Let{N.type_id(),G.Name{3n},code},False{}) == True{} : Bool},
          last: {G.needs_expansion(code,False{}) == True{} : Bool},
          whole: {G.needs_expansion(code,True{}) == True{} : Bool},
          layout: {G.extend_scope(N.type_id(),G.Name{3n},G.extend_scope(N.type_owner(),G.Name{0n},env)) == scope : G.Env}) ->
  {G.expand(ask(code),env) == ask(G.prepare(code,scope)) : G.Expr}:
  +e = G.extend_scope(N.type_owner(),G.Name{0n},env)
  +f = G.extend_scope(N.type_id(),G.Name{3n},e)
  %layout : {G.expand(ask(code),env) == ask(G.prepare(code,_)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,True{}),True{},whole) :
    {G.expand(ask(code),env) == ask(Bool.pick(G.Expr,_,G.expand(code,f),code)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(G.Let{N.type_id(),G.Name{3n},code},False{}),True{},first) :
    {G.Call{1n,G.Let{N.type_owner(),G.Name{0n},Bool.pick(G.Expr,_,
       G.expand(G.Let{N.type_id(),G.Name{3n},code},e),G.expand(G.Let{N.type_id(),G.Name{3n},code},env))}} == ask(G.expand(code,f)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,False{}),True{},last) :
    {G.Call{1n,G.Let{N.type_owner(),G.Name{0n},G.Let{N.type_id(),G.Name{3n},
       Bool.pick(G.Expr,_,G.expand(code,f),G.expand(code,e))}}} == ask(G.expand(code,f)) : G.Expr}
  {==}

def joined(+code: G.Expr,+yes: G.Expr,+no: G.Expr,+env: G.Env,+c: G.Expr,+w: G.Expr,
           need: {G.needs_expansion(caller(code,yes,no),True{}) == True{} : Bool},
           here: {G.needs_expansion(rest(yes,no),False{}) == True{} : Bool},
           query: {G.expand(ask(code),env) == ask(c) : G.Expr},
           after: @+v: S.Value -> {G.expand(rest(yes,no),G.Bind{42n,v,env}) == w : G.Expr}) ->
  {G.prepare(caller(code,yes,no),env) == G.Block{G.Let{42n,ask(c),w}} : G.Expr}:
  +v = G.sizing(ask(c),env)
  %Equal.sym(Bool,G.needs_expansion(caller(code,yes,no),True{}),True{},need) :
    {Bool.pick(G.Expr,_,G.expand(caller(code,yes,no),env),caller(code,yes,no)) == G.Block{G.Let{42n,ask(c),w}} : G.Expr}
  %after(v) : {G.expand(caller(code,yes,no),env) == G.Block{G.Let{42n,ask(c),_}} : G.Expr}
  %query : {G.expand(caller(code,yes,no),env) == G.Block{G.Let{42n,_,G.expand(rest(yes,no),G.Bind{42n,G.sizing(_,env),env})}} : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(rest(yes,no),False{}),True{},here) :
    {G.Block{G.Let{42n,G.expand(ask(code),env),Bool.pick(G.Expr,_,G.expand(rest(yes,no),G.Bind{42n,G.sizing(G.expand(ask(code),env),env),env}),G.expand(rest(yes,no),env))}} ==
     G.Block{G.Let{42n,G.expand(ask(code),env),G.expand(rest(yes,no),G.Bind{42n,G.sizing(G.expand(ask(code),env),env),env})}} : G.Expr}
  {==}

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.prepare(program(),input(xs,ys,i,os,n,t,x)) ==
   caller(G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),one(),two(t)) : G.Expr}:
  joined(N.classify(),first(),other(N.refer()),input(xs,ys,i,os,n,t,x),G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),rest(one(),two(t)),
    {==},{==},asked(N.classify(),input(xs,ys,i,os,n,t,x),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x)),{==},{==},{==},{==}),
    v => writers(v,xs,ys,i,os,n,t,x))

# The slots of a writer after the query returned the pair v.
def scope(+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> G.Env:
  Y.scope(p,v,i,P.input(xs,ys),os,n,t,x)

def queried(+code: G.Expr,+yes: G.Expr,+no: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+k: S.Policy) ->
  {G.execute(caller(code,yes,no),input(xs,ys,i,os,n,t,x),k) ==
   S.bind(G.execute(code,F.input(xs,ys,i,input(xs,ys,i,os,n,t,x)),k),+v => G.execute(rest(yes,no),G.Bind{42n,v,input(xs,ys,i,os,n,t,x)},k)) : S.Value}:
  {==}

# Each writer is only asked about the record that the query returned.
def chosen(+r: X.Reply,+yes: G.Expr,+no: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+k: S.Policy,+a: S.Value,+b: S.Value,
           one: @+p: S.Atom -> @+v: S.Value -> {G.execute(yes,scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},a) : S.Value},
           two: @+p: S.Atom -> @+v: S.Value -> {G.execute(no,scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},b) : S.Value}) ->
  {S.bind(X.value(xs,r),+v => G.execute(rest(yes,no),G.Bind{42n,v,input(xs,ys,i,os,n,t,x)},k)) == A.selected(r,xs,a,b) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},+zs}: one(D.record(xs,zs),X.value(xs,X.Flagged{True{},zs}))
    case X.Flagged{False{},+zs}: two(D.record(xs,zs),X.value(xs,X.Flagged{False{},zs}))

# Every program is a variable while the two parts are joined.
def selects(+code: G.Expr,+yes: G.Expr,+no: G.Expr,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+k: S.Policy,+a: S.Value,+b: S.Value,
            query: {G.execute(code,F.input(xs,ys,i,input(xs,ys,i,os,n,t,x)),k) == X.value(xs,r) : S.Value},
            one: @+p: S.Atom -> @+v: S.Value -> {G.execute(yes,scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},a) : S.Value},
            two: @+p: S.Atom -> @+v: S.Value -> {G.execute(no,scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},b) : S.Value}) ->
  {G.execute(caller(code,yes,no),input(xs,ys,i,os,n,t,x),k) == A.selected(r,xs,a,b) : S.Value}:
  %Equal.sym(S.Value,G.execute(caller(code,yes,no),input(xs,ys,i,os,n,t,x),k),S.bind(G.execute(code,F.input(xs,ys,i,input(xs,ys,i,os,n,t,x)),k),+v => G.execute(rest(yes,no),G.Bind{42n,v,input(xs,ys,i,os,n,t,x)},k)),
     queried(code,yes,no,xs,ys,i,os,n,t,x,k)) : {_ == A.selected(r,xs,a,b) : S.Value}
  %Equal.sym(S.Value,G.execute(code,F.input(xs,ys,i,input(xs,ys,i,os,n,t,x)),k),X.value(xs,r),query) :
    {S.bind(_,+v => G.execute(rest(yes,no),G.Bind{42n,v,input(xs,ys,i,os,n,t,x)},k)) == A.selected(r,xs,a,b) : S.Value}
  chosen(r,yes,no,xs,ys,i,os,n,t,x,k,a,b,one,two)

def evaluated(+src: G.Expr,+env: G.Env,+k: S.Policy,+tree: G.Expr,+v: S.Value,
              ok: {G.prepare(src,env) == tree : G.Expr},out: {G.execute(tree,env,k) == v : S.Value}) -> {G.eval(src,env,k) == v : S.Value}:
  %Equal.sym(G.Expr,G.prepare(src,env),tree,ok) : {G.execute(_,env,k) == v : S.Value}
  out

# The second writer is a call whose record and number are paired again.
def called(+code: G.Expr,+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+k: S.Policy) ->
  {G.execute(other(code),scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},G.execute(code,E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k)) : S.Value}:
  {==}

def reaches(+code: G.Expr,+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+k: S.Policy,+b: S.Value,
            same: {G.prepare(N.refer(),E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x))) == code : G.Expr},
            done: {G.eval(N.refer(),E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k) == b : S.Value}) ->
  {G.execute(other(code),scope(p,v,xs,ys,i,os,n,t,x),k) == A.beside(S.Good{p},b) : S.Value}:
  %Equal.sym(S.Value,G.execute(other(code),scope(p,v,xs,ys,i,os,n,t,x),k),A.beside(S.Good{p},G.execute(code,E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k)),called(code,p,v,xs,ys,i,os,n,t,x,k)) :
    {_ == A.beside(S.Good{p},b) : S.Value}
  %done : {A.beside(S.Good{p},G.execute(code,E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k)) == A.beside(S.Good{p},_) : S.Value}
  %same : {A.beside(S.Good{p},G.execute(_,E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k)) == A.beside(S.Good{p},G.eval(N.refer(),E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),k)) : S.Value}
  {==}

def body(+t: List<&2,List<&2,Nat>>) -> G.Expr:
  E.program(E.lookup(t),E.tail(E.checked(),Y.name(),Y.copy()))

# The value of the first writer, with the text in the form of the rule.
def grouped(+p: S.Atom,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {S.Good{A.answer(p,os,n,t,x)} == A.beside(S.Good{p},S.Good{A.stored(os,n,t,x)}) : S.Value}:
  %A.whole(n,x) : {S.Good{A.answer(p,os,n,t,x)} == S.Good{S.Pair{S.Word{n},S.Pair{p,Q.body(os,_,S.sum(64n,n,1n),t)}}} : S.Value}
  {==}

def fitted(b: Bool,+p: S.Atom,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {A.fits(b,A.answer(p,os,n,t,x)) == A.beside(S.Good{p},A.fits(b,A.stored(os,n,t,x))) : S.Value}:
  match b:
    case True{}: grouped(p,os,n,t,x)
    case False{}: {==}

# Compare a program and its slots alone, so no checker runs the program to
# see that two spellings of a run are the same.
def spelled(+a: G.Expr,+b: G.Expr,+d: G.Env,+e: G.Env,+k: S.Policy,+v: S.Value,
            code: {a == b : G.Expr},slots: {d == e : G.Env},ok: {G.execute(b,e,k) == v : S.Value}) -> {G.execute(a,d,k) == v : S.Value}:
  %Equal.sym(G.Expr,a,b,code) : {G.execute(_,d,k) == v : S.Value}
  %Equal.sym(G.Env,d,e,slots) : {G.execute(b,_,k) == v : S.Value}
  ok

# The source under the policy of the machine.
def machine(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+m: Nat,+up: G.Env,
            +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.eval(program(),input(xs,ys,i,os,n,t,x),S.Modulo{m}) ==
   A.selected(X.run(S.Modulo{m},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,up,m)) : S.Value}:
  evaluated(program(),input(xs,ys,i,os,n,t,x),S.Modulo{m},caller(G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),one(),two(t)),
    A.selected(X.run(S.Modulo{m},xs,ys,i),xs,S.Good{A.stored(os,n,t,x)},E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,up,m)),prepared(xs,ys,i,os,n,t,x),
    selects(G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),one(),two(t),X.run(S.Modulo{m},xs,ys,i),xs,ys,i,os,n,t,x,S.Modulo{m},
      S.Good{A.stored(os,n,t,x)},E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,up,m),
      I.source(S.Modulo{m},xs,ys,i,input(xs,ys,i,os,n,t,x)),
      p => v => Equal.trans(S.Value,G.execute(one(),scope(p,v,xs,ys,i,os,n,t,x),S.Modulo{m}),S.Good{A.answer(p,os,n,t,x)},A.beside(S.Good{p},S.Good{A.stored(os,n,t,x)}),
        spelled(one(),Y.writer(Y.checked(),Y.name(),Y.copy()),scope(p,v,xs,ys,i,os,n,t,x),Y.scope(p,v,i,P.input(xs,ys),os,n,t,x),S.Modulo{m},S.Good{A.answer(p,os,n,t,x)},{==},{==},Y.machine(p,v,i,P.input(xs,ys),os,n,t,x,m,fn,fx)),grouped(p,os,n,t,x)),
      p => v => reaches(body(t),p,v,xs,ys,i,os,n,t,x,S.Modulo{m},E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,up,m),
        E.prepared(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),
        Equal.trans(S.Value,G.eval(N.refer(),E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),S.Modulo{m}),E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x),m),E.follows(Q.search(S.Modulo{m},t,x),os,n,t,x,up,m),
          E.source(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x),m),E.anywhere(Q.search(S.Modulo{m},t,x),os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x),up,m,fn,fx)))))

def stores(+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
           +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.execute(one(),scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) == A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))) : S.Value}:
  Equal.trans(S.Value,G.execute(one(),scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}),A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)),
    A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))),
    spelled(one(),Y.writer(Y.checked(),Y.name(),Y.copy()),scope(p,v,xs,ys,i,os,n,t,x),Y.scope(p,v,i,P.input(xs,ys),os,n,t,x),S.Exact{},A.fits(S.safe(S.Plus{},63n,n,1n),A.answer(p,os,n,t,x)),{==},{==},Y.exact(p,v,i,P.input(xs,ys),os,n,t,x,fn,fx)),fitted(S.safe(S.Plus{},63n,n,1n),p,os,n,t,x))

# The source under the exact policy. The second writer has the value of
# its own model.
def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
          +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.eval(program(),input(xs,ys,i,os,n,t,x),S.Exact{}) ==
   A.selected(X.run(S.Exact{},xs,ys,i),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x))) : S.Value}:
  evaluated(program(),input(xs,ys,i,os,n,t,x),S.Exact{},caller(G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),one(),two(t)),
    A.selected(X.run(S.Exact{},xs,ys,i),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x))),prepared(xs,ys,i,os,n,t,x),
    selects(G.prepare(N.classify(),F.input(xs,ys,i,input(xs,ys,i,os,n,t,x))),one(),two(t),X.run(S.Exact{},xs,ys,i),xs,ys,i,os,n,t,x,S.Exact{},
      A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x)),
      I.source(S.Exact{},xs,ys,i,input(xs,ys,i,os,n,t,x)),
      p => v => stores(p,v,xs,ys,i,os,n,t,x,fn,fx),
      p => v => reaches(body(t),p,v,xs,ys,i,os,n,t,x,S.Exact{},N.answer(Q.entry(os,n,t),S.word(x)),
        E.prepared(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),
        Equal.sym(S.Value,N.answer(Q.entry(os,n,t),S.word(x)),G.eval(N.refer(),E.env(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x)),S.Exact{}),
          Z.translation(os,n,t,x,scope(p,v,xs,ys,i,os,n,t,x),fn,fx)))))
