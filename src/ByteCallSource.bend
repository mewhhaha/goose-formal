import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./Capture.bend as C
import ./Contracts.bend as K
import ./EncodedScalar.bend as E
import ./FieldMemo.bend as F
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z

# The byte-record query as another captured function calls it. Its
# body has its own symbols. The cache flag is shared with the caller.
def tree(test: Bool) -> G.Expr:
  Bool.pick(G.Expr,test,K.enforce(C.body2(),R.rules()),C.body2())

def part(t: G.Expr,k: Nat) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,G.Walk{r,t,s,test,stop,found,step,finish}}}}}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

# The symbols of one captured copy are numbered from its receiver.
def receiver(t: G.Expr) -> Nat:
  match t:
    case G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,G.Walk{r,_,_,_,_,_,_,_}}}}}}}: r
    case _: 0n

def slot(k: Nat) -> Nat:
  Nat.add(k,receiver(C.body2()))

def loop(+test: Bool,n: Nat) -> G.Expr:
  +t = tree(test)
  G.walk(n,slot(26n),part(t,0n),part(t,1n),part(t,2n),part(t,3n),part(t,4n))

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def exit(test: Bool,k: Nat,r: S.Value,i: S.Value,flag: S.Value,p: S.Policy) -> S.Value:
  G.execute(part(tree(test),k),G.Bind{slot(23n),flag,G.Bind{slot(1n),i,G.Bind{slot(0n),r,G.EmptyEnv{}}}},p)

def output(+test: Bool,+v: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+p: S.Policy) ->
  {exit(test,Bool.pick(Nat,v,2n,4n),input(xs,ys),S.word(i),S.bit(f),p) == F.source(xs,ys,i,f,v,test,p) : S.Value}:
  match test v p:
    case True{} True{} S.Exact{}: {==}
    case True{} False{} S.Exact{}: {==}
    case False{} True{} S.Exact{}: {==}
    case False{} False{} S.Exact{}: {==}
    case True{} True{} S.Modulo{m}: {==}
    case True{} False{} S.Modulo{m}: {==}
    case False{} True{} S.Modulo{m}: {==}
    case False{} False{} S.Modulo{m}: {==}

# The field type goes through one inlined test, here as captured.
def encoded(r: S.Value,v: S.Value) -> S.Value:
  G.execute(G.Let{slot(27n),G.Name{0n},G.Let{slot(28n),G.Name{1n},C.body8()}},
    G.Bind{1n,v,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{})

def tested(r: S.Value,flags: S.Value,ty: S.Value) -> S.Value:
  pad = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),S.word(0n))
  S.binary(S.And{},S.Exact{},pad,encoded(r,S.widen32(ty)))

# One field, with its reads still checked one by one.
def round(+r: S.Value,+v: S.Value,yes: S.Value,no: S.Value,next: @+v:S.Value -> S.Value) -> S.Value:
  +xs = S.member(r,4n)
  S.choose(S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.choose(tested(r,T.fetch(xs,v,1n),T.fetch(xs,v,10n)),yes,S.bind(S.widen32(T.fetch(xs,v,6n)),next)),no)

def one(+test: Bool,+k: Nat,+env: G.Env,+v: S.Value,+p: S.Policy) ->
  {G.execute(loop(test,1n+k),G.Bind{slot(26n),v,env},p) ==
   round(G.lookup(env,slot(0n)),v,exit(test,2n,G.lookup(env,slot(0n)),G.lookup(env,slot(1n)),G.lookup(env,slot(23n)),p),
     exit(test,4n,G.lookup(env,slot(0n)),G.lookup(env,slot(1n)),G.lookup(env,slot(23n)),p),
     +w => G.execute(loop(test,k),G.Bind{slot(26n),w,G.Bind{slot(26n),v,env}},p)) : S.Value}:
  match test p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def chosen(+pad: Bool,+b: Bool,+hit: S.Value,+tail: S.Value) ->
  {S.choose(S.choose(S.bit(pad),S.bit(b),S.bit(False{})),hit,tail) == S.choose(S.bit(Bool.and(pad,b)),hit,tail) : S.Value}:
  match pad:
    case True{}: {==}
    case False{}: {==}

def found(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+yes: S.Value,+tail: S.Value) ->
  {S.choose(tested(input(xs,ys),S.word(S.cell(row,1n)),S.word(S.cell(row,10n))),yes,tail) ==
   S.choose(S.bit(D.field(ys,row)),yes,tail) : S.Value}:
  +i = S.link(True{},S.cell(row,10n))
  +pad = Nat.is_eq(B.single(19n,S.cell(row,1n)),0n)
  %Equal.sym(S.Value,E.query(ys,i),S.bit(E.answer(ys,i)),E.correct(ys,i)) :
    {S.choose(S.choose(S.bit(pad),_,S.bit(False{})),yes,tail) == S.choose(S.bit(D.field(ys,row)),yes,tail) : S.Value}
  chosen(pad,E.answer(ys,i),yes,tail)

def field(+sign: Cmp,+inside: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
          +yes: S.Value,+no: S.Value,next: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(tested(input(xs,ys),S.within(inside,S.word(S.cell(row,1n))),
      S.within(inside,S.word(S.cell(row,10n)))),yes,
      S.bind(S.widen32(S.within(inside,S.word(S.cell(row,6n)))),next)),no) ==
   N.step(Cmp.is_lt(sign),inside,D.field(ys,row),yes,no,next(S.word(S.link(True{},S.cell(row,6n))))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: found(xs,ys,row,yes,next(S.word(S.link(True{},S.cell(row,6n)))))
    case GT{} True{}: found(xs,ys,row,yes,next(S.word(S.link(True{},S.cell(row,6n)))))

# Every field on the chain, for any environment that still holds the
# receiver, the key and the flag.
def walk(n: Nat,+test: Bool,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+p: S.Policy,
         +rec: {G.lookup(env,slot(0n)) == input(xs,ys) : S.Value},+key: {G.lookup(env,slot(1n)) == S.word(i) : S.Value}) ->
  {G.execute(loop(test,n),G.Bind{slot(26n),S.word(j),env},p) ==
   D.scan(n,xs,ys,j,exit(test,2n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p),
     exit(test,4n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +r = input(xs,ys)
      +flag = G.lookup(env,slot(23n))
      +row = S.row_at(xs,j)
      +next = S.link(True{},S.cell(row,6n))
      +yes = exit(test,2n,r,S.word(i),flag,p)
      +no = exit(test,4n,r,S.word(i),flag,p)
      +here = G.execute(loop(test,1n+k),G.Bind{slot(26n),S.word(j),env},p)
      %walk(k,test,G.Bind{slot(26n),S.word(j),env},xs,ys,i,next,p,rec,key) :
        {here == N.step(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),D.field(ys,row),yes,no,_) : S.Value}
      %field(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),xs,ys,row,yes,no,
        +w => G.execute(loop(test,k),G.Bind{slot(26n),w,G.Bind{slot(26n),S.word(j),env}},p)) : {here == _ : S.Value}
      %rec : {here == round(_,S.word(j),exit(test,2n,_,S.word(i),flag,p),exit(test,4n,_,S.word(i),flag,p),
        +w => G.execute(loop(test,k),G.Bind{slot(26n),w,G.Bind{slot(26n),S.word(j),env}},p)) : S.Value}
      %key : {here == round(G.lookup(env,slot(0n)),S.word(j),exit(test,2n,G.lookup(env,slot(0n)),_,flag,p),
        exit(test,4n,G.lookup(env,slot(0n)),_,flag,p),
        +w => G.execute(loop(test,k),G.Bind{slot(26n),w,G.Bind{slot(26n),S.word(j),env}},p)) : S.Value}
      one(test,k,env,S.word(j),p)

# The captured body once its walk has a budget. The node table alone
# fixes that budget.
def body(+test: Bool,+xs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.expand(tree(test),G.Bind{slot(1n),S.word(0n),G.Bind{slot(0n),input(xs,[]),G.EmptyEnv{}}})

def frame(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,env: G.Env) -> G.Env:
  G.Bind{slot(1n),S.word(i),G.Bind{slot(0n),input(xs,ys),env}}

def opened(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,test: Bool,p: S.Policy,env: G.Env) -> G.Env:
  G.Bind{slot(10n),T.known(ys,i,test,p),frame(xs,ys,i,env)}

def begin(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  T.fetch(S.table(ys),S.word(i),4n)

# The body with its loop left open. The loop unfolds only after the
# statements in front of it have been read.
def head(t: G.Expr,w: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,_}}}}}}:
      G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,w}}}}}}
    case _: G.Abort{}

def budgeted(+test: Bool,+xs: List<&2,List<&2,Nat>>) ->
  {body(test,xs) == head(tree(test),loop(test,1n+S.rows(xs))) : G.Expr}:
  match test:
    case True{}: {==}
    case False{}: {==}

def before(+test: Bool,+w: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(head(tree(test),w),frame(xs,ys,i,env),p) ==
   T.start(xs,ys,i,test,p,exit(test,4n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p),
     S.seq(begin(ys,i),G.execute(w,G.Bind{slot(26n),begin(ys,i),opened(xs,ys,i,test,p,env)},p))) : S.Value}:
  match test p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def split(+test: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(body(test,xs),frame(xs,ys,i,env),p) ==
   T.start(xs,ys,i,test,p,exit(test,4n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p),
     S.seq(begin(ys,i),G.execute(loop(test,1n+S.rows(xs)),G.Bind{slot(26n),begin(ys,i),opened(xs,ys,i,test,p,env)},p))) : S.Value}:
  +w = loop(test,1n+S.rows(xs))
  %Equal.sym(G.Expr,body(test,xs),head(tree(test),w),budgeted(test,xs)) :
    {G.execute(_,frame(xs,ys,i,env),p) ==
     T.start(xs,ys,i,test,p,exit(test,4n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p),
       S.seq(begin(ys,i),G.execute(w,G.Bind{slot(26n),begin(ys,i),opened(xs,ys,i,test,p,env)},p))) : S.Value}
  before(test,w,p,xs,ys,i,env)

def entered(+inside: Bool,+test: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+env: G.Env) ->
  {S.seq(S.within(inside,S.word(j)),G.execute(loop(test,1n+S.rows(xs)),
     G.Bind{slot(26n),S.within(inside,S.word(j)),opened(xs,ys,i,test,p,env)},p)) ==
   S.within(inside,D.scan(1n+S.rows(xs),xs,ys,j,exit(test,2n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p),
     exit(test,4n,input(xs,ys),S.word(i),G.lookup(env,slot(23n)),p))) : S.Value}:
  match inside:
    case True{}: walk(1n+S.rows(xs),test,opened(xs,ys,i,test,p,env),xs,ys,i,j,p,{==},{==})
    case False{}: {==}

# The whole call is the source rule already proved for this query.
def call(+test: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+env: G.Env,
         flag: {G.lookup(env,slot(23n)) == S.bit(f) : S.Value}) ->
  {G.execute(body(test,xs),frame(xs,ys,i,env),p) == T.source(xs,ys,i,f,test,p) : S.Value}:
  +value = G.execute(body(test,xs),frame(xs,ys,i,env),p)
  +r = input(xs,ys)
  +yes = exit(test,2n,r,S.word(i),S.bit(f),p)
  +no = exit(test,4n,r,S.word(i),S.bit(f),p)
  %output(test,True{},xs,ys,i,f,p) :
    {value == T.expression(xs,ys,i,test,p,_,F.source(xs,ys,i,f,False{},test,p)) : S.Value}
  %output(test,False{},xs,ys,i,f,p) : {value == T.expression(xs,ys,i,test,p,yes,_) : S.Value}
  %flag : {value == T.expression(xs,ys,i,test,p,exit(test,2n,r,S.word(i),_,p),exit(test,4n,r,S.word(i),_,p)) : S.Value}
  %entered(Nat.is_lt(i,S.rows(ys)),test,p,xs,ys,i,D.cell(ys,i,4n),env) :
    {value == T.start(xs,ys,i,test,p,exit(test,4n,r,S.word(i),G.lookup(env,slot(23n)),p),_) : S.Value}
  split(test,p,xs,ys,i,env)
