import Base
import ./Bits.bend as B
import ./Capture.bend as T
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageFrame.bend as F
import ./StorageGraph.bend as H
import ./StorageRule.bend as R
import ./StorageStable.bend as E
import ./SizeTotal.bend as U

def stopped(r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{b,ys}: X.Flagged{Bool.not(b),ys}

def Call(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @ok: H.Need(check,s,xs,ys,D.At{i}) ->
  {G.execute(code,F.input(Y.input(xs,ys),S.word(i),env),p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}

def Walk(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+env: G.Env ->
  @r: {G.lookup(env,0n) == Y.input(xs,ys) : S.Value} -> @i: {G.lookup(env,8n) == D.index(at) : S.Value} ->
  @clear: {G.lookup(env,12n) == S.bit(False{}) : S.Value} -> @ok: H.Need(check,s,xs,ys,at) ->
  {G.execute(code,env,p) == X.value(xs,stopped(R.run(s,p,xs,ys,at))) : S.Value}

def advance(+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,S.second(S.first(t)),G.Bind{12n,S.first(S.first(t)),G.Bind{8n,S.second(t),G.Bind{13n,t,env}}}}

def back(p: S.Policy,rest: G.Expr,env: G.Env,+t: S.Value) -> S.Value:
  +a = S.first(S.first(t))
  +r = S.second(S.first(t))
  S.seq(t,S.seq(S.second(t),S.seq(a,S.seq(r,S.choose(a,S.apply(~S.pair,a,r),G.execute(rest,advance(t,env),p))))))

def flip(v: S.Value) -> S.Value:
  S.chain(v,+c => S.bind(S.second(c),+r => S.apply(~S.pair,S.invert(S.first(c)),r)))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+q => S.bind(S.second(q),+r => S.bind(S.first(q),+f =>
    S.apply(~S.pair,S.apply(~S.pair,f,r),S.choose(f,j,S.widen32(F.column(r,4n,i,6n)))))))

def answer(p: S.Policy,child: G.Expr,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  F.submit(child,p,G.Bind{9n,i,env},r,S.widen32(F.column(r,4n,i,10n)))

def change(+r: S.Value,+i: S.Value,child: S.Value) -> S.Value:
  S.choose(F.eq(S.binary(S.BitAnd{64n},S.Exact{},F.column(r,4n,i,1n),S.power(19n)),0n),flip(child),
    S.apply(~S.pair,S.bit(False{}),r))

def pass(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  back(p,rest,env,S.seq(i,push(j,i,change(r,i,answer(p,child,env,r,i)))))

def turn(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  S.choose(F.ge(j),pass(p,child,rest,env,r,j,F.borrow(r,4n,j)),S.apply(~S.pair,a,r))

def split(+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env) ->
  {G.execute(F.visit(child,rest),env,p) ==
    turn(p,child,rest,env,G.lookup(env,0n),G.lookup(env,8n),G.lookup(env,12n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def body(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
         +j: Nat,ok: Bool) -> S.Value:
  pass(p,child,rest,env,Y.input(xs,ys),S.word(j),
    S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,j)}}),S.word(j))))

def aligned(+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {turn(p,child,rest,env,Y.input(xs,ys),S.word(j),S.bit(False{})) ==
   S.choose(S.bit(D.nonnegative(j)),body(p,child,rest,env,xs,ys,j,Nat.is_lt(j,S.rows(xs))),
     X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def opened(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {F.column(Y.input(xs,ys),4n,S.word(j),k) == S.word(S.cell(S.row_at(xs,j),k)) : S.Value}:
  +v = S.word(S.cell(S.row_at(xs,j),k))
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},inside) : {S.within(_,v) == v : S.Value}
  {==}

def onward(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: X.Reply) -> X.Reply:
  R.onward(r,row,+zs => +at => R.run(s,p,xs,zs,at))

# What the remaining links need once the child has rewritten the table.
def Next(check: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>,at: D.Cursor,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{False{},_}: Unit
    case X.Flagged{True{},ys}: H.Need(check,s,xs,ys,at)

def forward(+check: Bool,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+rest: G.Expr,+env: G.Env,
            +j: Nat,+r: X.Reply,inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
            ok: Next(check,t,xs,D.At{D.wide(S.row_at(xs,j),6n)},r),more: Walk(check,t,rest,p,xs)) ->
  {back(p,rest,env,push(S.word(j),S.word(j),X.value(xs,stopped(r)))) ==
   X.value(xs,stopped(onward(t,p,xs,S.row_at(xs,j),r))) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},ys}: {==}
    case X.Flagged{True{},+ys}:
      +row = S.row_at(xs,j)
      +at : D.Cursor = D.At{D.wide(row,6n)}
      +old = X.value(xs,X.Flagged{False{},ys})
      +state = S.apply(~S.pair,old,S.widen32(S.word(S.cell(row,6n))))
      %Equal.sym(S.Value,F.column(Y.input(xs,ys),4n,S.word(j),6n),S.word(S.cell(row,6n)),opened(xs,ys,j,6n,inside)) :
        {back(p,rest,env,S.apply(~S.pair,old,S.widen32(_))) ==
         X.value(xs,stopped(R.run(t,p,xs,ys,at))) : S.Value}
      more(ys,at,advance(state,env),{==},{==},{==},ok)

def flipped(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) ->
  {flip(X.value(xs,r)) == X.value(xs,stopped(r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

def pick(+xs: List<&2,List<&2,Nat>>,+test: Bool,+a: X.Reply,+b: X.Reply) ->
  {S.choose(S.bit(test),X.value(xs,stopped(a)),X.value(xs,stopped(b))) ==
   X.value(xs,stopped(Bool.pick(X.Reply,test,a,b))) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def updated(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,take: Bool) -> X.Reply:
  Bool.pick(X.Reply,take,R.run(s,p,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),X.Flagged{True{},ys})

# The rank of the rest reads no memo cell, so it survives the child.
def transfer(+check: Bool,+op: E.Change,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +at: D.Cursor,+r: X.Reply,ok: H.Need(check,t,xs,ys,at),done: {E.reply(op,xs,ys) == r : X.Reply}) ->
  Next(check,t,xs,at,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{False{},_}: Unit{}
    case X.Flagged{True{},+zs}:
      %Equal.sym(Bool,H.valid(t,xs,zs,at),H.valid(t,xs,ys,at),H.kept(t,op,xs,ys,zs,True{},at,done)) :
        {Bool.pick(Bool,check,_,True{}) == True{} : Bool}
      ok

def Later(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,take: Bool) -> Type:
  H.Need(check,t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}) &
  {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}),True{}) == True{} : Bool}

def guarded(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+take: Bool,live: {D.nonnegative(j) == True{} : Bool},ok: H.Need(check,S.Visit{s,t},xs,ys,D.At{j}),
            active: {D.active(S.row_at(xs,j)) == take : Bool}) -> Later(check,s,t,xs,ys,j,take):
  match check take:
    case False{} True{}: ({==},{==})
    case False{} False{}: ({==},{==})
    case True{} _:
      +row = S.row_at(xs,j)
      +key = H.valid(s,xs,ys,D.At{D.wide(row,10n)})
      +next = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
      +a = Bool.pick(Bool,D.active(row),key,True{})
      +both = U.right(Nat.is_lt(j,S.rows(xs)),Bool.and(a,next),H.links(s,t,xs,ys,j,live,ok))
      %active : H.Need(True{},t,xs,ys,D.At{D.wide(row,6n)}) & {Bool.pick(Bool,_,key,True{}) == True{} : Bool}
      (U.right(a,next,both),U.left(a,next,both))

def later(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+j: Nat,+take: Bool,ok: H.Need(check,t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)})) ->
  Next(check,t,xs,D.At{D.wide(S.row_at(xs,j),6n)},updated(s,p,xs,ys,j,take)):
  match take:
    case False{}: ok
    case True{}:
      +row = S.row_at(xs,j)
      +op : E.Change = E.Run{s,p,D.At{D.wide(row,10n)}}
      transfer(check,op,t,xs,ys,D.At{D.wide(row,6n)},R.run(s,p,xs,ys,D.At{D.wide(row,10n)}),ok,{==})

def changed(+check: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+env: G.Env,+j: Nat,+take: Bool,
            sub: {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}),True{}) == True{} : Bool},
            ih: Call(check,s,code,p,xs)) ->
  {S.choose(S.bit(take),flip(F.submit(code,p,env,Y.input(xs,ys),S.word(D.wide(S.row_at(xs,j),10n)))),
     X.value(xs,X.Flagged{False{},ys})) == X.value(xs,stopped(updated(s,p,xs,ys,j,take))) : S.Value}:
  match take:
    case False{}: {==}
    case True{}:
      +k = D.wide(S.row_at(xs,j),10n)
      +r = R.run(s,p,xs,ys,D.At{k})
      %Equal.sym(S.Value,F.submit(code,p,env,Y.input(xs,ys),S.word(k)),X.value(xs,r),ih(ys,k,env,sub)) :
        {flip(_) == X.value(xs,stopped(r)) : S.Value}
      flipped(xs,r)

def taken(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +code: G.Expr,+rest: G.Expr,+env: G.Env,+j: Nat,+inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
          ok: Later(check,s,t,xs,ys,j,D.active(S.row_at(xs,j))),ih: Call(check,s,code,p,xs),more: Walk(check,t,rest,p,xs)) ->
  {body(p,code,rest,env,xs,ys,j,True{}) ==
   X.value(xs,stopped(onward(t,p,xs,S.row_at(xs,j),updated(s,p,xs,ys,j,D.active(S.row_at(xs,j)))))) : S.Value}:
  (after,sub) = ok
  +r = Y.input(xs,ys)
  +v = S.word(j)
  +row = S.row_at(xs,j)
  +take = D.active(row)
  +scope : G.Env = G.Bind{9n,v,env}
  +out = updated(s,p,xs,ys,j,take)
  +goal = X.value(xs,stopped(onward(t,p,xs,row,out)))
  +skip = S.apply(~S.pair,S.bit(False{}),r)
  +item = flip(F.submit(code,p,scope,r,S.widen32(F.column(r,4n,v,10n))))
  %Equal.sym(S.Value,F.column(r,4n,v,1n),S.word(S.cell(row,1n)),opened(xs,ys,j,1n,inside)) :
    {back(p,rest,env,push(v,v,S.choose(F.eq(S.binary(S.BitAnd{64n},S.Exact{},_,S.power(19n)),0n),item,skip))) == goal : S.Value}
  %Equal.sym(S.Value,F.column(r,4n,v,10n),S.word(S.cell(row,10n)),opened(xs,ys,j,10n,inside)) :
    {back(p,rest,env,push(v,v,S.choose(S.bit(take),flip(F.submit(code,p,scope,r,S.widen32(_))),skip))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(take),flip(F.submit(code,p,scope,r,S.word(D.wide(row,10n)))),skip),
    X.value(xs,stopped(out)),changed(check,s,p,xs,ys,code,scope,j,take,sub,ih)) :
    {back(p,rest,env,push(v,v,_)) == goal : S.Value}
  forward(check,t,p,xs,rest,env,j,out,inside,later(check,s,t,p,xs,ys,j,take,after),more)

def checked(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+rest: G.Expr,+env: G.Env,+j: Nat,+live: Bool,+inside: Bool,
            sign: {D.nonnegative(j) == live : Bool},bound: {Nat.is_lt(j,S.rows(xs)) == inside : Bool},
            ok: H.Need(check,S.Visit{s,t},xs,ys,D.At{j}),ih: Call(check,s,code,p,xs),more: Walk(check,t,rest,p,xs)) ->
  {S.choose(S.bit(live),body(p,code,rest,env,xs,ys,j,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,stopped(Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,
     onward(t,p,xs,S.row_at(xs,j),updated(s,p,xs,ys,j,D.active(S.row_at(xs,j)))),X.Failed{}),X.Flagged{True{},ys}))) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      taken(check,s,t,p,xs,ys,code,rest,env,j,bound,guarded(check,s,t,xs,ys,j,D.active(S.row_at(xs,j)),sign,ok,{==}),ih,more)

def located(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+rest: G.Expr,+env: G.Env,+at: D.Cursor,ok: H.Need(check,S.Visit{s,t},xs,ys,at),
            ih: Call(check,s,code,p,xs),more: Walk(check,t,rest,p,xs)) ->
  {turn(p,code,rest,env,Y.input(xs,ys),D.index(at),S.bit(False{})) ==
   X.value(xs,stopped(R.run(S.Visit{s,t},p,xs,ys,at))) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+j}:
      %Equal.sym(S.Value,turn(p,code,rest,env,Y.input(xs,ys),S.word(j),S.bit(False{})),
        S.choose(S.bit(D.nonnegative(j)),body(p,code,rest,env,xs,ys,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})),
        aligned(p,code,rest,env,xs,ys,j)) : {_ == X.value(xs,stopped(R.run(S.Visit{s,t},p,xs,ys,D.At{j}))) : S.Value}
      checked(check,s,t,p,xs,ys,code,rest,env,j,D.nonnegative(j),Nat.is_lt(j,S.rows(xs)),{==},{==},ok,ih,more)

def simulate(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+code: G.Expr,+rest: G.Expr,
             ih: Call(check,s,code,p,xs),more: Walk(check,t,rest,p,xs)) ->
  Walk(check,S.Visit{s,t},F.visit(code,rest),p,xs):
  +ys => +at => +env => r => c => clear => ok =>
    +owner = Y.input(xs,ys)
    +goal = X.value(xs,stopped(R.run(S.Visit{s,t},p,xs,ys,at)))
    %Equal.sym(S.Value,G.execute(F.visit(code,rest),env,p),
      turn(p,code,rest,env,G.lookup(env,0n),G.lookup(env,8n),G.lookup(env,12n)),split(p,code,rest,env)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,0n),owner,r) :
      {turn(p,code,rest,env,_,G.lookup(env,8n),G.lookup(env,12n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,8n),D.index(at),c) :
      {turn(p,code,rest,env,owner,_,G.lookup(env,12n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,12n),S.bit(False{}),clear) :
      {turn(p,code,rest,env,owner,D.index(at),_) == goal : S.Value}
    located(check,s,t,p,xs,ys,code,rest,env,at,ok,ih,more)
