import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./RelativeBranch.bend as B
import ./RelativeFrame.bend as F
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageGraph.bend as H
import ./StorageStable.bend as E

# A scan keeps the index of the type that owns the fields. The source
# reads its kind again for each field, after the children rewrote the
# table, so both facts about that row travel with the scan.
def Row(ys: List<&2,List<&2,Nat>>,i: Nat,tuple: Bool) -> Type:
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} & {B.tupled(ys,i) == tuple : Bool}

def Call(+check: Bool,+s: S.Schedule,+code: G.Expr,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env -> @ok: H.Need(check,s,xs,ys,D.At{i}) ->
  {G.execute(code,F.input(Y.input(xs,ys),S.word(i),S.bit(own),env),p) ==
   X.value(xs,Q.run(s,own,p,False{},xs,ys,D.At{i})) : S.Value}

def Walk(+check: Bool,+s: S.Schedule,+code: G.Expr,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+i: Nat -> @+tuple: Bool -> @+env: G.Env ->
  @r: {G.lookup(env,0n) == Y.input(xs,ys) : S.Value} -> @o: {G.lookup(env,2n) == S.bit(own) : S.Value} ->
  @v: {G.lookup(env,8n) == S.word(i) : S.Value} -> @c: {G.lookup(env,10n) == D.index(at) : S.Value} ->
  @clear: {G.lookup(env,15n) == S.bit(False{}) : S.Value} -> @row: Row(ys,i,tuple) -> @ok: H.Need(check,s,xs,ys,at) ->
  {G.execute(code,env,p) == X.value(xs,Q.run(s,own,p,tuple,xs,ys,at)) : S.Value}

def advance(+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,S.second(S.first(t)),G.Bind{15n,S.first(S.first(t)),G.Bind{10n,S.second(t),G.Bind{16n,t,env}}}}

def back(p: S.Policy,rest: G.Expr,env: G.Env,+t: S.Value) -> S.Value:
  +a = S.first(S.first(t))
  +r = S.second(S.first(t))
  S.seq(t,S.seq(S.second(t),S.seq(a,S.seq(r,S.choose(a,S.apply(~S.pair,a,r),G.execute(rest,advance(t,env),p))))))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+q => S.bind(S.second(q),+r => S.bind(S.first(q),+f =>
    S.apply(~S.pair,S.apply(~S.pair,f,r),S.choose(f,j,S.widen32(F.column(r,4n,i,6n)))))))

def answer(p: S.Policy,child: G.Expr,env: G.Env,+r: S.Value,+o: S.Value,+i: S.Value) -> S.Value:
  F.submit(child,p,G.Bind{11n,i,env},r,S.widen32(F.column(r,4n,i,10n)),o)

def gate(flags: S.Value,kind: S.Value,of: S.Value) -> S.Value:
  F.both(F.eq(S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),0n),S.invert(F.both(F.eq(kind,13n),F.eq(of,7n))))

def change(+r: S.Value,v: S.Value,+i: S.Value,child: S.Value) -> S.Value:
  S.choose(gate(F.column(r,4n,i,1n),F.column(r,5n,v,0n),F.kind(r,S.widen32(F.column(r,4n,i,10n)))),child,
    S.apply(~S.pair,S.bit(False{}),r))

def pass(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,o: S.Value,v: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  back(p,rest,env,S.seq(i,push(j,i,change(r,v,i,answer(p,child,env,r,o,i)))))

def turn(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,o: S.Value,v: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  S.choose(F.ge(j),pass(p,child,rest,env,r,o,v,j,F.borrow(r,4n,j)),S.apply(~S.pair,a,r))

# What a visit does with the triple that its step returned.
def turned(+p: S.Policy,+rest: G.Expr,+env: G.Env,+t: S.Value) -> S.Value:
  +a = S.first(S.first(t))
  +r = S.second(S.first(t))
  S.seq(S.second(t),S.seq(a,S.seq(r,S.choose(a,S.apply(~S.pair,a,r),G.execute(rest,advance(t,env),p)))))

# One visit around a gate and a step that both stay opaque.
def shell(+p: S.Policy,+gate: G.Expr,+step: G.Expr,+rest: G.Expr,+env: G.Env,+t: S.Value,
          plain: {G.replaces(16n,step) == False{} : Bool},same: {G.execute(step,env,p) == t : S.Value}) ->
  {G.execute(G.If{gate,G.Let{16n,step,G.Let{10n,G.Second{G.Name{16n}},G.Let{15n,G.First{G.First{G.Name{16n}}},
      G.Let{0n,G.Second{G.First{G.Name{16n}}},G.If{G.Name{15n},G.Pair{G.Name{15n},G.Name{0n}},rest}}}}},
      G.Pair{G.Name{15n},G.Name{0n}}},env,p) ==
   S.choose(G.execute(gate,env,p),back(p,rest,env,t),
     S.apply(~S.pair,G.lookup(env,15n),G.lookup(env,0n))) : S.Value}:
  +g = G.execute(gate,env,p)
  +out = S.apply(~S.pair,G.lookup(env,15n),G.lookup(env,0n))
  %Equal.sym(Bool,G.replaces(16n,step),False{},plain) :
    {S.choose(g,S.stage(_,G.execute(step,env,p),+v => turned(p,rest,env,v)),out) == S.choose(g,back(p,rest,env,t),out) : S.Value}
  %Equal.sym(S.Value,G.execute(step,env,p),t,same) :
    {S.choose(g,S.seq(_,turned(p,rest,env,_)),out) == S.choose(g,back(p,rest,env,t),out) : S.Value}
  {==}

def test(+p: S.Policy,+env: G.Env) -> {G.execute(N.relative_gate(),env,p) == F.ge(G.lookup(env,10n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def stepped(+p: S.Policy,child: G.Expr,+env: G.Env,+r: S.Value,o: S.Value,v: S.Value,+j: S.Value) -> S.Value:
  +i = F.borrow(r,4n,j)
  S.seq(i,push(j,i,change(r,v,i,answer(p,child,env,r,o,i))))

def step(+p: S.Policy,+child: G.Expr,+env: G.Env) ->
  {G.execute(G.plug(N.relative_step(),0n,child),env,p) ==
   stepped(p,child,env,G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,8n),G.lookup(env,10n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def split(+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env) ->
  {G.execute(F.visit(child,rest),env,p) ==
    turn(p,child,rest,env,G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,8n),G.lookup(env,10n),G.lookup(env,15n)) : S.Value}:
  +t = stepped(p,child,env,G.lookup(env,0n),G.lookup(env,2n),G.lookup(env,8n),G.lookup(env,10n))
  %test(p,env) : {G.execute(F.visit(child,rest),env,p) ==
    S.choose(_,back(p,rest,env,t),S.apply(~S.pair,G.lookup(env,15n),G.lookup(env,0n))) : S.Value}
  shell(p,N.relative_gate(),G.plug(N.relative_step(),0n,child),rest,env,t,{==},step(p,child,env))

def body(+p: S.Policy,child: G.Expr,rest: G.Expr,+env: G.Env,+own: Bool,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
         +i: Nat,+j: Nat,ok: Bool) -> S.Value:
  pass(p,child,rest,env,Y.input(xs,ys),S.bit(own),S.word(i),S.word(j),
    S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,j)}}),S.word(j))))

def aligned(+p: S.Policy,+child: G.Expr,+rest: G.Expr,+env: G.Env,+own: Bool,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat) ->
  {turn(p,child,rest,env,Y.input(xs,ys),S.bit(own),S.word(i),S.word(j),S.bit(False{})) ==
   S.choose(S.bit(D.nonnegative(j)),body(p,child,rest,env,own,xs,ys,i,j,Nat.is_lt(j,S.rows(xs))),
     X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def opened(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}) ->
  {F.column(Y.input(xs,ys),4n,S.word(j),k) == S.word(S.cell(S.row_at(xs,j),k)) : S.Value}:
  +v = S.word(S.cell(S.row_at(xs,j),k))
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},inside) : {S.within(_,v) == v : S.Value}
  {==}

def either(+a: Bool,+b: Bool) -> {F.either(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def settle(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+out: Bool,
           same: {X.outside(k,ys) == out : Bool}) ->
  {S.choose(S.bit(out),S.word(0n),F.column(Y.input(xs,ys),5n,S.word(k),0n)) ==
   S.word(Bool.pick(Nat,out,0n,S.cell(S.row_at(ys,k),0n))) : S.Value}:
  match out:
    case True{}: {==}
    case False{}: B.opened(xs,ys,k,0n,H.inside(k,ys,same))

# The kind callee reads zero outside the table, like the rule.
def kinded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat) ->
  {F.kind(Y.input(xs,ys),S.word(k)) == S.word(Q.kind(ys,k)) : S.Value}:
  %Equal.sym(S.Value,F.either(S.bit(Cmp.is_lt(Z.compare(k,0n))),S.bit(Cmp.is_ge(Z.compare(k,S.rows(ys))))),S.bit(X.outside(k,ys)),
    either(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(k,S.rows(ys))))) :
    {S.choose(_,S.word(0n),F.column(Y.input(xs,ys),5n,S.word(k),0n)) == S.word(Q.kind(ys,k)) : S.Value}
  settle(xs,ys,k,X.outside(k,ys),{==})

def gated(+a: Bool,+t: Bool,+b: Bool) ->
  {F.both(S.bit(a),S.invert(F.both(S.bit(t),S.bit(b)))) == S.bit(Bool.and(a,Bool.not(Bool.and(t,b)))) : S.Value}:
  match a t b:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def counted(+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+i: Nat,
            same: {B.tupled(ys,i) == tuple : Bool}) ->
  {gate(S.word(S.cell(row,1n)),S.word(S.cell(S.row_at(ys,i),0n)),S.word(Q.kind(ys,D.wide(row,10n)))) ==
   S.bit(Q.active(tuple,ys,row)) : S.Value}:
  %same : {gate(S.word(S.cell(row,1n)),S.word(S.cell(S.row_at(ys,i),0n)),S.word(Q.kind(ys,D.wide(row,10n)))) ==
    S.bit(Q.active(_,ys,row)) : S.Value}
  gated(D.active(row),B.tupled(ys,i),Nat.is_eq(Q.kind(ys,D.wide(row,10n)),7n))

def onward(+s: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,r: X.Reply) -> X.Reply:
  Q.onward(r,row,+zs => +at => Q.run(s,own,p,tuple,xs,zs,at))

# What the remaining links need once the child has rewritten the table.
def Next(check: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>,i: Nat,tuple: Bool,at: D.Cursor,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{True{},_}: Unit
    case X.Flagged{False{},ys}: H.Need(check,s,xs,ys,at) & Row(ys,i,tuple)

def forward(+check: Bool,+t: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+rest: G.Expr,+env: G.Env,
            +i: Nat,+j: Nat,+r: X.Reply,inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
            o: {G.lookup(env,2n) == S.bit(own) : S.Value},v: {G.lookup(env,8n) == S.word(i) : S.Value},
            ok: Next(check,t,xs,i,tuple,D.At{D.wide(S.row_at(xs,j),6n)},r),more: Walk(check,t,rest,own,p,xs)) ->
  {back(p,rest,env,push(S.word(j),S.word(j),X.value(xs,r))) ==
   X.value(xs,onward(t,own,p,tuple,xs,S.row_at(xs,j),r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      (need,kept) = ok
      +row = S.row_at(xs,j)
      +at : D.Cursor = D.At{D.wide(row,6n)}
      +old = X.value(xs,X.Flagged{False{},ys})
      +state = S.apply(~S.pair,old,S.widen32(S.word(S.cell(row,6n))))
      %Equal.sym(S.Value,F.column(Y.input(xs,ys),4n,S.word(j),6n),S.word(S.cell(row,6n)),opened(xs,ys,j,6n,inside)) :
        {back(p,rest,env,S.apply(~S.pair,old,S.widen32(_))) ==
         X.value(xs,Q.run(t,own,p,tuple,xs,ys,at)) : S.Value}
      more(ys,at,i,tuple,advance(state,env),{==},o,v,{==},{==},kept,need)

def updated(+s: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,take: Bool) -> X.Reply:
  Bool.pick(X.Reply,take,Q.run(s,own,p,False{},xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),X.Flagged{False{},ys})

# The rank of the rest and the kind of the owning type are both outside
# the memo cells, so they survive the child.
def transfer(+check: Bool,+op: E.Change,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+tuple: Bool,
             +at: D.Cursor,+r: X.Reply,ok: H.Need(check,t,xs,ys,at),row: Row(ys,i,tuple),+done: {E.reply(op,xs,ys) == r : X.Reply}) ->
  Next(check,t,xs,i,tuple,at,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},_}: Unit{}
    case X.Flagged{False{},+zs}:
      (inside,same) = row
      ((%Equal.sym(Bool,H.valid(t,xs,zs,at),H.valid(t,xs,ys,at),H.kept(t,op,xs,ys,zs,False{},at,done)) :
        {Bool.pick(Bool,check,_,True{}) == True{} : Bool} ok),
       ((%Equal.sym(Nat,S.rows(zs),S.rows(ys),H.count(op,xs,ys,zs,False{},done)) : {Nat.is_lt(i,_) == True{} : Bool} inside),
        (%Equal.sym(Nat,S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(ys,i),0n),H.read(op,xs,ys,zs,False{},i,0n,done,{==})) :
          {Nat.is_eq(_,13n) == tuple : Bool} same)))

def Later(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,take: Bool) -> Type:
  H.Need(check,t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}) &
  {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}),True{}) == True{} : Bool}

def either_way(+a: Bool) -> {Bool.pick(Bool,a,True{},True{}) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def guarded(+check: Bool,+s: S.Schedule,+t: S.Schedule,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,live: {D.nonnegative(j) == True{} : Bool},ok: H.Need(check,S.Visit{s,t},xs,ys,D.At{j})) ->
  Later(check,s,t,xs,ys,j,Q.active(tuple,ys,S.row_at(xs,j))):
  match check:
    case False{}: ({==},either_way(Q.active(tuple,ys,S.row_at(xs,j))))
    case True{}:
      +row = S.row_at(xs,j)
      +key = H.valid(s,xs,ys,D.At{D.wide(row,10n)})
      +next = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
      +a = Bool.pick(Bool,D.active(row),key,True{})
      +both = U.right(Nat.is_lt(j,S.rows(xs)),Bool.and(a,next),H.links(s,t,xs,ys,j,live,ok))
      (U.right(a,next,both),L.narrower(D.active(row),Bool.not(Bool.and(tuple,Nat.is_eq(Q.kind(ys,D.wide(row,10n)),7n))),key,U.left(a,next,both)))

def later(+check: Bool,+s: S.Schedule,+t: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+tuple: Bool,+j: Nat,+take: Bool,
          ok: H.Need(check,t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}),row: Row(ys,i,tuple)) ->
  Next(check,t,xs,i,tuple,D.At{D.wide(S.row_at(xs,j),6n)},updated(s,own,p,xs,ys,j,take)):
  match take:
    case False{}: (ok,row)
    case True{}:
      +key : D.Cursor = D.At{D.wide(S.row_at(xs,j),10n)}
      +op : E.Change = E.Relative{s,own,p,False{},key}
      transfer(check,op,t,xs,ys,i,tuple,D.At{D.wide(S.row_at(xs,j),6n)},Q.run(s,own,p,False{},xs,ys,key),ok,row,{==})

def changed(+check: Bool,+s: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+env: G.Env,+j: Nat,+take: Bool,
            sub: {Bool.pick(Bool,take,Bool.pick(Bool,check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}),True{}) == True{} : Bool},
            ih: Call(check,s,code,own,p,xs)) ->
  {S.choose(S.bit(take),F.submit(code,p,env,Y.input(xs,ys),S.word(D.wide(S.row_at(xs,j),10n)),S.bit(own)),
     X.value(xs,X.Flagged{False{},ys})) == X.value(xs,updated(s,own,p,xs,ys,j,take)) : S.Value}:
  match take:
    case False{}: {==}
    case True{}: ih(ys,D.wide(S.row_at(xs,j),10n),env,sub)

def taken(+check: Bool,+s: S.Schedule,+t: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +code: G.Expr,+rest: G.Expr,+env: G.Env,+i: Nat,+j: Nat,+inside: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
          o: {G.lookup(env,2n) == S.bit(own) : S.Value},v: {G.lookup(env,8n) == S.word(i) : S.Value},
          +home: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+same: {B.tupled(ys,i) == tuple : Bool},
          ok: Later(check,s,t,xs,ys,j,Q.active(tuple,ys,S.row_at(xs,j))),
          ih: Call(check,s,code,own,p,xs),more: Walk(check,t,rest,own,p,xs)) ->
  {body(p,code,rest,env,own,xs,ys,i,j,True{}) ==
   X.value(xs,onward(t,own,p,tuple,xs,S.row_at(xs,j),updated(s,own,p,xs,ys,j,Q.active(tuple,ys,S.row_at(xs,j))))) : S.Value}:
  (after,sub) = ok
  +r = Y.input(xs,ys)
  +w = S.word(j)
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +take = Q.active(tuple,ys,row)
  +scope : G.Env = G.Bind{11n,w,env}
  +out = updated(s,own,p,xs,ys,j,take)
  +goal = X.value(xs,onward(t,own,p,tuple,xs,row,out))
  +skip = S.apply(~S.pair,S.bit(False{}),r)
  +item = F.submit(code,p,scope,r,S.widen32(F.column(r,4n,w,10n)),S.bit(own))
  +kind = F.column(r,5n,S.word(i),0n)
  +of = F.kind(r,S.widen32(F.column(r,4n,w,10n)))
  %Equal.sym(S.Value,F.column(r,4n,w,1n),S.word(S.cell(row,1n)),opened(xs,ys,j,1n,inside)) :
    {back(p,rest,env,push(w,w,S.choose(gate(_,kind,of),item,skip))) == goal : S.Value}
  %Equal.sym(S.Value,kind,S.word(S.cell(S.row_at(ys,i),0n)),B.opened(xs,ys,i,0n,home)) :
    {back(p,rest,env,push(w,w,S.choose(gate(S.word(S.cell(row,1n)),_,of),item,skip))) == goal : S.Value}
  +own_kind = S.word(S.cell(S.row_at(ys,i),0n))
  %Equal.sym(S.Value,F.column(r,4n,w,10n),S.word(S.cell(row,10n)),opened(xs,ys,j,10n,inside)) :
    {back(p,rest,env,push(w,w,S.choose(gate(S.word(S.cell(row,1n)),own_kind,F.kind(r,S.widen32(_))),
      F.submit(code,p,scope,r,S.widen32(_),S.bit(own)),skip))) == goal : S.Value}
  +call = F.submit(code,p,scope,r,S.word(k),S.bit(own))
  %Equal.sym(S.Value,F.kind(r,S.word(k)),S.word(Q.kind(ys,k)),kinded(xs,ys,k)) :
    {back(p,rest,env,push(w,w,S.choose(gate(S.word(S.cell(row,1n)),own_kind,_),call,skip))) == goal : S.Value}
  %Equal.sym(S.Value,gate(S.word(S.cell(row,1n)),own_kind,S.word(Q.kind(ys,k))),S.bit(take),counted(tuple,xs,ys,row,i,same)) :
    {back(p,rest,env,push(w,w,S.choose(_,call,skip))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(take),call,skip),X.value(xs,out),changed(check,s,own,p,xs,ys,code,scope,j,take,sub,ih)) :
    {back(p,rest,env,push(w,w,_)) == goal : S.Value}
  forward(check,t,own,p,tuple,xs,rest,env,i,j,out,inside,o,v,later(check,s,t,own,p,xs,ys,i,tuple,j,take,after,(home,same)),more)

def checked(+check: Bool,+s: S.Schedule,+t: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+rest: G.Expr,+env: G.Env,+i: Nat,+j: Nat,+live: Bool,+inside: Bool,
            sign: {D.nonnegative(j) == live : Bool},bound: {Nat.is_lt(j,S.rows(xs)) == inside : Bool},
            o: {G.lookup(env,2n) == S.bit(own) : S.Value},v: {G.lookup(env,8n) == S.word(i) : S.Value},row: Row(ys,i,tuple),
            ok: H.Need(check,S.Visit{s,t},xs,ys,D.At{j}),ih: Call(check,s,code,own,p,xs),more: Walk(check,t,rest,own,p,xs)) ->
  {S.choose(S.bit(live),body(p,code,rest,env,own,xs,ys,i,j,inside),X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,
     onward(t,own,p,tuple,xs,S.row_at(xs,j),updated(s,own,p,xs,ys,j,Q.active(tuple,ys,S.row_at(xs,j)))),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      (home,same) = row
      taken(check,s,t,own,p,tuple,xs,ys,code,rest,env,i,j,bound,o,v,home,same,guarded(check,s,t,tuple,xs,ys,j,sign,ok),ih,more)

def located(+check: Bool,+s: S.Schedule,+t: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +code: G.Expr,+rest: G.Expr,+env: G.Env,+i: Nat,+at: D.Cursor,
            o: {G.lookup(env,2n) == S.bit(own) : S.Value},v: {G.lookup(env,8n) == S.word(i) : S.Value},row: Row(ys,i,tuple),
            ok: H.Need(check,S.Visit{s,t},xs,ys,at),
            ih: Call(check,s,code,own,p,xs),more: Walk(check,t,rest,own,p,xs)) ->
  {turn(p,code,rest,env,Y.input(xs,ys),S.bit(own),S.word(i),D.index(at),S.bit(False{})) ==
   X.value(xs,Q.run(S.Visit{s,t},own,p,tuple,xs,ys,at)) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+j}:
      %Equal.sym(S.Value,turn(p,code,rest,env,Y.input(xs,ys),S.bit(own),S.word(i),S.word(j),S.bit(False{})),
        S.choose(S.bit(D.nonnegative(j)),body(p,code,rest,env,own,xs,ys,i,j,Nat.is_lt(j,S.rows(xs))),X.value(xs,X.Flagged{False{},ys})),
        aligned(p,code,rest,env,own,xs,ys,i,j)) : {_ == X.value(xs,Q.run(S.Visit{s,t},own,p,tuple,xs,ys,D.At{j})) : S.Value}
      checked(check,s,t,own,p,tuple,xs,ys,code,rest,env,i,j,D.nonnegative(j),Nat.is_lt(j,S.rows(xs)),{==},{==},o,v,row,ok,ih,more)

def simulate(+check: Bool,+s: S.Schedule,+t: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+code: G.Expr,+rest: G.Expr,
             ih: Call(check,s,code,own,p,xs),more: Walk(check,t,rest,own,p,xs)) ->
  Walk(check,S.Visit{s,t},F.visit(code,rest),own,p,xs):
  +ys => +at => +i => +tuple => +env => r => +o => +v => c => clear => row => ok =>
    +owner = Y.input(xs,ys)
    +a = G.lookup(env,2n)
    +b = G.lookup(env,8n)
    +goal = X.value(xs,Q.run(S.Visit{s,t},own,p,tuple,xs,ys,at))
    %Equal.sym(S.Value,G.execute(F.visit(code,rest),env,p),
      turn(p,code,rest,env,G.lookup(env,0n),a,b,G.lookup(env,10n),G.lookup(env,15n)),split(p,code,rest,env)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,0n),owner,r) :
      {turn(p,code,rest,env,_,a,b,G.lookup(env,10n),G.lookup(env,15n)) == goal : S.Value}
    %Equal.sym(S.Value,a,S.bit(own),o) :
      {turn(p,code,rest,env,owner,_,b,G.lookup(env,10n),G.lookup(env,15n)) == goal : S.Value}
    %Equal.sym(S.Value,b,S.word(i),v) :
      {turn(p,code,rest,env,owner,S.bit(own),_,G.lookup(env,10n),G.lookup(env,15n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,10n),D.index(at),c) :
      {turn(p,code,rest,env,owner,S.bit(own),S.word(i),_,G.lookup(env,15n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,15n),S.bit(False{}),clear) :
      {turn(p,code,rest,env,owner,S.bit(own),S.word(i),D.index(at),_) == goal : S.Value}
    located(check,s,t,own,p,tuple,xs,ys,code,rest,env,i,at,o,v,row,ok,ih,more)
