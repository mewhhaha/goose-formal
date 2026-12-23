import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./LinkedGuard.bend as J
import ./VisitAgreement.bend as V
import ./Names.bend as N
import ./Contracts.bend as Calls
import ./NSName.bend as Y
import ./TokenRanges.bend as O

def nodes(ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{4n,S.Table{ys},S.EmptyRecord{}}

def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,Calls.enforce(C.tree(),R.rules()),C.tree())

def policy(checked: Bool, p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,checked,S.Exact{},p)

def cycle(+checked: Bool, n: Nat, links: Nat, +env: G.Env, p: S.Policy) -> S.Value:
  +raw = G.descend(n,links,V.find(tree(checked)))
  G.execute(G.rank_scopes(raw,env),env,policy(checked,p))

def callee(checked: Bool, +env: G.Env, p: S.Policy) -> S.Value:
  Bool.pick(S.Value,checked,Y.compare(env),Y.run(env,p))

def invoke(checked: Bool, +program: S.Value, +a: S.Value, +b: S.Value, env: G.Env, p: S.Policy) -> S.Value:
  base : G.Env = G.Bind{2n+Y.first(),b,G.Bind{1n+Y.first(),a,G.Bind{Y.first(),program,env}}}
  S.seq(program,S.seq(a,S.seq(b,callee(checked,base,p))))

def finish(+row: S.Value, test: S.Value, more: S.Value) -> S.Value:
  +tag = S.binary(S.Eq{},S.Exact{},S.widen32(S.member(row,2n)),S.word(2n))
  +flag = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.member(row,1n),S.word(32n)),S.word(0n))
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},tag,flag),test),S.widen32(S.member(row,12n)),more)

def row(program: S.Value, at: S.Value) -> S.Value:
  S.apply(~S.index,S.member(program,4n),S.widen32(at))

def back(+r: S.Value, env: G.Env) -> G.Env:
  G.Bind{3n,S.member(r,6n),G.Bind{4n,r,env}}

def pass(checked: Bool, +program: S.Value, +at: S.Value, b: S.Value, env: G.Env, p: S.Policy, more: S.Value) -> S.Value:
  +r = row(program,at)
  +a = S.widen32(S.member(r,3n))
  +test = invoke(checked,program,a,b,G.Bind{4n,r,env},p)
  S.choose(S.binary(S.SignedGe32{},S.Exact{},at,S.word(0n)),S.seq(r,finish(r,test,S.seq(S.member(r,6n),more))),S.boundary(True{},0n))

def one(+checked: Bool, +n: Nat, +links: Nat, +env: G.Env, +p: S.Policy) ->
  {cycle(checked,1n+n,links,env,p) ==
   pass(checked,G.lookup(env,0n),G.lookup(env,3n),G.lookup(env,2n),env,p,
     cycle(checked,n,links,back(row(G.lookup(env,0n),G.lookup(env,3n)),env),p)) : S.Value}:
  match checked p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def evaluated(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat, +p: S.Policy) ->
  {G.eval(tree(checked),C.inputs(data,xs,ys,root,aliases,token),policy(checked,p)) ==
   V.before(C.inputs(data,xs,ys,root,aliases,token),cycle(checked,1n+S.rows(ys),1n+S.rows(ys),
    V.start(C.inputs(data,xs,ys,root,aliases,token)),p)) : S.Value}:
  match checked p:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def compare(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +env: G.Env, +p: S.Policy) ->
  {invoke(checked,Y.program(data,xs,nodes(ys)),S.word(a),S.word(b),env,p) ==
   N.plain(Nat.is_eq(a,b),data,N.load(xs,a),N.load(xs,b)) : S.Value}:
  match checked:
    case False{}: Y.exact(p,data,xs,nodes(ys),a,b,env)
    case True{}: Y.call(data,xs,nodes(ys),a,b,env)

def rebind(+checked: Bool, +n: Nat, +links: Nat, +env: G.Env, +p: S.Policy,
           +program: S.Value, +at: S.Value, +b: S.Value,
           e0: {G.lookup(env,0n) == program : S.Value},
           e3: {G.lookup(env,3n) == at : S.Value},
           e2: {G.lookup(env,2n) == b : S.Value}) ->
  {cycle(checked,1n+n,links,env,p) ==
   pass(checked,program,at,b,env,p,cycle(checked,n,links,back(row(program,at),env),p)) : S.Value}:
  %e2 : {cycle(checked,1n+n,links,env,p) ==
        pass(checked,program,at,_,env,p,cycle(checked,n,links,back(row(program,at),env),p)) : S.Value}
    %e3 : {cycle(checked,1n+n,links,env,p) ==
        pass(checked,program,_,G.lookup(env,2n),env,p,
          cycle(checked,n,links,back(row(program,_),env),p)) : S.Value}
      %e0 : {cycle(checked,1n+n,links,env,p) ==
        pass(checked,_,G.lookup(env,3n),G.lookup(env,2n),env,p,
          cycle(checked,n,links,back(row(_,G.lookup(env,3n)),env),p)) : S.Value}
        one(checked,n,links,env,p)

def match_name(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +env: G.Env, +p: S.Policy) ->
  {invoke(checked,Y.program(data,xs,nodes(ys)),S.word(a),S.word(b),env,p) ==
   M.fn18718(Y.program(data,xs,nodes(ys)),S.word(a),S.word(b)) : S.Value}:
  %Equal.sym(S.Value,M.fn18718(Y.program(data,xs,nodes(ys)),S.word(a),S.word(b)),
    N.plain(Nat.is_eq(a,b),data,N.load(xs,a),N.load(xs,b)),Y.shallow(data,xs,nodes(ys),a,b)) :
    {invoke(checked,Y.program(data,xs,nodes(ys)),S.word(a),S.word(b),env,p) == _ : S.Value}
    compare(checked,data,xs,ys,a,b,env,p)

def source(+checked: Bool, +r: S.Value, +program: S.Value, b: S.Value,
           +env: G.Env, +n: Nat, +links: Nat, +p: S.Policy) -> S.Value:
  S.seq(r,finish(r,invoke(checked,program,S.widen32(S.member(r,3n)),b,G.Bind{4n,r,env},p),
    S.seq(S.member(r,6n),cycle(checked,n,links,back(r,env),p))))

def target(+r: S.Value, +program: S.Value, c: S.Value, +b: S.Value, n: Nat) -> S.Value:
  S.seq(r,finish(r,M.fn18718(program,S.widen32(S.member(r,3n)),b),
    S.seq(S.member(r,6n),M.walk(n,program,c,b,S.member(r,6n)))))

def value(cells: List<&2,Nat>) -> S.Value:
  S.Good{S.Row{cells}}

def advance(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +c: S.Value, +b: Nat,
            +env: G.Env, +n: Nat, +links: Nat, +p: S.Policy, +inside: Bool, +cells: List<&2,Nat>,
            go: @+r:List<&2,Nat> ->
              {cycle(checked,n,links,back(value(r),env),p) ==
               M.walk(n,Y.program(data,xs,nodes(ys)),c,S.word(b),S.word(S.cell(r,6n))) : S.Value}) ->
  {source(checked,S.within(inside,value(cells)),Y.program(data,xs,nodes(ys)),S.word(b),env,n,links,p) ==
   target(S.within(inside,value(cells)),Y.program(data,xs,nodes(ys)),c,S.word(b),n) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +r = value(cells)
      +program = Y.program(data,xs,nodes(ys))
      +a = D.wide(S.cell(cells,3n))
      %go(cells) :
        {source(checked,r,program,S.word(b),env,n,links,p) ==
         finish(r,M.fn18718(program,S.word(a),S.word(b)),_) : S.Value}
        %match_name(checked,data,xs,ys,a,b,G.Bind{4n,r,env},p) :
          {source(checked,r,program,S.word(b),env,n,links,p) ==
           finish(r,_,cycle(checked,n,links,back(r,env),p)) : S.Value} {==}

def prove(+n: Nat, +checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +c: S.Value, +b: Nat,
          +env: G.Env, +links: Nat, +p: S.Policy, +j: Nat,
          +e0: {G.lookup(env,0n) == Y.program(data,xs,nodes(ys)) : S.Value},
          +e2: {G.lookup(env,2n) == S.word(b) : S.Value},
          e3: {G.lookup(env,3n) == S.word(j) : S.Value}) ->
  {cycle(checked,n,links,env,p) == M.walk(n,Y.program(data,xs,nodes(ys)),c,S.word(b),S.word(j)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k:
      +program = Y.program(data,xs,nodes(ys))
      +guard = S.binary(S.SignedGe32{},S.Exact{},S.word(j),S.word(0n))
      %advance(checked,data,xs,ys,c,b,env,k,links,p,Nat.is_lt(D.wide(j),S.rows(ys)),
                S.row_at(ys,D.wide(j)),
                +cells => prove(k,checked,data,xs,ys,c,b,back(value(cells),env),links,p,
                  S.cell(cells,6n),e0,e2,{==})) :
        {cycle(checked,1n+k,links,env,p) == S.choose(guard,_,S.boundary(True{},0n)) : S.Value}
        rebind(checked,k,links,env,p,program,S.word(j),S.word(b),e0,e3,e2)

def context(root: Nat, aliases: Bool) -> S.Value:
  S.put(12n,S.word(root),S.put(13n,S.bit(aliases),S.blank()))

def begin(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat, +p: S.Policy, +inside: Bool, +j: Nat) ->
  {S.seq(S.within(inside,S.word(j)),
    cycle(checked,1n+S.rows(ys),1n+S.rows(ys),
      G.Bind{3n,S.within(inside,S.word(j)),C.inputs(data,xs,ys,root,aliases,token)},p)) ==
   S.bind(S.within(inside,S.word(j)),+i =>
     M.walk(1n+S.rows(ys),Y.program(data,xs,nodes(ys)),context(root,aliases),S.word(token),i)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      prove(1n+S.rows(ys),checked,data,xs,ys,context(root,aliases),token,
        G.Bind{3n,S.word(j),C.inputs(data,xs,ys,root,aliases,token)},1n+S.rows(ys),p,j,{==},{==},{==})

def agrees(+checked: Bool, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat, +p: S.Policy) ->
  {G.eval(tree(checked),C.inputs(data,xs,ys,root,aliases,token),policy(checked,p)) ==
   M.run(data,xs,ys,root,aliases,token) : S.Value}:
  +env = C.inputs(data,xs,ys,root,aliases,token)
  +skip = S.binary(S.Or{},S.Exact{},S.invert(S.bit(aliases)),S.binary(S.SignedLt{},S.Exact{},S.word(root),S.word(0n)))
  %begin(checked,data,xs,ys,root,aliases,token,p,Nat.is_lt(root,S.rows(ys)),D.value(ys,root,4n)) :
    {G.eval(tree(checked),env,policy(checked,p)) == S.choose(skip,S.boundary(True{},0n),_) : S.Value}
    evaluated(checked,data,xs,ys,root,aliases,token,p)

def spelling(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {M.fn18718(Y.program(data,xs,nodes(ys)),S.word(i),S.word(j)) == L.spelling(data,xs,i,j) : S.Value}:
  +a = N.load(xs,i)
  +b = N.load(xs,j)
  %N.reduced(Nat.is_eq(i,j),data,a,b,N.ready(xs,i),N.ready(xs,j)) :
    {M.fn18718(Y.program(data,xs,nodes(ys)),S.word(i),S.word(j)) == _ : S.Value} Y.shallow(data,xs,nodes(ys),i,j)

def select(+kind: Bool, +flag: Bool, +test: S.Value, +scope: Nat, +more: S.Value) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(kind),S.bit(flag)),test),S.word(scope),more) ==
   L.select(kind,flag,test,scope,more) : S.Value}:
  match kind flag:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def visit(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +r: List<&2,Nat>, +more: S.Value) ->
  {finish(value(r),M.fn18718(Y.program(data,xs,nodes(ys)),S.word(D.wide(S.cell(r,3n))),S.word(token)),more) ==
   L.visit(data,xs,token,r,more) : S.Value}:
  +id = D.wide(S.cell(r,3n))
  +test = M.fn18718(Y.program(data,xs,nodes(ys)),S.word(id),S.word(token))
  %spelling(data,xs,ys,id,token) :
    {finish(value(r),test,more) == L.select(L.kind(r),L.flag(r),_,L.scope(r),more) : S.Value}
    select(L.kind(r),L.flag(r),test,L.scope(r),more)

def advance_model(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +c: S.Value, +n: Nat, +active: Bool,
                  +inside: Bool, +r: List<&2,Nat>, +v: S.Value,
                  ih: {M.walk(n,Y.program(data,xs,nodes(ys)),c,S.word(token),S.word(S.cell(r,6n))) == v : S.Value}) ->
  {S.choose(S.bit(active),target(S.within(inside,value(r)),Y.program(data,xs,nodes(ys)),c,S.word(token),n),L.absent()) ==
   L.step(active,inside,L.visit(data,xs,token,r,v)) : S.Value}:
  match active inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +program = Y.program(data,xs,nodes(ys))
      +next = M.walk(n,program,c,S.word(token),S.word(S.cell(r,6n)))
      %ih :
        {target(value(r),program,c,S.word(token),n) == L.visit(data,xs,token,r,_) : S.Value}
        visit(data,xs,ys,token,r,next)

def model(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +i: Nat, +c: S.Value) ->
  {M.walk(n,Y.program(data,xs,nodes(ys)),c,S.word(token),S.word(i)) == L.scan(n,data,xs,ys,token,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +r = S.row_at(ys,D.wide(i))
      +j = S.cell(r,6n)
      advance_model(data,xs,ys,token,c,k,Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),
        r,L.scan(k,data,xs,ys,token,j),model(k,data,xs,ys,token,j,c))

def start(+enabled: Bool, +neg: Bool, +inside: Bool, +j: Nat, next: @+v:S.Value -> S.Value, +out: S.Value,
          ih: {next(S.word(j)) == out : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.invert(S.bit(enabled)),S.bit(neg)),L.absent(),
    S.bind(S.within(inside,S.word(j)),next)) == L.start(enabled,neg,inside,out) : S.Value}:
  match enabled neg inside:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: ih

def agreement(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat) ->
  {M.run(data,xs,ys,root,aliases,token) == L.result(data,xs,ys,root,aliases,token) : S.Value}:
  +j = D.value(ys,root,4n)
  +n : Nat = 1n+S.rows(ys)
  +c = context(root,aliases)
  start(aliases,Cmp.is_lt(Z.compare(root,0n)),Nat.is_lt(root,S.rows(ys)),j,
    +v => M.walk(n,Y.program(data,xs,nodes(ys)),c,S.word(token),v),L.scan(n,data,xs,ys,token,j),
    model(n,data,xs,ys,token,j,c))

def choose(+tag: Bool, +flag: Bool, +test: Bool, +scope: Nat, +rest: S.Value, more: H.Total(True{},rest)) ->
  H.Total(True{},L.select(tag,flag,S.bit(test),scope,rest)):
  match tag flag test:
    case False{} _ _: more
    case True{} False{} _: more
    case True{} True{} True{}: (S.Word{scope},{==})
    case True{} True{} False{}: more

def marked(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +token: Nat, +r: List<&2,Nat>, +rest: S.Value,
           ok: {O.valid(xs,S.count(data)) == True{} : Bool}, more: H.Total(True{},rest)) ->
  H.Total(True{},L.visit(data,xs,token,r,rest)):
  +i = D.wide(S.cell(r,3n))
  +a = N.load(xs,i)
  +b = N.load(xs,token)
  +eq = Nat.is_eq(i,token)
  +test = N.answer(eq,data,a,b)
  %Equal.sym(Bool,N.safe(eq,S.count(data),a,b),True{},O.safe(xs,S.count(data),i,token,ok)) :
    H.Total(True{},L.select(L.kind(r),L.flag(r),S.within(_,S.bit(test)),L.scope(r),rest))
    choose(L.kind(r),L.flag(r),test,L.scope(r),rest,more)

def safe(+sign: Cmp, +inside: Bool, +seen: Bool, +rest: Bool, +out: S.Value,
         ok: A.Truth(Bool.or(Cmp.is_lt(sign),Bool.and(inside,Bool.and(Bool.not(seen),rest)))),
         go: A.Truth(rest) -> H.Total(True{},out)) ->
  H.Total(True{},L.step(Cmp.is_ge(sign),inside,out)):
  match sign inside seen:
    case LT{} _ _: (S.Limit{True{},0n},{==})
    case EQ{} False{} _: match ok:
    case GT{} False{} _: match ok:
    case EQ{} True{} True{}: match ok:
    case GT{} True{} True{}: match ok:
    case EQ{} True{} False{}: go(ok)
    case GT{} True{} False{}: go(ok)

def valid(n: Nat, ys: List<&2,List<&2,Nat>>, ids: List<&2,Nat>, i: Nat) -> Bool:
  S.acyclic(n,ys,6n,True{},S.Always{},ids,D.wide(i))

def finite(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +i: Nat, +ids: List<&2,Nat>,
           +views: {O.valid(xs,S.count(data)) == True{} : Bool}, ok: A.Truth(valid(n,ys,ids,i))) ->
  H.Total(True{},L.scan(n,data,xs,ys,token,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = D.wide(i)
      +r = S.row_at(ys,j)
      +link = S.cell(r,6n)
      +rest = valid(k,ys,j <> ids,link)
      +out = L.scan(k,data,xs,ys,token,link)
      +inside = Nat.is_lt(j,S.rows(ys))
      +seen = S.seen(ids,j)
      safe(Z.compare32(i,0n),inside,seen,rest,L.visit(data,xs,token,r,out),
        %Equal.sym(Cmp,Z.compare32(i,0n),Z.compare(j,0n),J.zero(i)) :
          A.Truth(Bool.or(Cmp.is_lt(_),Bool.and(inside,Bool.and(Bool.not(seen),rest)))) ok,
        proof => marked(data,xs,token,r,out,views,finite(k,data,xs,ys,token,link,j <> ids,views,proof)))

def permitted(enabled: Bool, neg: Bool, inside: Bool, views: Bool, path: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(S.bit(enabled)),S.binary(S.Or{},S.Exact{},S.bit(neg),
    S.binary(S.And{},S.Exact{},S.bit(inside),S.binary(S.And{},S.Exact{},S.bit(views),path))))

def impossible(v: S.Value, bad: A.Truth(False{})) -> H.Total(True{},v):
  match bad:

def complete(+enabled: Bool, +neg: Bool, +inside: Bool, +views: Bool, +ys: List<&2,List<&2,Nat>>, +j: Nat, +out: S.Value,
            allowed: {permitted(enabled,neg,inside,views,S.check_path(S.widen32(S.within(inside,S.word(j))),
              S.table(ys),6n,True{},S.Always{})) == S.bit(True{}) : S.Value},
            go: {views == True{} : Bool} -> A.Truth(valid(1n+S.rows(ys),ys,[],j)) -> H.Total(True{},out)) ->
  H.Total(True{},L.start(enabled,neg,inside,out)):
  match enabled neg inside views:
    case False{} _ _ _: (S.Limit{True{},0n},{==})
    case True{} True{} _ _: (S.Limit{True{},0n},{==})
    case True{} False{} False{} _: impossible(S.Fault{},D.truth(False{},allowed))
    case True{} False{} True{} False{}: impossible(out,D.truth(False{},allowed))
    case True{} False{} True{} True{}:
      go({==},D.truth(valid(1n+S.rows(ys),ys,[],j),allowed))
