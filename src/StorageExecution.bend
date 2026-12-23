import Base
import ./CallPath.bend as L
import ./CloneStable.bend as B
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageDispatch.bend as M
import ./StorageEnter.bend as N
import ./StorageLoop.bend as U
import ./StorageProbe.bend as K
import ./StorageRule.bend as Q
import ./StorageStable.bend as E
import ./StorageStore.bend as P
import ./Wasm.bend as W

# Everything after the cache read: load the row, run one arm, publish.
def rest(+sub: S.Schedule,+tail: S.Schedule) -> W.Code:
  J.emit(J.prefix(N.source(M.cases(sub,tail))),P.code())

# The write runs on the exact table that the selected arm returned,
# with every update of its nested queries.
def store(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,+r: X.Reply,
          value: U.Holds(U.goal(R.owner(a,xs),i,r),f),count: B.Held(H.Count{},S.rows(R.initial(a)),r)) ->
  {K.read(W.exec(P.code(),f,m)) == P.goal(Q.commit(i,r)) : K.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},value) : {K.read(W.exec(P.code(),_,m)) == K.AbortStore{} : K.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,owner,key,flag) = value
      +ls = U.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {K.read(W.exec(P.code(),_,m)) == P.goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}
      P.commit(a,xs,i,ys,b,ls,m,owner,key,flag,count)

def Scan(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+m: Nat) -> Type:
  @+ls: W.Locals -> @+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} -> @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  {U.look(W.exec(N.source(M.cases(sub,tail)),R.start(ls,ys),m)) ==
   U.goal(R.owner(a,xs),i,M.result(sub,tail,xs,ys,i,m)) : U.View}

def miss(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+ls: W.Locals,+m: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         ok: {U.look(W.exec(N.source(M.cases(sub,tail)),R.start(ls,ys),m)) ==
              U.goal(R.owner(a,xs),i,M.result(sub,tail,xs,ys,i,m)) : U.View}) ->
  {K.read(W.exec(rest(sub,tail),R.start(ls,ys),m)) == P.goal(Q.commit(i,M.result(sub,tail,xs,ys,i,m))) : K.Read}:
  +p : S.Policy = S.Modulo{m}
  +q : H.Probe = H.Count{}
  +op = N.source(M.cases(sub,tail))
  +start = R.start(ls,ys)
  +f = W.exec(op,start,m)
  +r = M.result(sub,tail,xs,ys,i,m)
  +goal = P.goal(Q.commit(i,r))
  %Equal.sym(W.Flow,W.exec(rest(sub,tail),start,m),W.exec(P.code(),f,m),J.compose(J.prefix(op),P.code(),start,m)) :
    {K.read(_) == goal : K.Read}
  K.use(W.exec(P.code(),f,m),W.exec(P.code(),F.path(f),m),goal,F.through(P.code(),f,m),
    store(a,xs,i,m,F.path(f),r,U.evidence(f,U.goal(R.owner(a,xs),i,r),ok),
      (%length : B.Held(q,_,r)
        E.choose(q,xs,ys,S.row_at(ys,i),sub,tail,p,
          +zs => +k => E.frame(sub,q,p,xs,zs,D.At{k},{==}),
          +zs => +j => E.frame(S.Visit{sub,tail},q,p,xs,zs,j,{==})))))

# A branch out of the body skips all remaining code. The answer is read
# from local 2 at that branch.
def skip(+t: W.Code,+f: W.Flow,+m: Nat,+r: X.Reply,
         ok: K.Holds(P.goal(r),f)) -> {K.read(W.exec(t,f,m)) == P.goal(r) : K.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {K.read(W.exec(t,_,m)) == K.AbortStore{} : K.Read}
      %J.stop(t,m) : {K.read(_) == K.AbortStore{} : K.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = K.frame(f)
      +st = R.state(ys)
      +out = P.goal(X.Flagged{b,ys})
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {K.read(W.exec(t,_,m)) == out : K.Read}
      %J.jump(t,m,0n,ls,st) : {K.read(_) == out : K.Read}
      %value : {K.FoundStore{W.get(ls,2n),st} == K.FoundStore{_,st} : K.Read}
      {==}

def read(+f: W.Flow,+m: Nat,+r: X.Reply,ok: K.Holds(P.goal(r),f)) ->
  {K.finish(f,m) == U.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {K.finish(_,m) == W.Trap{} : W.Flow}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = K.frame(f)
      +st = R.state(ys)
      +out = U.end(X.Flagged{b,ys})
      +stack = W.push(W.get(ls,2n),ls,W.EmptyStack{},st)
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {K.finish(_,m) == out : W.Flow}
      %Equal.sym(W.Flow,W.exec(W.End{},stack,m),stack,F.end_in(stack,m,W.scratch())) : {R.finish(_) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},value) :
        {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
      {==}

def result(+f: W.Flow,+m: Nat,+r: X.Reply,ok: {K.read(f) == P.goal(r) : K.Read}) ->
  {K.finish(f,m) == U.end(r) : W.Flow}:
  R.use(W.exec(K.last(),W.leave(f),m),W.exec(K.last(),W.leave(F.path(f)),m),U.end(r),
    L.continue(K.last(),W.leave(f),W.leave(F.path(f)),m,F.leaving(f)),
    read(F.path(f),m,r,K.evidence(f,P.goal(r),ok)))

def answer(+ys: List<&2,List<&2,Nat>>,outside: Bool,inside: Bool,hit: Maybe<&2,D.Class>,miss: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,outside,X.Flagged{True{},ys},
    Bool.pick(X.Reply,Bool.and(inside,True{}),X.select(ys,hit,miss),X.Failed{}))

# A cached answer jumps straight to the return label, so neither an arm
# nor the publication runs.
def choose(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+m: Nat,+f: W.Flow,+outside: Bool,+inside: Bool,+hit: Maybe<&2,D.Class>,
           scan: Scan(sub,tail,a,xs,ys,i,m),
           ok: K.Holds(K.answer(R.owner(a,xs),i,R.state(ys),outside,inside,hit),f),
           range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.exec(rest(sub,tail),f,m)) ==
    P.goal(answer(ys,outside,inside,hit,Q.commit(i,M.result(sub,tail,xs,ys,i,m)))) : K.Read}:
  match outside inside hit:
    case True{} _ _: skip(rest(sub,tail),f,m,X.Flagged{True{},ys},ok)
    case False{} False{} _: skip(rest(sub,tail),f,m,X.Failed{},ok)
    case False{} True{} Some{c}: skip(rest(sub,tail),f,m,X.Flagged{Nat.is_eq(D.size(c),1n),ys},ok)
    case False{} True{} None{}:
      (same,owner,key) = ok
      +ls = K.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {K.read(W.exec(rest(sub,tail),_,m)) == P.goal(Q.commit(i,M.result(sub,tail,xs,ys,i,m))) : K.Read}
      miss(sub,tail,a,xs,ys,i,ls,m,length,scan(ls,range,owner,key))

def run(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+m: Nat,+top: Bool,+ls: W.Locals,scan: Scan(sub,tail,a,xs,ys,i,m),
        +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(W.exec(C.code(S.Query{S.Visit{sub,tail}}),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)) ==
   U.end(Q.run(S.Query{S.Visit{sub,tail}},S.Modulo{m},xs,ys,D.At{i})) : W.Flow}:
  +op = J.prefix(K.body())
  +t = rest(sub,tail)
  +start = R.start(K.params(top,R.owner(a,xs),i,ls),ys)
  +f = K.run(a,xs,ys,i,top,ls,m)
  +k = K.answer(R.owner(a,xs),i,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(ys,i))
  +r = Q.run(S.Query{S.Visit{sub,tail}},S.Modulo{m},xs,ys,D.At{i})
  %Equal.sym(W.Flow,W.exec(J.emit(op,t),start,m),W.exec(t,f,m),J.compose(op,t,start,m)) :
    {K.finish(_,m) == U.end(r) : W.Flow}
  result(W.exec(t,f,m),m,r,K.use(W.exec(t,f,m),W.exec(t,F.path(f),m),P.goal(r),F.through(t,f,m),
    choose(sub,tail,a,xs,ys,i,m,F.path(f),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Q.lookup(ys,i),scan,
      K.evidence(f,k,K.simulate(top,a,xs,ys,i,ls,m,length)),{==},length)))
