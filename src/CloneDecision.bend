import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./ImageTypePublish.bend as Pub
import ./CloneRule.bend as Z
import ./CloneStable.bend as B
import ./CloneCode.bend as C
import ./CloneProbe.bend as K
import ./CloneLoop.bend as U
import ./CloneImageCall.bend as I
import ./CloneFinish.bend as E
import ./ClonePublish.bend as Cache

def store() -> W.Code:
  A.after(49n,C.main())

def body(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  +s : S.Schedule = S.Visit{sub,tail}
  C.aggregate(U.code(sub,1n,a,xs),U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs))

def next(sub: S.Schedule,tail: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  J.emit(J.prefix(body(sub,tail,a,xs)),store())

def rest(sub: S.Schedule,tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  W.Block{C.call(I.image(a,xs)),E.limit(next(sub,tail,a,xs))}

def chosen(+sub: S.Schedule,tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
           i: Nat,+d: Nat,+m: Nat) -> X.Reply:
  +p : S.Policy = S.Modulo{m}
  Z.choose(p,xs,ys,i,d,B.child(sub,p,xs),B.fields(sub,tail,p,xs,d))

def after(+sub: S.Schedule,tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,i: Nat,+d: Nat,+m: Nat,r: X.Reply) -> X.Reply:
  +p : S.Policy = S.Modulo{m}
  Z.after(p,xs,i,d,r,B.child(sub,p,xs),B.fields(sub,tail,p,xs,d))

def Dispatch(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+ls: W.Locals ->
  @owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} -> @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @depth: {W.get(ls,2n) == W.Long{d} : W.Slot} -> @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {U.look(W.exec(body(sub,tail,a,xs),R.start(ls,ys),m)) ==
   U.goal(R.owner(a,xs),i,d,chosen(sub,tail,xs,ys,i,d,m)) : U.View}

# The post-loop write runs on the exact state of the selected child,
# including both nested query effects and updates from earlier siblings.
def commit(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+m: Nat,+f: W.Flow,+r: X.Reply,
           value: U.Holds(U.goal(R.owner(a,xs),i,d,r),f),
           count: B.Held(H.Count{},S.rows(R.initial(a)),r)) ->
  {K.read(W.exec(store(),f,m)) == E.goal(Z.commit(i,d,r)) : K.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},value) : {K.read(W.exec(store(),_,m)) == K.AbortClone{} : K.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,owner,key,depth,flag) = value
      +ls = U.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {K.read(W.exec(store(),_,m)) == E.goal(Z.commit(i,d,X.Flagged{b,ys})) : K.Read}
      Cache.regular(a,xs,ys,i,d,ls,m,b,owner,key,depth,flag,count)

def regular(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            ok: {U.look(W.exec(body(sub,tail,a,xs),R.start(ls,ys),m)) ==
              U.goal(R.owner(a,xs),i,d,chosen(sub,tail,xs,ys,i,d,m)) : U.View}) ->
  {K.read(W.exec(next(sub,tail,a,xs),R.start(ls,ys),m)) ==
   E.goal(Z.commit(i,d,chosen(sub,tail,xs,ys,i,d,m))) : K.Read}:
  +p : S.Policy = S.Modulo{m}
  +q : H.Probe = H.Count{}
  +op = body(sub,tail,a,xs)
  +start = R.start(ls,ys)
  +f = W.exec(op,start,m)
  +r = chosen(sub,tail,xs,ys,i,d,m)
  +goal = E.goal(Z.commit(i,d,r))
  +lhs = W.exec(next(sub,tail,a,xs),start,m)
  %Equal.sym(W.Flow,lhs,W.exec(store(),f,m),J.compose(J.prefix(op),store(),start,m)) :
    {K.read(_) == goal : K.Read}
  K.use(W.exec(store(),f,m),W.exec(store(),F.path(f),m),goal,F.through(store(),f,m),
    commit(a,xs,i,d,m,F.path(f),r,U.evidence(f,U.goal(R.owner(a,xs),i,d,r),ok),
      (%length : B.Held(q,_,r)
        B.choose(q,p,xs,ys,i,d,sub,tail,
          +zs => +k => +n => B.frame(sub,q,p,1n,xs,zs,D.At{k},n,{==}),
          +mode => +zs => +j => B.frame(S.Visit{sub,tail},q,p,mode,xs,zs,j,d,{==})))))

def branch(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,
           +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +depth: {W.get(ls,2n) == W.Long{d} : W.Slot},count: B.Held(H.Count{},S.rows(R.initial(a)),r),
           dispatch: Dispatch(sub,tail,a,xs,i,d,m)) ->
  {K.read(I.outcome(E.limit(next(sub,tail,a,xs)),r,ls,m)) == E.goal(after(sub,tail,xs,i,d,m,r)) : K.Read}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{False{},+ys}:
      +r : X.Reply = X.Flagged{False{},ys}
      +t = next(sub,tail,a,xs)
      +goal = E.goal(after(sub,tail,xs,i,d,m,r))
      +f = W.leave(W.exec(I.test(),R.bind(Pub.end(r),ls),m))
      +count : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = count
      +g = R.start(ls,ys)
      K.use(W.exec(E.limit(t),f,m),W.exec(E.limit(t),g,m),goal,F.exec(E.limit(t),f,m,g,{==}),
        E.cutoff(t,ys,ls,m,d,Z.commit(i,d,chosen(sub,tail,xs,ys,i,d,m)),depth,
          regular(sub,tail,a,xs,ys,i,d,ls,m,count,dispatch(ys,ls,owner,key,depth,count))))
    case X.Flagged{True{},+ys}:
      +r : X.Reply = X.Flagged{True{},ys}
      +t = next(sub,tail,a,xs)
      +goal = E.goal(after(sub,tail,xs,i,d,m,r))
      +f = W.leave(W.exec(I.test(),R.bind(Pub.end(r),ls),m))
      +g = W.leave(W.exec(A.after(5n,A.block(11n,C.main())),R.start(ls,ys),m))
      K.use(W.exec(E.limit(t),f,m),W.exec(E.limit(t),g,m),goal,P.continue(E.limit(t),f,g,m,{==}),
        E.jump(E.limit(t),g,m,Z.commit(i,d,X.Flagged{True{},ys}),Cache.image(a,xs,ys,i,d,ls,m,owner,key,depth,count)))

def miss(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,
         +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         +depth: {W.get(ls,2n) == W.Long{d} : W.Slot},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         dispatch: Dispatch(sub,tail,a,xs,i,d,m)) ->
  {K.read(W.exec(rest(sub,tail,a,xs),R.start(ls,ys),m)) ==
   E.goal(after(sub,tail,xs,i,d,m,X.run(S.Modulo{m},xs,ys,i))) : K.Read}:
  +t = E.limit(next(sub,tail,a,xs))
  +r = X.run(S.Modulo{m},xs,ys,i)
  Equal.trans(K.Read,K.read(W.exec(rest(sub,tail,a,xs),R.start(ls,ys),m)),K.read(I.outcome(t,r,ls,m)),
    E.goal(after(sub,tail,xs,i,d,m,r)),I.execute(t,a,xs,ys,i,ls,m,owner,key,length),
    branch(sub,tail,a,xs,i,d,ls,m,r,owner,key,depth,
      (%length : B.Held(H.Count{},_,r) B.observe(H.Count{},S.Modulo{m},xs,ys,i,{==})),dispatch))
