import Base
import ./CodeJoin.bend as J
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as G
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeLive.bend as V
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailCount.bend as Q
import ./TailEnter.bend as N
import ./TailFlow.bend as L
import ./TailProbe.bend as P
import ./TailRule.bend as U
import ./TailSearch.bend as T
import ./TailStore.bend as I
import ./Wasm.bend as W

# Everything after the cache read: address the row, search it and write
# the answer.
def rest(+q: C.Kit,+child: W.Code,+c: W.Code) -> W.Code:
  J.emit(J.prefix(N.code(q,child,c)),I.code())

def joined(+op: W.Code,+f: W.Flow,+m: Nat,+n: Nat) ->
  {W.limited(J.emit(J.prefix(op),I.code()),f,m,n) == W.limited(I.code(),W.limited(op,f,m,n),m,n) : W.Flow}:
  %L.restored(op) : {W.limited(J.emit(J.prefix(op),I.code()),f,m,n) == W.limited(I.code(),W.limited(_,f,m,n),m,n) : W.Flow}
  J.compose_at(J.prefix(op),I.code(),f,m,n)

# The write runs on the exact table that the search left.
def store(+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,+n: Nat,+f: W.Flow,+r: X.Reply,
          value: V.Holds(G.goal(R.owner(a,xs),i,r),f),count: Q.Count(S.rows(R.initial(a)),r)) ->
  {P.read(W.limited(I.code(),f,m,n)) == I.goal(U.commit(i,r)) : P.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},value) : {P.read(W.limited(I.code(),_,m,n)) == P.Aborted{} : P.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,owner,key,flag) = value
      +ls = V.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {P.read(W.limited(I.code(),_,m,n)) == I.goal(U.commit(i,X.Flagged{b,ys})) : P.Read}
      I.commit(a,xs,i,ys,b,ls,m,n,owner,key,flag,count)

# A branch out of the body skips all remaining code. The answer is read
# from local 2 at that branch.
def skip(+t: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+r: X.Reply,ok: P.Holds(I.goal(r),f)) -> {P.read(W.limited(t,f,m,n)) == I.goal(r) : P.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {P.read(W.limited(t,_,m,n)) == P.Aborted{} : P.Read}
      %J.stop_at(t,m,n) : {P.read(_) == P.Aborted{} : P.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = P.frame(f)
      +st = R.state(ys)
      +out = I.goal(X.Flagged{b,ys})
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {P.read(W.limited(t,_,m,n)) == out : P.Read}
      %J.jump_at(t,m,0n,ls,st,n) : {P.read(_) == out : P.Read}
      %value : {P.Found{W.get(ls,2n),st} == P.Found{_,st} : P.Read}
      {==}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def read(+f: W.Flow,+m: Nat,+n: Nat,+r: X.Reply,ok: P.Holds(I.goal(r),f)) ->
  {R.finish(W.limited(last(),W.leave(f),m,n)) == Pub.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(W.limited(last(),W.leave(_),m,n)) == W.Trap{} : W.Flow}
      {==}
    case X.Flagged{+b,+ys}:
      (same,value) = ok
      +ls = P.frame(f)
      +st = R.state(ys)
      +out = Pub.end(X.Flagged{b,ys})
      +stack = W.push(W.get(ls,2n),ls,W.EmptyStack{},st)
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {R.finish(W.limited(last(),W.leave(_),m,n)) == out : W.Flow}
      %Equal.sym(W.Flow,W.limited(W.End{},stack,m,n),stack,F.end_limit(stack,m,W.scratch(),n)) : {R.finish(_) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},value) :
        {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
      {==}

def result(+f: W.Flow,+m: Nat,+n: Nat,+r: X.Reply,ok: {P.read(f) == I.goal(r) : P.Read}) ->
  {R.finish(W.limited(last(),W.leave(f),m,n)) == Pub.end(r) : W.Flow}:
  +x = W.leave(f)
  +y = W.leave(F.path(f))
  +u = F.path(W.limited(last(),x,m,n))
  +v = F.path(W.limited(last(),y,m,n))
  +w = F.path(W.limited(last(),F.path(y),m,n))
  R.use(W.limited(last(),x,m,n),W.limited(last(),y,m,n),Pub.end(r),
    Equal.trans(W.Flow,u,w,v,F.exec_at(last(),x,m,n,F.path(y),F.leaving(f)),
      Equal.sym(W.Flow,v,w,F.through_limit(last(),y,m,W.scratch(),n))),
    read(F.path(f),m,n,r,P.evidence(f,I.goal(r),ok)))

def answer(+ys: U.Rows(),outside: Bool,inside: Bool,hit: Maybe<&2,D.Class>,miss: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,outside,X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(inside,True{}),X.select(ys,hit,miss),X.Failed{}))

# A key that is not outside is not negative.
def natural(+neg: Bool,+large: Bool,ok: {Bool.or(neg,large) == False{} : Bool}) -> {neg == False{} : Bool}:
  match neg:
    case False{}: {==}
    case True{}: ok

def missed(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),
           here: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
           ih: T.Below(d,child,a,xs,m)) ->
  {P.read(W.limited(rest(q,child,T.turns(q,xs)),R.start(ls,ys),m,1n+S.rows(xs))) == I.goal(U.commit(i,N.choice(d,xs,ys,i,m))) : P.Read}:
  +n : Nat = 1n+S.rows(xs)
  +op = N.code(q,child,T.turns(q,xs))
  +start = R.start(ls,ys)
  +f = W.limited(op,start,m,n)
  +r = N.choice(d,xs,ys,i,m)
  +goal = I.goal(U.commit(i,r))
  %Equal.sym(W.Flow,W.limited(rest(q,child,T.turns(q,xs)),start,m,n),W.limited(I.code(),f,m,n),joined(op,start,m,n)) :
    {P.read(_) == goal : P.Read}
  P.use(W.limited(I.code(),f,m,n),W.limited(I.code(),F.path(f),m,n),goal,F.through_limit(I.code(),f,m,W.scratch(),n),
    store(a,xs,i,m,n,F.path(f),r,V.evidence(f,G.goal(R.owner(a,xs),i,r),
        N.entered(d,q,child,a,xs,ys,i,ls,m,same,length,(%length : {Nat.is_lt(i,_) == True{} : Bool} here),sign,rec,key,bare,ih)),
      Q.choose(S.rows(R.initial(a)),d,K.mode(m),xs,i,Q.run(S.rows(R.initial(a)),d,K.mode(m),xs))(ys,length)))

# A cached answer jumps straight to the return label, so neither the
# search nor the write runs.
def chosen(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+f: W.Flow,+outside: Bool,+inside: Bool,+hit: Maybe<&2,D.Class>,
           +base: W.Locals,+alone: {W.shared(base) == W.BaseLocals{} : W.Locals},+same: K.Linked(a,xs,q),+length: K.Count(a,ys),ih: T.Below(d,child,a,xs,m),
           ok: P.Holds(P.answer(R.owner(a,xs),i,base,R.state(ys),outside,inside,hit),f),
           far: {X.outside(i,ys) == outside : Bool},range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {P.read(W.limited(rest(q,child,T.turns(q,xs)),f,m,1n+S.rows(xs))) ==
    I.goal(answer(ys,outside,inside,hit,U.commit(i,N.choice(d,xs,ys,i,m)))) : P.Read}:
  match outside inside hit:
    case True{} _ _: skip(rest(q,child,T.turns(q,xs)),f,m,1n+S.rows(xs),X.Flagged{False{},ys},ok)
    case False{} False{} _: skip(rest(q,child,T.turns(q,xs)),f,m,1n+S.rows(xs),X.Failed{},ok)
    case False{} True{} Some{c}: skip(rest(q,child,T.turns(q,xs)),f,m,1n+S.rows(xs),X.Flagged{Nat.is_eq(D.size(c),1n),ys},ok)
    case False{} True{} None{}:
      (same_flow,owner,key,bare) = ok
      +ls = P.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same_flow) :
        {P.read(W.limited(rest(q,child,T.turns(q,xs)),_,m,1n+S.rows(xs))) == I.goal(U.commit(i,N.choice(d,xs,ys,i,m))) : P.Read}
      missed(d,q,child,a,xs,ys,i,ls,m,same,length,range,
        natural(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),far),owner,key,Equal.trans(W.Locals,W.shared(ls),W.shared(base),W.BaseLocals{},bare,alone),ih)

# The parts in the order of the body. The code after the read stays open
# from here on.
def parts(+q: C.Kit,+child: W.Code,+c: W.Code) ->
  {C.whole(q,child,c) == W.Block{J.emit(J.prefix(P.body()),rest(q,child,c)),last()} : W.Code}:
  {==}

def framed(+top: Bool,+c: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply,
           same: {c == W.Block{J.emit(J.prefix(P.body()),t),last()} : W.Code},
           ok: {P.read(W.limited(t,F.path(P.run(top,a,xs,ys,i,ls,m,n)),m,n)) == I.goal(r) : P.Read}) ->
  {R.finish(W.limited(c,R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,n)) == Pub.end(r) : W.Flow}:
  +op = J.prefix(P.body())
  +start = R.start(PP.params(top,R.owner(a,xs),i,ls),ys)
  +f = P.run(top,a,xs,ys,i,ls,m,n)
  %Equal.sym(W.Code,c,W.Block{J.emit(op,t),last()},same) : {R.finish(W.limited(_,start,m,n)) == Pub.end(r) : W.Flow}
  %Equal.sym(W.Flow,W.limited(J.emit(op,t),start,m,n),W.limited(t,f,m,n),J.compose_at(op,t,start,m,n)) :
    {R.finish(W.limited(last(),W.leave(_),m,n)) == Pub.end(r) : W.Flow}
  result(W.limited(t,f,m,n),m,n,r,P.use(W.limited(t,f,m,n),W.limited(t,F.path(f),m,n),I.goal(r),F.through_limit(t,f,m,W.scratch(),n),ok))

def whole(+top: Bool,+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),
          +bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},ih: T.Below(d,child,a,xs,m)) ->
  {R.finish(W.limited(C.whole(q,child,T.turns(q,xs)),R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) ==
   Pub.end(U.run(1n+d,K.mode(m),xs,ys,i)) : W.Flow}:
  +n : Nat = 1n+S.rows(xs)
  +f = P.run(top,a,xs,ys,i,ls,m,n)
  +v = P.answer(R.owner(a,xs),i,ls,R.state(ys),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),U.lookup(ys,i))
  framed(top,C.whole(q,child,T.turns(q,xs)),rest(q,child,T.turns(q,xs)),a,xs,ys,i,ls,m,n,U.run(1n+d,K.mode(m),xs,ys,i),parts(q,child,T.turns(q,xs)),
    chosen(d,q,child,a,xs,ys,i,m,F.path(f),X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),U.lookup(ys,i),ls,bare,same,length,ih,
      P.evidence(f,v,P.simulate(top,a,xs,ys,i,ls,m,n,length)),{==},{==}))
