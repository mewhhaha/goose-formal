import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeLive.bend as L
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./GuardRule.bend as G
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./CallPath.bend as P
import ./GuardCommit.bend as N
import ./GuardGate.bend as Gate
import ./GuardIteration.bend as B
import ./GuardPublish.bend as Pub
import ./GuardProbe.bend as Probe

def rest(child: W.Code) -> W.Code:
  A.after(11n,C.outer(child))

def finish(child: W.Code,f: W.Flow,+m: Nat,n: Nat) -> W.Flow:
  R.finish(Pub.leave(W.limited(rest(child),f,m,n),m))

def decision(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,m: Nat) -> X.Reply:
  G.miss(xs,ys,i,S.Modulo{m},S.row_at(ys,i))

# The gate leaves either a trap or a particular Boolean and the current
# table. Run the setter on that same table even if the size call updated it.
def save(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,+out: X.Reply,
         ok: Gate.Pending(a,xs,i,L.look(f),out)) ->
  {R.finish(Pub.leave(W.limited(Pub.tail(),f,m,1n+S.rows(xs)),m)) == Pub.end(out) : W.Flow}:
  (r,live,count,result) = ok
  +r : X.Reply = r
  +u = W.limited(Pub.tail(),f,m,1n+S.rows(xs))
  %result : {R.finish(Pub.leave(u,m)) == Pub.end(_) : W.Flow}
  %Equal.sym(W.Flow,u,W.exec(Pub.tail(),f,m),Q.same(Pub.tail(),f,m,1n+S.rows(xs),{==})) :
    {R.finish(Pub.leave(_,m)) == Pub.end(N.commit(i,r)) : W.Flow}
  Pub.simulate(a,xs,i,f,m,r,live,count)

def miss(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,
         ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f),
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,C.scan())) ->
  {finish(C.size(1n+S.rows(R.initial(a)),1n+S.rows(xs)),f,m,1n+S.rows(xs)) ==
    Pub.end(decision(xs,ys,i,m)) : W.Flow}:
  (same,rec,key) = ok
  +ls = K.frame(f)
  +n : Nat = 1n+S.rows(xs)
  +child = C.size(1n+S.rows(R.initial(a)),n)
  base : W.Locals = W.SetAt{3n,W.Flag{False{}},ls}
  +base : W.Locals = base
  +op = C.body(child,C.scan())
  +v = W.leave(W.limited(op,R.start(base,ys),m,n))
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {finish(child,_,m,n) == Pub.end(decision(xs,ys,i,m)) : W.Flow}
  save(a,xs,i,m,v,decision(xs,ys,i,m),Gate.execute(a,xs,ys,i,base,m,rec,key,{==},
    (%length : {Nat.is_lt(i,_) == True{} : Bool} inside),length,scan))

def hit(+child: W.Code,+m: Nat,+n: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+b: Bool,
        ok: K.Holds(K.FoundSize{W.Flag{b},R.state(ys)},f)) ->
  {finish(child,f,m,n) == Pub.end(X.Flagged{b,ys}) : W.Flow}:
  (same,e) = ok
  +st = R.state(ys)
  +ls = K.frame(f)
  +out = Pub.end(X.Flagged{b,ys})
  %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {finish(child,_,m,n) == out : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m),W.push(W.get(ls,2n),ls,W.EmptyStack{},st),
    F.end_in(W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m,W.scratch())) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},e) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
  {==}

def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,m: Nat,out: Bool,inside: Bool,found: Maybe<&2,D.Class>) -> X.Reply:
  Bool.pick(X.Reply,out,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(inside,True{}),
    X.select(ys,found,decision(xs,ys,i,m)),X.Failed{}))

def Miss(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow) -> Type:
  @ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f) ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  {finish(child,f,m,1n+S.rows(xs)) == Pub.end(decision(xs,ys,i,m)) : W.Flow}

def choose(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           +f: W.Flow,+out: Bool,+inside: Bool,+found: Maybe<&2,D.Class>,next: Miss(child,a,xs,ys,i,m,f),
           ok: K.Holds(Probe.answer(R.owner(a,xs),i,R.state(ys),out,inside,found),f),
           range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {finish(child,f,m,1n+S.rows(xs)) == Pub.end(answer(xs,ys,i,m,out,inside,found)) : W.Flow}:
  match out inside found:
    case True{} _ _: hit(child,m,1n+S.rows(xs),ys,f,False{},ok)
    case False{} False{} _:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {finish(child,_,m,1n+S.rows(xs)) == W.Trap{} : W.Flow}
      {==}
    case False{} True{} Some{+v}: hit(child,m,1n+S.rows(xs),ys,f,Nat.is_eq(D.size(v),1n),ok)
    case False{} True{} None{}: next(ok,range)

def compile(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            +top: Bool,+ls: W.Locals,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            next: @+f: W.Flow -> Miss(child,a,xs,ys,i,m,f)) ->
  {finish(child,Probe.run(a,xs,ys,i,top,ls,m),m,1n+S.rows(xs)) ==
   Pub.end(G.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +f = Probe.run(a,xs,ys,i,top,ls,m)
  +g = F.path(f)
  +out = X.outside(i,ys)
  +inside = Nat.is_lt(i,S.rows(ys))
  +found = G.lookup(ys,i)
  +k = Probe.answer(R.owner(a,xs),i,R.state(ys),out,inside,found)
  +t = rest(child)
  +n : Nat = 1n+S.rows(xs)
  R.use(Pub.leave(W.limited(t,f,m,n),m),Pub.leave(W.limited(t,g,m,n),m),Pub.end(answer(xs,ys,i,m,out,inside,found)),
    P.block(Pub.last(),W.limited(t,f,m,n),W.limited(t,g,m,n),m,F.through_limit(t,f,m,W.scratch(),n)),
    choose(child,a,xs,ys,i,m,g,out,inside,found,next(g),K.evidence(f,k,Probe.simulate(top,a,xs,ys,i,ls,m,length)),{==}))

def run(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
        +top: Bool,+ls: W.Locals,length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            next: @+f: W.Flow -> Miss(child,a,xs,ys,i,m,f)) ->
  {R.finish(W.limited(C.whole(child),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) ==
    Pub.end(G.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +entry = R.start(K.params(top,R.owner(a,xs),i,ls),ys)
  +prefix = J.prefix(Probe.body())
  +t = rest(child)
  +n : Nat = 1n+S.rows(xs)
  +x = W.limited(J.emit(prefix,t),entry,m,n)
  +v = W.limited(Probe.body(),entry,m,n)
  +y = W.limited(t,v,m,n)
  +out = Pub.end(G.run(S.Modulo{m},xs,ys,i))
  %Equal.sym(W.Flow,W.limited(Pub.last(),W.leave(x),m,n),Pub.leave(x,m),Q.same(Pub.last(),W.leave(x),m,n,{==})) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Flow,x,y,J.compose_at(prefix,t,entry,m,n)) :
    {R.finish(Pub.leave(_,m)) == out : W.Flow}
  %Equal.sym(W.Flow,v,Probe.run(a,xs,ys,i,top,ls,m),Q.same(Probe.body(),entry,m,n,{==})) :
    {finish(child,_,m,n) == out : W.Flow}
  compile(child,a,xs,ys,i,m,top,ls,length,next)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+top: Bool,+ls: W.Locals,
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},scan: B.Goal(a,xs,i,m,C.scan())) ->
  {R.finish(W.limited(C.whole(C.size(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
    R.start(K.params(top,R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) ==
    Pub.end(G.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +n : Nat = 1n+S.rows(xs)
  run(C.size(1n+S.rows(R.initial(a)),n),a,xs,ys,i,m,top,ls,length,
    +f => ok => inside => miss(a,xs,ys,i,m,f,ok,inside,length,scan))
