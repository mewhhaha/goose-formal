import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./CallPath.bend as P
import ./ImageTypePublish.bend as Pub
import ./ImageTypeProbe.bend as Probe
import ./ImageTypeConnect.bend as Link
import ./ImageTypeDecision.bend as Decide

def hit(+first: W.Code,+child: W.Code,+m: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+b: Bool,
        ok: K.Holds(K.FoundSize{W.Flag{b},R.state(ys)},f)) ->
  {Link.finish(first,child,f,m) == Pub.end(X.Flagged{b,ys}) : W.Flow}:
  (same,e) = ok
  +st = R.state(ys)
  +ls = K.frame(f)
  +out = Pub.end(X.Flagged{b,ys})
  %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {Link.finish(first,child,_,m) == out : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m),W.push(W.get(ls,2n),ls,W.EmptyStack{},st),
    F.end_in(W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m,W.scratch())) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},e) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
  {==}

def answer(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,m: Nat,out: Bool,inside: Bool,found: Maybe<&2,D.Class>) -> X.Reply:
  +ys = R.initial(a)
  Bool.pick(X.Reply,out,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(inside,True{}),
    X.select(ys,found,Decide.miss(a,xs,i,m)),X.Failed{}))

def Miss(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow) -> Type:
  @ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(R.initial(a))},f) ->
  @out: {X.outside(i,R.initial(a)) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} ->
  {Link.finish(first,child,f,m) == Pub.end(Decide.miss(a,xs,i,m)) : W.Flow}

def choose(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           +f: W.Flow,+out: Bool,+inside: Bool,+found: Maybe<&2,D.Class>,miss: Miss(first,child,a,xs,i,m,f),
           ok: K.Holds(Probe.answer(R.owner(a,xs),i,R.state(R.initial(a)),out,inside,found),f),
           skip: {X.outside(i,R.initial(a)) == out : Bool},
           range: {Nat.is_lt(i,S.rows(R.initial(a))) == inside : Bool}) ->
  {Link.finish(first,child,f,m) == Pub.end(answer(a,xs,i,m,out,inside,found)) : W.Flow}:
  match out inside found:
    case True{} _ _: hit(first,child,m,R.initial(a),f,False{},ok)
    case False{} False{} _:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {Link.finish(first,child,_,m) == W.Trap{} : W.Flow}
      {==}
    case False{} True{} Some{+v}: hit(first,child,m,R.initial(a),f,Nat.is_eq(D.size(v),1n),ok)
    case False{} True{} None{}: miss(ok,skip,range)

def compile(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            +top: Bool,+ls: W.Locals,miss: @+f: W.Flow -> Miss(first,child,a,xs,i,m,f)) ->
  {Link.finish(first,child,Probe.run(a,xs,i,top,ls,m),m) ==
   Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +ys = R.initial(a)
  +f = Probe.run(a,xs,i,top,ls,m)
  +g = F.path(f)
  +out = X.outside(i,ys)
  +inside = Nat.is_lt(i,S.rows(ys))
  +found = X.lookup(ys,i)
  +k = Probe.answer(R.owner(a,xs),i,R.state(ys),out,inside,found)
  +t = Link.tail(first,child)
  R.use(Pub.leave(W.exec(t,f,m),m),Pub.leave(W.exec(t,g,m),m),Pub.end(answer(a,xs,i,m,out,inside,found)),
    P.block(Pub.last(),W.exec(t,f,m),W.exec(t,g,m),m,F.through(t,f,m)),
    choose(first,child,a,xs,i,m,g,out,inside,found,miss(g),
      K.evidence(f,k,Probe.simulate(top,a,xs,i,ls,m)),{==},{==}))

def run(+first: W.Code,+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
        +top: Bool,+ls: W.Locals,miss: @+f: W.Flow -> Miss(first,child,a,xs,i,m,f)) ->
  {R.finish(W.exec(C.whole(first,child),R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a)),m)) ==
    Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +entry = R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a))
  +prefix = J.prefix(Probe.body())
  +t = Link.tail(first,child)
  +x = W.exec(J.emit(prefix,t),entry,m)
  +y = W.exec(t,Probe.run(a,xs,i,top,ls,m),m)
  +out = Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i))
  %Equal.sym(W.Flow,x,y,J.compose(prefix,t,entry,m)) :
    {R.finish(Pub.leave(_,m)) == out : W.Flow}
  compile(first,child,a,xs,i,m,top,ls,miss)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+top: Bool,+ls: W.Locals) ->
  {R.finish(W.exec(C.whole(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
      U.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a)),m)) ==
    Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +d : Nat = 1n+S.rows(R.initial(a))
  +n : Nat = 1n+S.rows(xs)
  run(V.linked(d,n),U.linked(d,n),a,xs,i,m,top,ls,+f => ok => out => inside => Link.miss(a,xs,i,m,f,ok,out,inside))
