import Base
import ./CallPath.bend as H
import ./CloneStable.bend as M
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./LayoutChildren.bend as Q
import ./MemoFlag.bend as N
import ./MemoFlagPublish.bend as Pub
import ./PrefixCode.bend as C
import ./PrefixDecide.bend as Decide
import ./PrefixGraph.bend as Graph
import ./PrefixLoop.bend as U
import ./PrefixProbe.bend as Probe
import ./PrefixPublish.bend as Save
import ./PrefixRule.bend as P
import ./PrefixStable.bend as E
import ./PrefixStart.bend as B
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as Frame
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# One whole query: the cache lookup, the body, the cache write and the
# return. The size query and the scan stay parameters.
def rest(size: W.Code,ops: W.Code) -> W.Code:
  A.after(11n,C.inner(size,ops))

def finish(size: W.Code,ops: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  R.finish(Pub.leave(W.exec(rest(size,ops),f,m),m))

def fallback(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> X.Reply:
  P.after(xs,i,X.classify(xs,ys,i,S.Modulo{m}),Decide.fields(sub,tail,m,xs))

# The setter of the shared rule at shift 14 is the one of this rule.
def commit(+i: Nat,+r: X.Reply) -> {N.commit(14n,i,r) == P.commit(i,r) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,ys}: {==}

def length(+a: R.ABI,+r: X.Reply,held: M.Held(Frame.Count{},S.rows(R.initial(a)),r)) -> N.length(a,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{b,ys}: held

# The size query as linked at the root extents.
def Sizes(+size: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {F.path(Q.invoke(size,R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(X.classify(xs,ys,i,S.Modulo{m})),ls) : W.Flow}

def flagged(ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},ls}

def enter(+size: W.Code,+ops: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(rest(size,ops),R.start(ls,ys),m) ==
    W.exec(J.first(J.EnterBlock{C.search(size,ops)},Save.tail()),R.start(flagged(ls),ys),m) : W.Flow}:
  {==}

def block(+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(W.Block{c,W.End{}},R.start(ls,ys),m) == W.leave(W.exec(c,R.start(ls,ys),m)) : W.Flow}:
  +f = W.leave(W.exec(c,R.start(ls,ys),m))
  F.end_in(f,m,W.scratch())

def miss(+size: W.Code,+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,
         +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},sizes: Sizes(size,a,xs,m),walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m),
         ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f),
         out: {X.outside(i,R.initial(a)) == False{} : Bool}) ->
  {finish(size,ops,f,m) == Pub.end(P.commit(i,fallback(sub,tail,xs,ys,i,m))) : W.Flow}:
  (same,rec,key) = ok
  +ls = K.frame(f)
  +rec : {W.get(ls,0n) == R.owner(a,xs) : W.Slot} = rec
  +key : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +p : S.Policy = S.Modulo{m}
  +q : Frame.Probe = Frame.Count{}
  +old = S.rows(R.initial(a))
  +r = X.classify(xs,ys,i,p)
  +kept : U.Kept(old,r) =
    U.keep(old,r,(%count : Frame.Held(q,_,r) E.classified(q,p,xs,ys,i,{==})))
  +v = fallback(sub,tail,xs,ys,i,m)
  +item : J.Item = J.EnterBlock{C.search(size,ops)}
  +base = R.start(flagged(ls),ys)
  +u = W.exec(C.search(size,ops),base,m)
  +goal = Pub.end(P.commit(i,v))
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {finish(size,ops,_,m) == goal : W.Flow}
  %Equal.sym(W.Flow,W.exec(rest(size,ops),R.start(ls,ys),m),W.exec(J.first(item,Save.tail()),base,m),enter(size,ops,ls,ys,m)) :
    {R.finish(Pub.leave(_,m)) == goal : W.Flow}
  %Equal.sym(W.Flow,W.exec(J.first(item,Save.tail()),base,m),W.exec(Save.tail(),W.exec(J.first(item,W.End{}),base,m),m),
    J.single(item,Save.tail(),base,m)) : {R.finish(Pub.leave(_,m)) == goal : W.Flow}
  %Equal.sym(W.Flow,W.exec(J.first(item,W.End{}),base,m),W.leave(u),block(C.search(size,ops),flagged(ls),ys,m)) :
    {R.finish(Pub.leave(W.exec(Save.tail(),_,m),m)) == goal : W.Flow}
  %commit(i,v) : {R.finish(Pub.leave(W.exec(Save.tail(),W.leave(u),m),m)) == Pub.end(_) : W.Flow}
  Save.simulate(a,xs,i,W.leave(u),m,v,
    Decide.simulate(size,ops,sub,tail,a,xs,ys,i,flagged(ls),m,r,sizes(ys,i,flagged(ls),count),kept,
      Graph.negative(i,R.initial(a),out),rec,key,{==},walk),
    length(a,v,E.after(q,old,p,xs,i,r,S.Visit{sub,tail},U.held(old,r,kept),
      +zs => +at => E.frame(S.Visit{sub,tail},q,p,xs,zs,at,{==}))))

def hit(+size: W.Code,+ops: W.Code,+m: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+b: Bool,
        ok: K.Holds(K.FoundSize{W.Flag{b},R.state(ys)},f)) ->
  {finish(size,ops,f,m) == Pub.end(X.Flagged{b,ys}) : W.Flow}:
  (same,e) = ok
  +st = R.state(ys)
  +ls = K.frame(f)
  +out = Pub.end(X.Flagged{b,ys})
  %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {finish(size,ops,_,m) == out : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m),W.push(W.get(ls,2n),ls,W.EmptyStack{},st),
    F.end_in(W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m,W.scratch())) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Flag{b},e) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
  {==}

def answer(+ys: List<&2,List<&2,Nat>>,out: Bool,inside: Bool,found: Maybe<&2,D.Class>,r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,out,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(inside,True{}),X.select(ys,found,r),X.Failed{}))

def choose(+size: W.Code,+ops: W.Code,+p: W.Slot,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           +f: W.Flow,+r: X.Reply,+out: Bool,+inside: Bool,+found: Maybe<&2,D.Class>,+before: Bool,
           later: @ok: K.Holds(K.NeedSize{p,W.Long{i},R.state(ys)},f) -> @out: {before == False{} : Bool} ->
             {finish(size,ops,f,m) == Pub.end(r) : W.Flow},
           ok: K.Holds(Probe.answer(p,i,R.state(ys),out,inside,found),f),skip: {before == out : Bool}) ->
  {finish(size,ops,f,m) == Pub.end(answer(ys,out,inside,found,r)) : W.Flow}:
  match out inside found:
    case True{} _ _: hit(size,ops,m,ys,f,False{},ok)
    case False{} False{} _:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {finish(size,ops,_,m) == W.Trap{} : W.Flow}
      {==}
    case False{} True{} Some{+v}: hit(size,ops,m,ys,f,Nat.is_eq(D.size(v),1n),ok)
    case False{} True{} None{}: later(ok,skip)

def looked(+size: W.Code,+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+top: Bool,+ls: W.Locals,
           +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},sizes: Sizes(size,a,xs,m),walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m)) ->
  {finish(size,ops,Probe.run(a,xs,ys,i,top,ls,m),m) ==
    Pub.end(P.run(S.Query{S.Visit{sub,tail}},S.Modulo{m},xs,ys,D.At{i})) : W.Flow}:
  +f = Probe.run(a,xs,ys,i,top,ls,m)
  +g = F.path(f)
  +out = X.outside(i,R.initial(a))
  +inside = Nat.is_lt(i,S.rows(R.initial(a)))
  +found = P.lookup(ys,i)
  +r = P.commit(i,fallback(sub,tail,xs,ys,i,m))
  +t = rest(size,ops)
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),count) :
    {finish(size,ops,f,m) == Pub.end(answer(ys,
      Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))),Nat.is_lt(i,_),found,r)) : W.Flow}
  R.use(Pub.leave(W.exec(t,f,m),m),Pub.leave(W.exec(t,g,m),m),Pub.end(answer(ys,out,inside,found,r)),
    H.block(Pub.last(),W.exec(t,f,m),W.exec(t,g,m),m,F.through(t,f,m)),
    choose(size,ops,R.owner(a,xs),ys,i,m,g,r,out,inside,found,out,
      ok => skip => miss(size,ops,sub,tail,a,xs,ys,i,m,g,count,sizes,walk,ok,skip),
      K.evidence(f,Probe.answer(R.owner(a,xs),i,R.state(ys),out,inside,found),Probe.simulate(top,a,xs,ys,i,ls,m)),{==}))

def joined(+size: W.Code,+ops: W.Code,+entry: W.Flow,+m: Nat) ->
  {W.exec(C.inner(size,ops),entry,m) == W.exec(rest(size,ops),W.exec(Probe.body(),entry,m),m) : W.Flow}:
  J.compose(J.prefix(Probe.body()),rest(size,ops),entry,m)

def query(+size: W.Code,+ops: W.Code,+sub: S.Schedule,+tail: S.Schedule,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          sizes: Sizes(size,a,xs,m),walk: U.Walks(ops,S.Visit{sub,tail},a,xs,m)) ->
  U.Queried(C.whole(size,ops),top,S.Query{S.Visit{sub,tail}},a,xs,m):
  +ys => +i => +ls => count =>
    +entry = R.start(K.params(top,R.owner(a,xs),i,ls),ys)
    +out = Pub.end(P.run(S.Query{S.Visit{sub,tail}},S.Modulo{m},xs,ys,D.At{i}))
    %Equal.sym(W.Flow,W.exec(C.inner(size,ops),entry,m),W.exec(rest(size,ops),Probe.run(a,xs,ys,i,top,ls,m),m),joined(size,ops,entry,m)) :
      {R.finish(Pub.leave(_,m)) == out : W.Flow}
    looked(size,ops,sub,tail,a,xs,ys,i,m,top,ls,count,sizes,walk)
