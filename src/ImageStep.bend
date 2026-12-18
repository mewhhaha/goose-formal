import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./ImageFrame.bend as H
import ./ImageExit.bend as E
import ./ImageScan.bend as V
import ./ImageCall.bend as U
import ./Signed.bend as Z

def continue(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
             saved: {W.get(ls,3n) == W.Saved{} : W.Slot},
             next: {H.done(U.next(ys,tail,V.ready(ys,H.owner(a,xs,ys),ls,j),S.row_at(xs,j),m),m) == H.end(ys,y) : W.Flow}) ->
  {H.done(U.resume(child,tail,H.answer(ys,V.ready(ys,H.owner(a,xs,ys),ls,j),x),m),m) == H.end(ys,D.any(x,y)) : W.Flow}:
  match x:
    case None{}: {==}
    case Some{True{}}: U.found(ys,V.ready(ys,H.owner(a,xs,ys),ls,j),m,child,tail,saved)
    case Some{False{}}:
      +ready = V.ready(ys,H.owner(a,xs,ys),ls,j)
      Equal.trans(W.Flow,H.done(U.resume(child,tail,H.answer(ys,ready,Some{False{}}),m),m),
        H.done(U.next(ys,tail,ready,S.row_at(xs,j),m),m),H.end(ys,y),U.miss(a,xs,ys,ls,m,child,tail,j),next)

def choose(+ys: List<&2,List<&2,Nat>>,+used: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+left: W.Flow,+right: W.Flow,
           skip: {left == H.end(ys,y) : W.Flow}, test: {right == H.end(ys,D.any(x,y)) : W.Flow}) ->
  {Bool.pick(W.Flow,Bool.not(used),left,right) == H.end(ys,D.step(used,x,y)) : W.Flow}:
  match used:
    case True{}: test
    case False{}: skip

def tested(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
           +m: Nat,+s: S.Schedule,+t: S.Schedule,+j: Nat,child: H.Query(s,a,xs,ys,m),tail: H.Loop(t,a,xs,ys,m),
           +p: {W.get(ls,0n) == H.owner(a,xs,ys) : W.Slot},+saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(V.tested(ys,C.code(s),C.code(t),H.owner(a,xs,ys),j,ls,m),m) ==
   H.end(ys,D.step(D.active(S.row_at(xs,j)),D.run(s,xs,ys,R.At{R.wide(S.row_at(xs,j),10n)}),
     D.run(t,xs,ys,R.At{R.wide(S.row_at(xs,j),6n)}))) : W.Flow}:
  +c = C.code(s)
  +d = C.code(t)
  +owner = H.owner(a,xs,ys)
  +ready = V.ready(ys,owner,ls,j)
  +row = S.row_at(xs,j)
  +k = R.wide(row,10n)
  +n = R.wide(row,6n)
  +x = D.run(s,xs,ys,R.At{k})
  +y = D.run(t,xs,ys,R.At{n})
  +used = D.active(row)
  +r = H.end(ys,D.step(used,x,y))
  +f = W.exec(c,H.start(ys,H.params(False{},owner,k,W.shared(ls))),m)
  +pass = H.done(U.next(ys,d,ready,row,m),m)
  +next = tail(ready,R.At{n},p,saved)
  +trial = H.done(V.tested(ys,c,d,owner,j,ls,m),m)
  +g = W.resume(f,ready)
  +branch = H.done(U.resume(c,d,g,m),m)
  %Equal.sym(W.Flow,trial,Bool.pick(W.Flow,Bool.not(used),pass,
     H.done(U.pending(ys,c,d,owner,j,ls,m,W.get(ls,0n)),m)),U.guard(a,xs,ys,ls,m,c,d,j)) : {_ == r : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),owner,p) :
    {Bool.pick(W.Flow,Bool.not(used),pass,H.done(U.pending(ys,c,d,owner,j,ls,m,_),m)) == r : W.Flow}
  %Equal.sym(W.Flow,H.done(U.pending(ys,c,d,owner,j,ls,m,owner),m),branch,U.invoke(a,xs,ys,ls,m,c,d,j)) :
    {Bool.pick(W.Flow,Bool.not(used),pass,_) == r : W.Flow}
  choose(ys,used,x,y,pass,branch,next,U.swap(c,d,g,H.answer(ys,ready,x),m,H.end(ys,D.any(x,y)),
    H.call(ys,f,ready,x,child(k,False{},W.shared(ls))),continue(a,xs,ys,ls,m,c,d,j,x,y,saved,next)))

def gate(+sign: Cmp,+bound: Cmp,stop: W.Flow,next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(sign),stop,
    Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(bound),next,W.Trap{})))

def visit(+ys: List<&2,List<&2,Nat>>,+sign: Cmp,+bound: Cmp,+stop: W.Flow,+next: W.Flow,+r: Maybe<&2,Bool>,
          done: {stop == H.end(ys,Some{False{}}) : W.Flow}, ok: {next == H.end(ys,r) : W.Flow}) ->
  {gate(sign,bound,stop,next) == H.end(ys,D.walk(Cmp.is_ge(sign),Cmp.is_lt(bound),r)) : W.Flow}:
  match sign bound:
    case LT{} _: done
    case EQ{} LT{}: ok
    case GT{} LT{}: ok
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def walk(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
         +m: Nat,+s: S.Schedule,+t: S.Schedule,+j: Nat,child: H.Query(s,a,xs,ys,m),tail: H.Loop(t,a,xs,ys,m),
         +p: {W.get(ls,0n) == H.owner(a,xs,ys) : W.Slot},+saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(W.exec(C.step(C.code(s),C.code(t)),H.at(ys,ls,R.At{j}),m),m) ==
   H.end(ys,D.run(S.Visit{s,t},xs,ys,R.At{j})) : W.Flow}:
  +c = C.code(s)
  +d = C.code(t)
  +owner = H.owner(a,xs,ys)
  +row = S.row_at(xs,j)
  +x = D.run(s,xs,ys,R.At{R.wide(row,10n)})
  +y = D.run(t,xs,ys,R.At{R.wide(row,6n)})
  +sign = Z.compare(j,0n)
  +bound = Nat.cmp(j,S.rows(xs))
  +ls6 : W.Locals = W.SetAt{6n,W.Long{j},ls}
  +stop = H.done(W.Jump{1n,ls6,H.state(ys)},m)
  +next = H.done(V.tested(ys,c,d,owner,j,ls,m),m)
  +r = H.end(ys,D.run(S.Visit{s,t},xs,ys,R.At{j}))
  +trial = H.done(W.exec(C.step(c,d),H.at(ys,ls,R.At{j}),m),m)
  %Equal.sym(W.Flow,trial,Bool.pick(W.Flow,Cmp.is_lt(sign),stop,H.done(V.load(ys,c,d,W.get(ls,0n),j,ls,m),m)),
    V.guard(ys,c,d,ls,m,j)) : {_ == r : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),owner,p) :
    {Bool.pick(W.Flow,Cmp.is_lt(sign),stop,H.done(V.load(ys,c,d,_,j,ls,m),m)) == r : W.Flow}
  %Equal.sym(W.Flow,H.done(V.load(ys,c,d,owner,j,ls,m),m),
    Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(bound),next,W.Trap{})),
    V.open(c,d,a,xs,ys,j,ls,m)) : {Bool.pick(W.Flow,Cmp.is_lt(sign),stop,_) == r : W.Flow}
  visit(ys,sign,bound,stop,next,D.step(D.active(row),x,y),E.stop(ys,ls6,m,saved),
    tested(a,xs,ys,ls,m,s,t,j,child,tail,p,saved))

def simulate(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,
             +s: S.Schedule,+t: S.Schedule,child: H.Query(s,a,xs,ys,m),tail: H.Loop(t,a,xs,ys,m),
             +ls: W.Locals,+j: R.Cursor,p: {W.get(ls,0n) == H.owner(a,xs,ys) : W.Slot},
             saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(W.exec(C.code(S.Visit{s,t}),H.at(ys,ls,j),m),m) == H.end(ys,D.run(S.Visit{s,t},xs,ys,j)) : W.Flow}:
  match j:
    case R.At{+i}: walk(a,xs,ys,ls,m,s,t,i,child,tail,p,saved)
    case R.NoFields{}: V.stop(ys,C.code(s),C.code(t),ls,m,saved)
    case R.Outside{}: {==}
