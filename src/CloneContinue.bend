import Base
import ./CodeJoin.bend as J
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./SizeFrame.bend as V
import ./ImageTypeRule.bend as X
import ./CloneTest.bend as T
import ./CloneGuard.bend as B
import ./CloneLoop.bend as U
import ./CloneAttempt.bend as A
import ./CloneFetch.bend as G
import ./CloneRule.bend as Z
import ./CloneStable.bend as E
import ./CloneDepth.bend as D
import ./SelectedFlow.bend as F

def valid(+k: U.Scan) -> {G.valid(k,G.Successor{}) == True{} : Bool}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def length(+s: S.Schedule,+k: U.Scan,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+d: Nat,+m: Nat) ->
  E.Held(V.Count{},S.rows(ys),T.change(k,s,xs,ys,j,d,m)):
  +r = A.reply(k,s,xs,ys,j,d,m)
  +key = H.wide(A.row(k,xs,j),10n)
  E.pick(V.Count{},S.rows(ys),T.hit(k,xs,j),r,X.Flagged{False{},ys},
    E.frame(s,V.Count{},S.Modulo{m},1n,xs,ys,H.At{key},D.next(d),{==}),{==})

def next(+k: U.Scan,+xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  U.link(k,S.cell(A.row(k,xs,j),6n))

def locals(+k: U.Scan,+p: W.Slot,+ls: W.Locals,+j: Nat,n: Nat) -> W.Locals:
  W.SetAt{U.index(k),U.slot(k,n),G.ready(k,p,ls,j)}

def kept(+k: U.Scan,+p: W.Slot,+i: Nat,+d: Nat,+ls: W.Locals,+j: Nat,+n: Nat,
         ok: A.Keep(k,p,i,d,j,ls)) ->
  A.Keep(k,p,i,d,n,locals(k,p,ls,j,n)):
  match k:
    case U.Fields{}:
      (rec,key,depth,zero,saved,cur) = ok
      (rec,key,depth,zero,saved,{==})
    case U.Variants{}:
      (rec,key,depth,zero,saved,cur) = ok
      (rec,key,depth,zero,saved,{==})
    case U.Items{}:
      (rec,key,depth,zero,saved,cur) = ok
      (rec,key,depth,zero,saved,{==})

def advance(+k: U.Scan,+rest: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+ls: W.Locals,+m: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
            inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool}) ->
  {F.path(W.exec(T.advance(k,rest),R.start(ls,ys),m)) ==
   F.path(W.exec(rest,R.start(locals(k,R.owner(a,xs),ls,j,next(k,xs,j)),ys),m)) : W.Flow}:
  match k:
    case U.Fields{}:
      +k : U.Scan = U.Fields{}
      +p = R.owner(a,xs)
      +c = G.source(k,G.Successor{})
      +t : W.Code = W.Step{W.Set{U.index(k)},W.Loop{W.End{},rest}}
      +g = G.ok(k,G.Successor{},p,ls,ys,W.EmptyStack{},j,A.row(k,xs,j))
      A.bind(c,t,R.start(ls,ys),g,m,A.full(k,G.Successor{}),
        G.go(k,G.Successor{},a,xs,ls,ys,m,j,valid(k),rec,cursor,inside))
    case U.Variants{}:
      +k : U.Scan = U.Variants{}
      +p = R.owner(a,xs)
      +c = G.source(k,G.Successor{})
      +t : W.Code = W.Step{W.Set{U.index(k)},W.Loop{W.End{},rest}}
      +g = G.ok(k,G.Successor{},p,ls,ys,W.EmptyStack{},j,A.row(k,xs,j))
      A.bind(c,t,R.start(ls,ys),g,m,A.full(k,G.Successor{}),
        G.go(k,G.Successor{},a,xs,ls,ys,m,j,valid(k),rec,cursor,inside))
    case U.Items{}:
      +k : U.Scan = U.Items{}
      +p = R.owner(a,xs)
      +c = G.source(k,G.Successor{})
      +t : W.Code = W.Step{W.Set{U.index(k)},W.Loop{W.End{},rest}}
      +g = G.ok(k,G.Successor{},p,ls,ys,W.EmptyStack{},j,A.row(k,xs,j))
      A.bind(c,t,R.start(ls,ys),g,m,A.full(k,G.Successor{}),
        G.go(k,G.Successor{},a,xs,ls,ys,m,j,valid(k),rec,cursor,inside))

def tail(+t: S.Schedule,+k: U.Scan,+xs: List<&2,List<&2,Nat>>,+j: Nat,+d: Nat,+m: Nat,r: X.Reply) -> X.Reply:
  Z.onward(r,A.row(k,xs,j),+zs => +at => Z.run(t,S.Modulo{m},U.mode(k),xs,zs,at,d))

def continued(+k: U.Scan,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,rest: U.Loops(t,a,xs,m),
              ok: A.Keep(k,R.owner(a,xs),i,d,j,ls),length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {B.read(W.exec(U.code(t,U.mode(k),a,xs),R.start(ls,ys),m),m) ==
   U.goal(R.owner(a,xs),i,d,U.result(t,k,xs,ys,j,d,m)) : U.View}:
  (rec,key,depth,zero,saved,cursor) = ok
  rest(k,ys,i,d,j,ls,rec,key,depth,zero,saved,cursor,length)

def pass(+k: U.Scan,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,rest: U.Loops(t,a,xs,m),
         +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         depth: {W.get(ls,2n) == W.Long{d} : W.Slot},zero: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
         saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot},+cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
         inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {B.read(W.exec(T.advance(k,U.code(t,U.mode(k),a,xs)),R.start(ls,ys),m),m) ==
    U.goal(R.owner(a,xs),i,d,tail(t,k,xs,j,d,m,X.Flagged{False{},ys})) : U.View}:
  +c = U.code(t,U.mode(k),a,xs)
  +p = R.owner(a,xs)
  +n = next(k,xs,j)
  +v = locals(k,p,ls,j,n)
  +f = W.exec(T.advance(k,c),R.start(ls,ys),m)
  %U.extend(k,S.cell(A.row(k,xs,j),6n)) :
    {B.read(f,m) == U.goal(p,i,d,Z.run(t,S.Modulo{m},U.mode(k),xs,ys,H.At{_},d)) : U.View}
  B.use(f,W.exec(c,R.start(v,ys),m),m,U.goal(p,i,d,U.result(t,k,xs,ys,n,d,m)),
    advance(k,c,a,xs,ys,j,ls,m,rec,cursor,inside),
    continued(k,t,a,xs,ys,i,d,n,v,m,rest,kept(k,p,i,d,ls,j,n,(rec,key,depth,zero,saved,cursor)),length))

def skip(+k: U.Scan,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,rest: U.Loops(t,a,xs,m),
         ok: A.Keep(k,R.owner(a,xs),i,d,j,ls),inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {B.read(W.exec(T.advance(k,U.code(t,U.mode(k),a,xs)),R.start(ls,ys),m),m) ==
    U.goal(R.owner(a,xs),i,d,tail(t,k,xs,j,d,m,X.Flagged{False{},ys})) : U.View}:
  (rec,key,depth,zero,saved,cursor) = ok
  pass(k,t,a,xs,ys,i,d,j,ls,m,rest,rec,key,depth,zero,saved,cursor,inside,length)

def stop(+k: U.Scan,+p: W.Slot,+i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
         ok: A.Keep(k,p,i,d,j,ls)) ->
  {U.live(W.SetAt{6n,W.Flag{True{}},ls},R.state(ys)) == U.goal(p,i,d,X.Flagged{True{},ys}) : U.View}:
  (rec,key,depth,zero,saved,cursor) = ok
  B.exit(W.SetAt{6n,W.Flag{True{}},ls},p,i,d,ys,True{},rec,key,depth,{==})

def after(+k: U.Scan,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,rest: U.Loops(t,a,xs,m),
          ok: A.Keep(k,R.owner(a,xs),i,d,j,ls),inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},count: E.Held(V.Count{},S.rows(ys),r)) ->
  {B.read(W.exec(T.advance(k,U.code(t,U.mode(k),a,xs)),W.leave(T.response(ls,r)),m),m) ==
    U.goal(R.owner(a,xs),i,d,tail(t,k,xs,j,d,m,r)) : U.View}:
  match r:
    case X.Failed{}:
      +c = T.advance(k,U.code(t,U.mode(k),a,xs))
      %J.stop(c,m) : {B.read(_,m) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{True{},+zs}:
      +c = T.advance(k,U.code(t,U.mode(k),a,xs))
      +v : W.Locals = W.SetAt{6n,W.Flag{True{}},ls}
      %J.jump(c,m,1n,v,R.state(zs)) : {B.read(_,m) == U.goal(R.owner(a,xs),i,d,X.Flagged{True{},zs}) : U.View}
      stop(k,R.owner(a,xs),i,d,j,ls,zs,ok)
    case X.Flagged{False{},+zs}:
      skip(k,t,a,xs,zs,i,d,j,ls,m,rest,ok,inside,Equal.trans(Nat,S.rows(zs),S.rows(ys),S.rows(R.initial(a)),count,length))
