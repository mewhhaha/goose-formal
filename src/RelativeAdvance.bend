import Base
import ./CallPath.bend as B
import ./CloneStable.bend as K
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./RelativeBranch.bend as M
import ./RelativeCode.bend as C
import ./RelativeFetch.bend as H
import ./RelativeKind.bend as G
import ./RelativeLoop.bend as U
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as E
import ./RelativeTest.bend as T
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as V
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# Leave the loop label and the block around it.
def close(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)

def read(f: W.Flow,m: Nat) -> U.View:
  U.look(close(f,m))

def use(+f: W.Flow,+g: W.Flow,+m: Nat,+r: U.View,
        ok: {F.path(f) == F.path(g) : W.Flow},done: {read(g,m) == r : U.View}) ->
  {read(f,m) == r : U.View}:
  U.use(close(f,m),close(g,m),r,
    B.block(W.End{},W.exec(W.End{},W.leave(f),m),W.exec(W.End{},W.leave(g),m),m,
      B.block(W.End{},f,g,m,ok)),done)

def locals(+ls: W.Locals,+row: List<&2,Nat>) -> W.Locals:
  W.SetAt{15n,W.Long{D.wide(row,6n)},ls}

def follow(next: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,x: W.Slot,m: Nat) -> W.Flow:
  L.start(A.after(1n,H.advance(next)),ls,ys,x,W.EmptyStack{},m)

def advance(+next: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+w: W.Locals,+m: Nat) ->
  {F.path(follow(next,w,ys,T.node(a,xs,j),m)) == F.path(W.exec(next,R.start(locals(w,S.row_at(xs,j)),ys),m)) : W.Flow}:
  {==}

def moved(+next: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +j: Nat,+w: W.Locals,+m: Nat,at: {W.get(w,10n) == T.node(a,xs,j) : W.Slot}) ->
  {F.path(W.exec(H.advance(next),R.start(w,ys),m)) == F.path(W.exec(next,R.start(locals(w,S.row_at(xs,j)),ys),m)) : W.Flow}:
  +goal = F.path(W.exec(next,R.start(locals(w,S.row_at(xs,j)),ys),m))
  %Equal.sym(W.Slot,W.get(w,10n),T.node(a,xs,j),at) : {F.path(follow(next,w,ys,_,m)) == goal : W.Flow}
  advance(next,a,xs,ys,j,w,m)

def tail(+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,r: X.Reply) -> X.Reply:
  Q.onward(r,S.row_at(xs,j),+zs => +at => Q.run(t,own,S.Modulo{m},tuple,xs,zs,at))

def after(+t: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: Nat,+k: Nat,+tuple: Bool,+w: W.Locals,+m: Nat,+r: X.Reply,rest: U.Loops(t,a,own,xs,m),
          keep: U.Keep(a,xs,own,i,k,w),at: {W.get(w,10n) == T.node(a,xs,j) : W.Slot},
          same: {M.tupled(ys,i) == tuple : Bool},length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          count: K.Held(V.Count{},S.rows(ys),r),kind: K.Held(V.Cell{i,0n},S.cell(S.row_at(ys,i),0n),r)) ->
  {read(W.exec(H.advance(C.code(t)),W.leave(T.response(w,r)),m),m) ==
    U.goal(R.owner(a,xs),i,k,tail(t,own,tuple,xs,j,m,r)) : U.View}:
  match r:
    case X.Failed{}:
      +c = H.advance(C.code(t))
      %J.stop(c,m) : {read(_,m) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{True{},+zs}:
      (rec,keep) = keep
      (key,keep) = keep
      (row,keep) = keep
      (mode,keep) = keep
      (shift,flags) = keep
      +p = R.owner(a,xs)
      +c = H.advance(C.code(t))
      +v : W.Locals = W.SetAt{8n,W.Flag{True{}},w}
      %J.jump(c,m,1n,v,R.state(zs)) : {read(_,m) == U.goal(p,i,k,X.Flagged{True{},zs}) : U.View}
      U.exit(v,p,i,k,zs,True{},rec,key,shift,{==})
    case X.Flagged{False{},+zs}:
      +p = R.owner(a,xs)
      +c = C.code(t)
      +v = locals(w,S.row_at(xs,j))
      use(W.exec(H.advance(c),R.start(w,zs),m),W.exec(c,R.start(v,zs),m),m,U.goal(p,i,k,tail(t,own,tuple,xs,j,m,X.Flagged{False{},zs})),
        moved(c,a,xs,zs,j,w,m,at),
        rest(zs,i,D.wide(S.row_at(xs,j),6n),k,tuple,v,keep,{==},
          (%Equal.sym(Nat,S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(ys,i),0n),kind) : {Nat.is_eq(_,13n) == tuple : Bool} same),
          Equal.trans(Nat,S.rows(zs),S.rows(ys),S.rows(R.initial(a)),count,length)))

def through(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+want: U.View,ok: {F.path(f) == g : W.Flow},
            done: {read(W.exec(c,W.leave(g),m),m) == want : U.View}) ->
  {read(W.exec(c,W.leave(f),m),m) == want : U.View}:
  +x = F.path(W.exec(c,W.leave(f),m))
  +y = F.path(W.exec(c,W.leave(g),m))
  +z = F.path(W.exec(c,F.path(W.leave(g)),m))
  use(W.exec(c,W.leave(f),m),W.exec(c,W.leave(g),m),m,want,
    Equal.trans(W.Flow,x,z,y,F.exec(c,W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,ok)),
      Equal.sym(W.Flow,y,z,F.through(c,W.leave(g),m))),done)

def change(s: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,m: Nat) -> X.Reply:
  Bool.pick(X.Reply,Q.active(tuple,ys,S.row_at(xs,j)),T.reply(s,own,xs,ys,j,m),X.Flagged{False{},ys})

# The child query keeps the row count and the kind of the owning type.
def held(+q: V.Probe,+s: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,
         safe: {V.observable(q) == True{} : Bool}) ->
  K.Held(q,V.read(q,ys),change(s,own,tuple,xs,ys,j,m)):
  K.pick(q,V.read(q,ys),Q.active(tuple,ys,S.row_at(xs,j)),T.reply(s,own,xs,ys,j,m),X.Flagged{False{},ys},
    E.frame(s,q,own,S.Modulo{m},False{},xs,ys,D.At{G.key(xs,j)},safe),{==})

def ran(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+j: Nat,+k: Nat,+w: W.Locals,+f: W.Flow,+m: Nat,ih: U.Query(s,a,own,xs,m),rest: U.Loops(t,a,own,xs,m),
        ok: {F.path(f) == G.bit(w,Q.active(tuple,ys,S.row_at(xs,j)),ys) : W.Flow},
        rec: {W.get(w,0n) == R.owner(a,xs) : W.Slot},mode: {W.get(w,6n) == W.Flag{own} : W.Slot},
        saved: {W.get(w,9n) == W.Flag{False{}} : W.Slot},+at: {W.get(w,10n) == T.node(a,xs,j) : W.Slot},
        keep: U.Keep(a,xs,own,i,k,w),same: {M.tupled(ys,i) == tuple : Bool},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(W.exec(H.advance(C.code(t)),W.leave(W.exec(G.rest(C.code(s)),f,m)),m),m) ==
    U.goal(R.owner(a,xs),i,k,tail(t,own,tuple,xs,j,m,change(s,own,tuple,xs,ys,j,m))) : U.View}:
  +b = Q.active(tuple,ys,S.row_at(xs,j))
  +c = G.rest(C.code(s))
  +g = G.bit(w,b,ys)
  +r = change(s,own,tuple,xs,ys,j,m)
  through(H.advance(C.code(t)),W.exec(c,f,m),T.response(w,r),m,U.goal(R.owner(a,xs),i,k,tail(t,own,tuple,xs,j,m,r)),
    Equal.trans(W.Flow,F.path(W.exec(c,f,m)),F.path(W.exec(c,g,m)),T.response(w,r),F.exec(c,f,m,g,ok),
      T.execute(s,a,own,xs,ys,j,b,w,m,ih,rec,at,mode,saved,length)),
    after(t,a,own,xs,ys,i,j,k,tuple,w,m,r,rest,keep,at,same,length,
      held(V.Count{},s,own,tuple,xs,ys,j,m,{==}),held(V.Cell{i,0n},s,own,tuple,xs,ys,j,m,{==})))

def moved_to(+n: Nat,+v: W.Locals,+w: W.Locals,+x: W.Slot,ok: {W.get(w,n) == W.get(v,n) : W.Slot},old: {W.get(v,n) == x : W.Slot}) ->
  {W.get(w,n) == x : W.Slot}:
  Equal.trans(W.Slot,W.get(w,n),W.get(v,n),x,ok,old)

# Local facts about the frame after the kind test, taken over from the
# frame before it.
def tested(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+j: Nat,+k: Nat,+v: W.Locals,+f: W.Flow,+m: Nat,ih: U.Query(s,a,own,xs,m),rest: U.Loops(t,a,own,xs,m),
           mark: G.Marked(v,F.path(f),Q.active(tuple,ys,S.row_at(xs,j)),ys),
           keep: U.Keep(a,xs,own,i,k,v),at: {W.get(v,10n) == T.node(a,xs,j) : W.Slot},same: {M.tupled(ys,i) == tuple : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(W.exec(H.advance(C.code(t)),W.leave(W.exec(G.rest(C.code(s)),f,m)),m),m) ==
    U.goal(R.owner(a,xs),i,k,tail(t,own,tuple,xs,j,m,change(s,own,tuple,xs,ys,j,m))) : U.View}:
  (+w,facts) = mark
  (ok,facts) = facts
  (h0,facts) = facts
  (h1,facts) = facts
  (h4,facts) = facts
  (h6,facts) = facts
  (h7,facts) = facts
  (h8,facts) = facts
  (h9,h10) = facts
  (rec,keep) = keep
  (key,keep) = keep
  (row,keep) = keep
  (mode,keep) = keep
  (shift,keep) = keep
  (flag,saved) = keep
  +w0 = moved_to(0n,v,w,R.owner(a,xs),h0,rec)
  +w6 = moved_to(6n,v,w,W.Flag{own},h6,mode)
  +w9 = moved_to(9n,v,w,W.Flag{False{}},h9,saved)
  ran(s,t,a,own,tuple,xs,ys,i,j,k,w,f,m,ih,rest,ok,w0,w6,w9,moved_to(10n,v,w,T.node(a,xs,j),h10,at),
    (w0,(moved_to(1n,v,w,W.Long{i},h1,key),(moved_to(4n,v,w,U.home(a,xs,i),h4,row),(w6,
      (moved_to(7n,v,w,W.Small{k},h7,shift),(moved_to(8n,v,w,W.Flag{False{}},h8,flag),w9)))))),same,length)

def inside(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+j: Nat,+k: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),rest: U.Loops(t,a,own,xs,m),
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},row: {W.get(ls,4n) == U.home(a,xs,i) : W.Slot},
           keep: U.Keep(a,xs,own,i,k,ls),+same: {M.tupled(ys,i) == tuple : Bool},
           +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(H.tested(C.code(s),C.code(t),R.owner(a,xs),j,ls,ys,m),m) ==
    U.goal(R.owner(a,xs),i,k,tail(t,own,tuple,xs,j,m,change(s,own,tuple,xs,ys,j,m))) : U.View}:
  +p = R.owner(a,xs)
  +v = H.ready(p,ls,j)
  +c = C.code(s)
  +want = U.goal(p,i,k,tail(t,own,tuple,xs,j,m,change(s,own,tuple,xs,ys,j,m)))
  +f = W.exec(G.gate(),R.start(v,ys),m)
  %Equal.sym(W.Flow,W.exec(H.test(c),R.start(v,ys),m),W.exec(G.rest(c),f,m),G.join(c,R.start(v,ys),m)) :
    {read(W.exec(H.advance(C.code(t)),W.leave(_),m),m) == want : U.View}
  tested(s,t,a,own,tuple,xs,ys,i,j,k,v,f,m,ih,rest,G.execute(a,xs,ys,i,j,tuple,ls,m,rec,row,same,length),keep,{==},same,length)

def choose(+sign: Cmp,+bound: Cmp,+f: W.Flow,+g: W.Flow,+m: Nat,+p: W.Slot,+ls: W.Locals,
           +i: Nat,+k: Nat,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           ok: {F.path(f) == L.valid(sign,bound,W.Jump{1n,ls,R.state(ys)},F.path(g)) : W.Flow},
           pass: {read(g,m) == U.goal(p,i,k,r) : U.View},
           done: {U.live(ls,R.state(ys)) == U.goal(p,i,k,X.Flagged{False{},ys}) : U.View}) ->
  {read(f,m) == U.goal(p,i,k,Bool.pick(X.Reply,Cmp.is_ge(sign),
    Bool.pick(X.Reply,Cmp.is_lt(bound),r,X.Failed{}),X.Flagged{False{},ys})) : U.View}:
  match sign bound:
    case LT{} _: use(f,W.Jump{1n,ls,R.state(ys)},m,U.goal(p,i,k,X.Flagged{False{},ys}),ok,done)
    case EQ{} LT{}: use(f,g,m,U.goal(p,i,k,r),ok,pass)
    case EQ{} EQ{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case EQ{} GT{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case GT{} LT{}: use(f,g,m,U.goal(p,i,k,r),ok,pass)
    case GT{} EQ{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case GT{} GT{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})

def empty(+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Loops(S.Exhausted{},a,own,xs,m):
  +ys => +i => +j => +k => +tuple => +ls => keep => cursor => same => count => {==}

def pass(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+j: Nat,+k: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),rest: U.Loops(t,a,own,xs,m),
         keep: U.Keep(a,xs,own,i,k,ls),cursor: {W.get(ls,15n) == W.Long{j} : W.Slot},
         same: {M.tupled(ys,i) == tuple : Bool},length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(W.exec(C.step(C.code(s),C.code(t)),R.start(ls,ys),m),m) ==
    U.goal(R.owner(a,xs),i,k,Q.run(S.Visit{s,t},own,S.Modulo{m},tuple,xs,ys,D.At{j})) : U.View}:
  (rec,keep) = keep
  (key,keep) = keep
  (row,keep) = keep
  (mode,keep) = keep
  (shift,keep) = keep
  (flag,saved) = keep
  +rec = rec
  +key = key
  +row = row
  +shift = shift
  +flag = flag
  +p = R.owner(a,xs)
  +c = C.code(s)
  +d = C.code(t)
  choose(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),W.exec(C.step(c,d),R.start(ls,ys),m),
    H.tested(c,d,p,j,ls,ys,m),m,p,ls,i,k,ys,tail(t,own,tuple,xs,j,m,change(s,own,tuple,xs,ys,j,m)),
    H.simulate(a,xs,ys,ls,m,c,d,j,rec,cursor),
    inside(s,t,a,own,tuple,xs,ys,i,j,k,ls,m,ih,rest,rec,row,(rec,(key,(row,(mode,(shift,(flag,saved)))))),same,length),
    U.exit(ls,p,i,k,ys,False{},rec,key,shift,flag))

def visit(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          ih: U.Query(s,a,own,xs,m),rest: U.Loops(t,a,own,xs,m)) -> U.Loops(S.Visit{s,t},a,own,xs,m):
  +ys => +i => +j => +k => +tuple => +ls => keep => cursor => same => length =>
    pass(s,t,a,own,tuple,xs,ys,i,j,k,ls,m,ih,rest,keep,cursor,same,length)
