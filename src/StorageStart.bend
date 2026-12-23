import Base
import ./Bits.bend as B
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageAdvance.bend as G
import ./StorageCode.bend as C
import ./StorageEnter.bend as N
import ./StorageFetch.bend as H
import ./StorageFields.bend as I
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# The scan sits inside four labels of the kind tests. An open variant
# leaves by the first of them, and every other path falls through.
def out(f: W.Flow) -> U.View:
  U.look(W.leave(W.leave(W.leave(W.leave(f)))))

def use(+f: W.Flow,+g: W.Flow,+v: U.View,ok: {F.path(f) == F.path(g) : W.Flow},done: {out(g) == v : U.View}) ->
  {out(f) == v : U.View}:
  U.use(W.leave(W.leave(W.leave(W.leave(f)))),W.leave(W.leave(W.leave(W.leave(g)))),v,
    L.leave(W.leave(W.leave(W.leave(f))),W.leave(W.leave(W.leave(g))),
      L.leave(W.leave(W.leave(f)),W.leave(W.leave(g)),L.leave(W.leave(f),W.leave(g),L.leave(f,g,ok)))),done)

def settle(+f: W.Flow,+p: W.Slot,+i: Nat,+r: X.Reply,ok: U.Holds(U.goal(p,i,r),f)) ->
  {out(f) == U.goal(p,i,r) : U.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {out(_) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{+b,+ys}:
      (same,rec,key,flag) = ok
      %Equal.sym(W.Flow,f,R.start(U.frame(f),ys),same) : {out(_) == U.goal(p,i,X.Flagged{b,ys}) : U.View}
      U.exit(U.frame(f),p,i,ys,b,rec,key,flag)

def stable(+f: W.Flow) -> {F.path(f) == F.path(F.path(f)) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: stable(l)
    case W.Fork{False{},l,r}: stable(r)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def finish(+f: W.Flow,+p: W.Slot,+i: Nat,+r: X.Reply,ok: {U.look(f) == U.goal(p,i,r) : U.View}) ->
  {out(f) == U.goal(p,i,r) : U.View}:
  +v = U.goal(p,i,r)
  use(f,F.path(f),v,stable(f),settle(F.path(f),p,i,r,U.evidence(f,v,ok)))

def cursor(xs: List<&2,List<&2,Nat>>,k: Nat,sign: Cmp,bound: Cmp,+row: List<&2,Nat>) -> D.Cursor:
  +k = k
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},
    Bool.pick(D.Cursor,Bool.and(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),Cmp.is_ge(sign)),
      Bool.pick(D.Cursor,Cmp.is_lt(bound),D.At{D.wide(S.row_at(xs,S.cell(row,3n)),4n)},D.Outside{}),D.NoFields{}))

def ends(op: W.Code,f: W.Flow,m: Nat) -> U.View:
  out(W.exec(U.loop(op),f,m))

def Reach(op: W.Code,+f: W.Flow,m: Nat,p: W.Slot,i: Nat,r: X.Reply) -> Type:
  {ends(op,f,m) == U.goal(p,i,r) : U.View}

def scan(s: S.Schedule,m: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  Q.run(s,S.Modulo{m},xs,ys,at)

def Keep(+p: W.Slot,+i: Nat,+ls: W.Locals) -> Type:
  {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == W.Long{i} : W.Slot} & {W.get(ls,5n) == W.Flag{True{}} : W.Slot}

# Only one arm of the compiled cursor selection survives each kind.
def choose(+k: Nat,+shut: Bool,+sign: Cmp,+bound: Cmp,+s: S.Schedule,+op: W.Code,+m: Nat,+p: W.Slot,+i: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +stop: W.Flow,+none: W.Flow,+one: W.Locals,+two: W.Locals,
           hs: Reach(op,stop,m,p,i,X.Flagged{False{},ys}),
           hn: Reach(op,none,m,p,i,scan(s,m,xs,ys,D.NoFields{})),
           hw: @+ls: W.Locals -> @+j: Nat -> @ok: Keep(p,i,ls) ->
             Reach(op,R.start(I.start(ls,W.Long{j}),ys),m,p,i,scan(s,m,xs,ys,D.At{j})),
           hi: Keep(p,i,one),hd: Keep(p,i,two),
           ht: Reach(op,W.Trap{},m,p,i,scan(s,m,xs,ys,D.Outside{}))) ->
  Reach(op,I.select(k,shut,sign,stop,none,R.start(I.start(one,W.Long{S.cell(row,4n)}),ys),
    L.bounded(bound,R.start(I.start(two,W.Long{D.wide(S.row_at(xs,S.cell(row,3n)),4n)}),ys))),m,p,i,
    Bool.pick(X.Reply,Bool.and(Nat.is_eq(k,9n),Bool.not(shut)),X.Flagged{False{},ys},
      scan(s,m,xs,ys,cursor(xs,k,sign,bound,row)))):
  match k shut sign bound:
    case 0n _ _ _: hn
    case 1n _ _ _: hn
    case 2n _ _ _: hn
    case 3n _ _ _: hn
    case 4n _ _ _: hn
    case 5n _ _ _: hn
    case 6n _ _ _: hn
    case 7n _ _ _: hn
    case 8n _ LT{} _: hn
    case 8n _ EQ{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 8n _ EQ{} EQ{}: ht
    case 8n _ EQ{} GT{}: ht
    case 8n _ GT{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 8n _ GT{} EQ{}: ht
    case 8n _ GT{} GT{}: ht
    case 9n False{} _ _: hs
    case 9n True{} LT{} _: hn
    case 9n True{} EQ{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 9n True{} EQ{} EQ{}: ht
    case 9n True{} EQ{} GT{}: ht
    case 9n True{} GT{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 9n True{} GT{} EQ{}: ht
    case 9n True{} GT{} GT{}: ht
    case 10n _ _ _: hn
    case 11n _ _ _: hn
    case 12n _ _ _: hn
    case 13n _ _ _: hw(one,S.cell(row,4n),hi)
    case 14n+_ _ _ _: hn

def opened(+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+p: W.Slot,+i: Nat,
           rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  Reach(op,I.open(ls,ys),m,p,i,X.Flagged{False{},ys}):
  +v : W.Locals = W.SetAt{5n,W.Flag{False{}},ls}
  U.exit(v,p,i,ys,False{},rec,key,{==})

def none(+s: S.Schedule,+t: S.Schedule,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+p: W.Slot,+i: Nat,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         flag: {W.get(ls,5n) == W.Flag{True{}} : W.Slot}) ->
  Reach(C.code(S.Visit{s,t}),R.start(I.none(ls),ys),m,p,i,scan(S.Visit{s,t},m,xs,ys,D.NoFields{})):
  +v = I.none(ls)
  +c = C.code(s)
  +d = C.code(t)
  +f = W.exec(C.step(c,d),R.start(v,ys),m)
  +g : W.Flow = W.Jump{1n,v,R.state(ys)}
  +r : X.Reply = X.Flagged{True{},ys}
  finish(W.exec(U.loop(C.step(c,d)),R.start(v,ys),m),p,i,r,
    G.use(f,g,m,U.goal(p,i,r),H.dropped(c,d,v,ys,m),U.exit(v,p,i,ys,True{},rec,key,flag)))

def next(+s: S.Schedule,+a: R.ABI,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+i: Nat,+j: Nat,
         ih: U.Loops(s,a,xs,m),
         ok: Keep(R.owner(a,xs),i,ls),length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Reach(C.code(s),R.start(I.start(ls,W.Long{j}),ys),m,R.owner(a,xs),i,scan(s,m,xs,ys,D.At{j})):
  (rec,key,flag) = ok
  +v = I.start(ls,W.Long{j})
  finish(W.exec(U.loop(C.code(s)),R.start(v,ys),m),R.owner(a,xs),i,scan(s,m,xs,ys,D.At{j}),
    ih(ys,i,j,v,rec,key,flag,{==},{==},length))

def prepare(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.exec(I.prefix(),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   I.begin(N.ready(R.owner(a,xs),i,ls),S.row_at(ys,i),ys,
     L.bounded(Nat.cmp(S.cell(S.row_at(ys,i),3n),S.rows(xs)),
       R.start(I.deep(R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),xs,S.row_at(ys,i)),ys))) : W.Flow}:
  +p = R.owner(a,xs)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +end = L.bounded(Nat.cmp(S.cell(row,3n),S.rows(xs)),R.start(I.deep(p,v,xs,row),ys))
  %I.loaded(a,xs,ys,i,ls,m) : {F.path(W.exec(I.prefix(),R.start(v,ys),m)) == I.begin(v,row,ys,_) : W.Flow}
  %rec : {F.path(W.exec(I.prefix(),R.start(v,ys),m)) == I.begin(v,row,ys,I.load(_,v,ys,m)) : W.Flow}
  I.evaluate(a,xs,ys,i,ls,m)

def execute(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Loops(S.Visit{s,t},a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {out(W.exec(C.rest(C.code(S.Visit{s,t})),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   U.goal(R.owner(a,xs),i,Bool.pick(X.Reply,Q.variable(S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),5n)),
     X.Flagged{False{},ys},scan(S.Visit{s,t},m,xs,ys,Q.first(xs,S.row_at(ys,i))))) : U.View}:
  +p = R.owner(a,xs)
  +q : S.Schedule = S.Visit{s,t}
  +op = C.code(q)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +decl = S.cell(row,3n)
  +bound = Nat.cmp(decl,S.rows(xs))
  +f = W.exec(I.prefix(),R.start(v,ys),m)
  +far = L.bounded(bound,R.start(I.deep(p,v,xs,row),ys))
  +g = I.begin(v,row,ys,far)
  +want = U.goal(p,i,Bool.pick(X.Reply,Q.variable(k,S.cell(row,5n)),
     X.Flagged{False{},ys},scan(q,m,xs,ys,Q.first(xs,row))))
  %Equal.sym(W.Flow,W.exec(C.rest(op),R.start(v,ys),m),W.exec(U.loop(op),f,m),I.join(op,R.start(v,ys),m)) :
    {out(_) == want : U.View}
  use(W.exec(U.loop(op),f,m),W.exec(U.loop(op),g,m),want,F.exec(U.loop(op),f,m,g,prepare(a,xs,ys,i,ls,m,rec)),
    choose(k,Nat.is_eq(B.single(31n,S.cell(row,5n)),0n),Z.compare(decl,0n),bound,q,op,m,p,i,xs,ys,row,
      I.open(v,ys),R.start(I.none(v),ys),W.SetAt{10n,W.Limit{True{},0n},v},I.node(p,v,decl),
      opened(op,v,ys,m,p,i,rec,key),none(s,t,v,xs,ys,m,p,i,rec,key,{==}),
      +w => +j => ok => next(q,a,w,xs,ys,m,i,j,ih,ok,length),(rec,key,{==}),(rec,key,{==}),{==}))
