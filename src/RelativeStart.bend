import Base
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./RelativeAdvance.bend as G
import ./RelativeBranch.bend as B
import ./RelativeCode.bend as C
import ./RelativeEnter.bend as N
import ./RelativeFetch.bend as H
import ./RelativeFields.bend as I
import ./RelativeLoop.bend as U
import ./RelativeRule.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageRule.bend as K
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# The scan sits inside two labels of the kind tests.
def out(f: W.Flow) -> U.View:
  U.look(W.leave(W.leave(f)))

def use(+f: W.Flow,+g: W.Flow,+v: U.View,ok: {F.path(f) == F.path(g) : W.Flow},done: {out(g) == v : U.View}) ->
  {out(f) == v : U.View}:
  U.use(W.leave(W.leave(f)),W.leave(W.leave(g)),v,L.leave(W.leave(f),W.leave(g),L.leave(f,g,ok)),done)

def settle(+f: W.Flow,+p: W.Slot,+i: Nat,+k: Nat,+r: X.Reply,ok: U.Holds(U.goal(p,i,k,r),f)) ->
  {out(f) == U.goal(p,i,k,r) : U.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {out(_) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{+b,+ys}:
      (same,rec,key,shift,flag) = ok
      %Equal.sym(W.Flow,f,R.start(U.frame(f),ys),same) : {out(_) == U.goal(p,i,k,X.Flagged{b,ys}) : U.View}
      U.exit(U.frame(f),p,i,k,ys,b,rec,key,shift,flag)

def stable(+f: W.Flow) -> {F.path(f) == F.path(F.path(f)) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: stable(l)
    case W.Fork{False{},l,r}: stable(r)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def finish(+f: W.Flow,+p: W.Slot,+i: Nat,+k: Nat,+r: X.Reply,ok: {U.look(f) == U.goal(p,i,k,r) : U.View}) ->
  {out(f) == U.goal(p,i,k,r) : U.View}:
  +v = U.goal(p,i,k,r)
  use(f,F.path(f),v,stable(f),settle(F.path(f),p,i,k,r,U.evidence(f,v,ok)))

def cursor(xs: List<&2,List<&2,Nat>>,k: Nat,sign: Cmp,bound: Cmp,+row: List<&2,Nat>) -> D.Cursor:
  +k = k
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},
    Bool.pick(D.Cursor,Bool.and(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),Cmp.is_ge(sign)),
      Bool.pick(D.Cursor,Cmp.is_lt(bound),D.At{D.wide(S.row_at(xs,S.cell(row,3n)),4n)},D.Outside{}),D.NoFields{}))

def Reach(op: W.Code,+f: W.Flow,m: Nat,v: U.View) -> Type:
  {out(W.exec(U.loop(op),f,m)) == v : U.View}

# Only one arm of the compiled cursor selection survives each kind.
def choose(+n: Nat,+sign: Cmp,+bound: Cmp,+op: W.Code,+m: Nat,+a: R.ABI,+own: Bool,+i: Nat,+k: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +s: S.Schedule,+t: Bool,+none: W.Flow,+one: W.Locals,+two: W.Locals,
           hn: Reach(op,none,m,U.goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},t,xs,ys,D.NoFields{}))),
           hw: @+ls: W.Locals -> @+j: Nat -> @ok: U.Keep(a,xs,own,i,k,W.SetAt{9n,W.Flag{False{}},ls}) ->
             Reach(op,R.start(I.start(ls,W.Long{j}),ys),m,U.goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},t,xs,ys,D.At{j}))),
           hi: U.Keep(a,xs,own,i,k,W.SetAt{9n,W.Flag{False{}},one}),hd: U.Keep(a,xs,own,i,k,W.SetAt{9n,W.Flag{False{}},two}),
           ht: Reach(op,W.Trap{},m,U.goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},t,xs,ys,D.Outside{})))) ->
  Reach(op,I.select(n,sign,none,R.start(I.start(one,W.Long{S.cell(row,4n)}),ys),
    L.bounded(bound,R.start(I.start(two,W.Long{D.wide(S.row_at(xs,S.cell(row,3n)),4n)}),ys)),
    L.bounded(bound,R.start(I.start(two,W.Long{D.wide(S.row_at(xs,S.cell(row,3n)),4n)}),ys))),m,
    U.goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},t,xs,ys,cursor(xs,n,sign,bound,row)))):
  match n sign bound:
    case 0n _ _: hn
    case 1n _ _: hn
    case 2n _ _: hn
    case 3n _ _: hn
    case 4n _ _: hn
    case 5n _ _: hn
    case 6n _ _: hn
    case 7n _ _: hn
    case 8n LT{} _: hn
    case 8n EQ{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 8n EQ{} EQ{}: ht
    case 8n EQ{} GT{}: ht
    case 8n GT{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 8n GT{} EQ{}: ht
    case 8n GT{} GT{}: ht
    case 9n LT{} _: hn
    case 9n EQ{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 9n EQ{} EQ{}: ht
    case 9n EQ{} GT{}: ht
    case 9n GT{} LT{}: hw(two,D.wide(S.row_at(xs,S.cell(row,3n)),4n),hd)
    case 9n GT{} EQ{}: ht
    case 9n GT{} GT{}: ht
    case 10n _ _: hn
    case 11n _ _: hn
    case 12n _ _: hn
    case 13n _ _: hw(one,S.cell(row,4n),hi)
    case 14n+_ _ _: hn

def none(+s: S.Schedule,+t: S.Schedule,+ls: W.Locals,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +m: Nat,+p: W.Slot,+i: Nat,+k: Nat,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         shift: {W.get(ls,7n) == W.Small{k} : W.Slot},flag: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  Reach(C.code(S.Visit{s,t}),R.start(I.none(ls),ys),m,U.goal(p,i,k,Q.run(S.Visit{s,t},own,S.Modulo{m},tuple,xs,ys,D.NoFields{}))):
  +v = I.none(ls)
  +c = C.code(s)
  +d = C.code(t)
  +f = W.exec(C.step(c,d),R.start(v,ys),m)
  +g : W.Flow = W.Jump{1n,v,R.state(ys)}
  +r : X.Reply = X.Flagged{False{},ys}
  finish(W.exec(U.loop(C.step(c,d)),R.start(v,ys),m),p,i,k,r,
    G.use(f,g,m,U.goal(p,i,k,r),H.dropped(c,d,v,ys,m),U.exit(v,p,i,k,ys,False{},rec,key,shift,flag)))

def next(+s: S.Schedule,+a: R.ABI,+own: Bool,+tuple: Bool,+ls: W.Locals,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +m: Nat,+i: Nat,+j: Nat,+k: Nat,ih: U.Loops(s,a,own,xs,m),
         ok: U.Keep(a,xs,own,i,k,W.SetAt{9n,W.Flag{False{}},ls}),same: {B.tupled(ys,i) == tuple : Bool},
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Reach(C.code(s),R.start(I.start(ls,W.Long{j}),ys),m,U.goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},tuple,xs,ys,D.At{j}))):
  +v = I.start(ls,W.Long{j})
  finish(W.exec(U.loop(C.code(s)),R.start(v,ys),m),R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},tuple,xs,ys,D.At{j}),
    ih(ys,i,j,k,tuple,v,ok,{==},same,length))

def execute(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,ih: U.Loops(S.Visit{s,t},a,own,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +mode: {W.get(ls,6n) == W.Flag{own} : W.Slot},+shift: {W.get(ls,7n) == W.Small{k} : W.Slot},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {out(W.exec(C.fields(C.code(S.Visit{s,t})),R.start(N.ready(R.owner(a,xs),i,ls),ys),m)) ==
   U.goal(R.owner(a,xs),i,k,Q.run(S.Visit{s,t},own,S.Modulo{m},B.tupled(ys,i),xs,ys,K.first(xs,S.row_at(ys,i)))) : U.View}:
  +p = R.owner(a,xs)
  +q : S.Schedule = S.Visit{s,t}
  +op = C.code(q)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +tuple = B.tupled(ys,i)
  +decl = S.cell(row,3n)
  +bound = Nat.cmp(decl,S.rows(xs))
  +f = W.exec(I.prefix(),R.start(v,ys),m)
  +far = I.end(a,xs,ys,i,ls)
  +g = I.begin(v,row,ys,far,far)
  +want = U.goal(p,i,k,Q.run(q,own,S.Modulo{m},tuple,xs,ys,K.first(xs,row)))
  %Equal.sym(W.Flow,W.exec(C.fields(op),R.start(v,ys),m),W.exec(U.loop(op),f,m),I.join(op,R.start(v,ys),m)) :
    {out(_) == want : U.View}
  use(W.exec(U.loop(op),f,m),W.exec(U.loop(op),g,m),want,F.exec(U.loop(op),f,m,g,I.prepare(a,xs,ys,i,ls,m,rec)),
    choose(S.cell(row,0n),Z.compare(decl,0n),bound,op,m,a,own,i,k,xs,ys,row,q,tuple,
      R.start(I.none(v),ys),W.SetAt{15n,W.Limit{True{},0n},v},I.node(p,v,decl),
      none(s,t,v,own,tuple,xs,ys,m,p,i,k,rec,key,shift,{==}),
      +w => +j => ok => next(q,a,own,tuple,w,xs,ys,m,i,j,k,ih,ok,{==},length),
      (rec,(key,({==},(mode,(shift,({==},{==})))))),(rec,(key,({==},(mode,(shift,({==},{==})))))),{==}))
