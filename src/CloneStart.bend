import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CloneBranches.bend as H
import ./CloneEnter.bend as N
import ./CloneExit.bend as V
import ./CloneLoop.bend as U
import ./CloneRule.bend as Z
import ./CloneAttempt.bend as A
import ./CloneFetch.bend as G
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as D
import ./SizeGate.bend as Y
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F

# Tuple.first is already a full i64. Struct and enum declarations
# identify a node whose first field must be widened on loop entry.
def order(k: U.Scan,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>) -> Cmp:
  match k:
    case U.Items{}: LT{}
    case _: Nat.cmp(S.cell(row,3n),S.rows(xs))

def first(k: U.Scan,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>) -> Nat:
  match k:
    case U.Items{}: S.cell(row,4n)
    case _: S.cell(S.row_at(xs,S.cell(row,3n)),4n)

def cursor(+k: U.Scan,o: Cmp,j: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Cmp.is_lt(o),D.At{U.wide(k,j)},D.Outside{})

def declared(+p: W.Slot,ls: W.Locals,decl: Nat,j: Nat) -> W.Locals:
  W.SetAt{7n,W.Flag{False{}},W.SetAt{5n,W.Full32{j},W.SetAt{13n,W.Long{decl},
    W.SetAt{12n,Y.table(Y.header(p)),W.SetAt{5n,Y.header(p),ls}}}}}

def frame(k: U.Scan,p: W.Slot,ls: W.Locals,decl: Nat,j: Nat) -> W.Locals:
  match k:
    case U.Items{}: W.SetAt{4n,W.Flag{False{}},W.SetAt{12n,W.Long{j},ls}}
    case _: declared(p,ls,decl,j)

def loaded(+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(V.enter(k,N.ready(R.owner(a,xs),i,ls),ys,R.owner(a,xs),m)) ==
    G.pick(order(k,xs,S.row_at(ys,i)),R.start(frame(k,R.owner(a,xs),N.ready(R.owner(a,xs),i,ls),
      S.cell(S.row_at(ys,i),3n),first(k,xs,S.row_at(ys,i))),ys)) : W.Flow}:
  match k:
    case U.Fields{}: {==}
    case U.Variants{}: {==}
    case U.Items{}: {==}

def kept(+k: U.Scan,+p: W.Slot,+i: Nat,+d: Nat,+ls: W.Locals,+decl: Nat,+j: Nat,
         owner: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         depth: {W.get(ls,2n) == W.Long{d} : W.Slot}) ->
  A.Keep(k,p,i,d,j,frame(k,p,N.ready(p,i,ls),decl,j)):
  match k:
    case U.Fields{}: (owner,key,depth,{==},{==},{==})
    case U.Variants{}: (owner,key,depth,{==},{==},{==})
    case U.Items{}: (owner,key,depth,{==},{==},{==})

def outside(+s: S.Schedule,+m: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat) ->
  {Z.run(s,S.Modulo{m},n,xs,ys,D.Outside{},d) == X.Failed{} : X.Reply}:
  match s:
    case S.Visit{_,_}: {==}
    case S.Query{S.Visit{_,_}}: {==}
    case S.Query{S.Query{_}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def bad(+s: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+d: Nat,+m: Nat,+f: W.Flow,ok: {F.path(f) == W.Trap{} : W.Flow}) ->
  {U.look(W.exec(U.loop(U.code(s,U.mode(k),a,xs)),f,m)) ==
    U.goal(R.owner(a,xs),i,d,Z.run(s,S.Modulo{m},U.mode(k),xs,ys,D.Outside{},d)) : U.View}:
  +op = U.loop(U.code(s,U.mode(k),a,xs))
  +r = Z.run(s,S.Modulo{m},U.mode(k),xs,ys,D.Outside{},d)
  %Equal.sym(X.Reply,r,X.Failed{},outside(s,m,U.mode(k),xs,ys,d)) :
    {U.look(W.exec(op,f,m)) == U.goal(R.owner(a,xs),i,d,_) : U.View}
  U.use(W.exec(op,f,m),W.Trap{},U.LoopTrap{},F.exec(op,f,m,W.Trap{},ok),{==})

def start(+o: Cmp,+s: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+j: Nat,+m: Nat,+f: W.Flow,+ls: W.Locals,ih: U.Loops(s,a,xs,m),
          ok: {F.path(f) == G.pick(o,R.start(ls,ys)) : W.Flow},hold: A.Keep(k,R.owner(a,xs),i,d,j,ls),
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(W.exec(U.loop(U.code(s,U.mode(k),a,xs)),f,m)) ==
   U.goal(R.owner(a,xs),i,d,Z.run(s,S.Modulo{m},U.mode(k),xs,ys,cursor(k,o,j),d)) : U.View}:
  match o:
    case LT{}:
      (owner,key,depth,zero,saved,cur) = hold
      +op = U.loop(U.code(s,U.mode(k),a,xs))
      +r = U.result(s,k,xs,ys,j,d,m)
      U.use(W.exec(op,f,m),W.exec(op,R.start(ls,ys),m),U.goal(R.owner(a,xs),i,d,r),
        F.exec(op,f,m,R.start(ls,ys),ok),ih(k,ys,i,d,j,ls,owner,key,depth,zero,saved,cur,length))
    case EQ{}: bad(s,k,a,xs,ys,i,d,m,f,ok)
    case GT{}: bad(s,k,a,xs,ys,i,d,m,f,ok)

def view(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,m: Nat) -> U.View:
  +p = R.owner(a,xs)
  H.branch(k,U.code(s,U.mode(k),a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs),N.ready(p,i,ls),ys,p,m)

def result(+k: U.Scan,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,d: Nat,m: Nat) -> X.Reply:
  +row = S.row_at(ys,i)
  Z.run(s,S.Modulo{m},U.mode(k),xs,ys,cursor(k,order(k,xs,row),first(k,xs,row)),d)

def execute(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,ih: U.Loops(s,a,xs,m),
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            depth: {W.get(ls,2n) == W.Long{d} : W.Slot},length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {view(k,s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,d,result(k,s,xs,ys,i,d,m)) : U.View}:
  +p = R.owner(a,xs)
  +ls2 = N.ready(p,i,ls)
  +f = V.enter(k,ls2,ys,p,m)
  +row = S.row_at(ys,i)
  +j = first(k,xs,row)
  +decl = S.cell(row,3n)
  V.connect(k,U.code(s,U.mode(k),a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs),ls2,ys,p,m,i,d,result(k,s,xs,ys,i,d,m),
    start(order(k,xs,row),s,k,a,xs,ys,i,d,j,m,f,frame(k,p,ls2,decl,j),ih,loaded(k,a,xs,ys,i,ls,m),
      kept(k,p,i,d,ls,decl,j,owner,key,depth),length))
