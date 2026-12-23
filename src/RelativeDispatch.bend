import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./RelativeArray.bend as Y
import ./RelativeBranch.bend as B
import ./RelativeCode.bend as C
import ./RelativeEnter.bend as N
import ./RelativeKind.bend as G
import ./RelativeLoop.bend as U
import ./RelativeRule.bend as Q
import ./RelativeStart.bend as V
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageRule.bend as K
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# The array arm jumps over the field scan before the last two labels.
def array(+child: W.Code,+loop: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.exec(C.fields(loop),W.leave(W.exec(Y.arm(child),R.start(ls,ys),m)),m)

def fixed(+p: W.Slot,+key: W.Slot,+k: W.Slot,+b: Bool,+ys: List<&2,List<&2,Nat>>) -> U.View:
  U.LiveLoop{p,key,k,W.Flag{b},R.state(ys)}

# A reference with a stored width still has to know which question was
# asked. That argument lives in a local with an abstract frame.
def reference() -> W.Code:
  A.block(0n,C.decision())

def owned() -> W.Code:
  A.after(1n,G.yes(A.after(23n,reference())))

def gate(+child: W.Code,+loop: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,o: W.Slot) -> U.View:
  U.look(W.leave(W.exec(A.after(1n,C.choice(child,loop)),
    W.leave(W.exec(A.after(24n,reference()),
      W.leave(W.exec(owned(),W.push(o,ls,W.EmptyStack{},R.state(ys)),m)),m)),m)))

def raw(+child: W.Code,+loop: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+m: Nat,
        +p: W.Slot,+key: W.Slot,+s: W.Slot,o: W.Slot) -> U.View:
  +k = S.cell(row,0n)
  Bool.pick(U.View,Nat.is_ne(k,7n),
    Bool.pick(U.View,Nat.is_ne(k,5n),V.out(W.exec(C.fields(loop),R.start(ls,ys),m)),V.out(array(child,loop,ls,ys,m))),
    Bool.pick(U.View,Cmp.is_ge(Z.compare(S.cell(row,11n),0n)),gate(child,loop,ls,ys,m,o),fixed(p,key,s,False{},ys)))

def evaluate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
             +child: W.Code,+loop: W.Code) ->
  {U.look(N.run(C.choice(child,loop),N.ready(R.owner(a,xs),i,ls),ys,m)) ==
   raw(child,loop,N.ready(R.owner(a,xs),i,ls),ys,S.row_at(ys,i),m,W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),W.get(ls,6n)) : U.View}:
  {==}

def pool(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
         +child: W.Code,+loop: W.Code,+own: Bool) ->
  {gate(child,loop,N.ready(R.owner(a,xs),i,ls),ys,m,W.Flag{own}) ==
   Bool.pick(U.View,Bool.not(own),fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),True{},ys),
     fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),Cmp.is_lt(Z.compare(S.cell(S.row_at(ys,i),13n),0n)),ys)) : U.View}:
  {==}

def landed(+skip: W.Code,+ls: W.Locals,+m: Nat,+p: W.Slot,+i: Nat,+k: Nat,+r: X.Reply,
           rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           shift: {W.get(ls,7n) == W.Small{k} : W.Slot}) ->
  {V.out(W.exec(skip,W.leave(Y.response(ls,r)),m)) == U.goal(p,i,k,r) : U.View}:
  match r:
    case X.Failed{}:
      %J.stop(skip,m) : {V.out(_) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{+b,+ys}:
      +v : W.Locals = W.SetAt{8n,W.Flag{b},ls}
      %J.jump(skip,m,0n,v,R.state(ys)) : {V.out(_) == U.goal(p,i,k,X.Flagged{b,ys}) : U.View}
      U.exit(v,p,i,k,ys,b,rec,key,shift,{==})

# An open array keeps the result that was false before the arm.
def opened(+skip: W.Code,+ls: W.Locals,+m: Nat,+p: W.Slot,+i: Nat,+k: Nat,+ys: List<&2,List<&2,Nat>>,
           rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           shift: {W.get(ls,7n) == W.Small{k} : W.Slot},flag: {W.get(ls,8n) == W.Flag{False{}} : W.Slot}) ->
  {V.out(W.exec(skip,W.leave(Y.no(ls,ys)),m)) == U.goal(p,i,k,X.Flagged{False{},ys}) : U.View}:
  %J.jump(skip,m,0n,ls,R.state(ys)) : {V.out(_) == U.goal(p,i,k,X.Flagged{False{},ys}) : U.View}
  U.exit(ls,p,i,k,ys,False{},rec,key,shift,flag)

def settle(+c: Bool,+skip: W.Code,+m: Nat,+p: W.Slot,+i: Nat,+k: Nat,+f: W.Flow,+g: W.Flow,+r: X.Reply,+q: X.Reply,
           one: {V.out(W.exec(skip,W.leave(f),m)) == U.goal(p,i,k,r) : U.View},
           two: {V.out(W.exec(skip,W.leave(g),m)) == U.goal(p,i,k,q) : U.View}) ->
  {V.out(W.exec(skip,W.leave(Bool.pick(W.Flow,c,f,g)),m)) == U.goal(p,i,k,Bool.pick(X.Reply,c,r,q)) : U.View}:
  match c:
    case True{}: one
    case False{}: two

def element(+s: S.Schedule,+loop: W.Code,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,own,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            mode: {W.get(ls,6n) == W.Flag{own} : W.Slot},+shift: {W.get(ls,7n) == W.Small{k} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {V.out(array(C.code(s),loop,N.ready(R.owner(a,xs),i,ls),ys,m)) ==
   U.goal(R.owner(a,xs),i,k,Y.choice(s,own,xs,ys,S.row_at(ys,i),m)) : U.View}:
  +p = R.owner(a,xs)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +skip = C.fields(loop)
  +c = K.closed(S.cell(row,9n),S.cell(row,2n))
  +r = Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{S.cell(row,1n)})
  +g = Y.answer(v,ys,row,r)
  +f = W.exec(Y.arm(C.code(s)),R.start(v,ys),m)
  +x = W.exec(skip,W.leave(f),m)
  +y = W.exec(skip,W.leave(g),m)
  +z = W.exec(skip,F.path(W.leave(g)),m)
  V.use(x,y,U.goal(p,i,k,Y.choice(s,own,xs,ys,row,m)),
    Equal.trans(W.Flow,F.path(x),F.path(z),F.path(y),
      F.exec(skip,W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,Y.execute(s,a,own,xs,ys,i,ls,m,ih,rec,mode,length))),
      Equal.sym(W.Flow,F.path(y),F.path(z),F.through(skip,W.leave(g),m))),
    settle(c,skip,m,p,i,k,Y.response(v,r),Y.no(v,ys),r,X.Flagged{False{},ys},
      landed(skip,v,m,p,i,k,r,rec,key,shift),opened(skip,v,m,p,i,k,ys,rec,key,shift,{==})))

def refer(+own: Bool,+width: Cmp,+pool: Cmp,+p: W.Slot,+key: W.Slot,+k: W.Slot,+ys: List<&2,List<&2,Nat>>) -> U.View:
  Bool.pick(U.View,Cmp.is_ge(width),Bool.pick(U.View,Bool.not(own),fixed(p,key,k,True{},ys),
    fixed(p,key,k,Cmp.is_lt(pool),ys)),fixed(p,key,k,False{},ys))

def linked(+own: Bool,+width: Cmp,+pool: Cmp,+p: W.Slot,+i: Nat,+k: Nat,+ys: List<&2,List<&2,Nat>>) ->
  {refer(own,width,pool,p,W.Long{i},W.Small{k},ys) ==
   U.goal(p,i,k,X.Flagged{Bool.and(Cmp.is_ge(width),Bool.or(Bool.not(own),Bool.not(Cmp.is_ge(pool)))),ys}) : U.View}:
  match own width pool:
    case _ LT{} _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} _: {==}
    case True{} EQ{} LT{}: {==}
    case True{} EQ{} EQ{}: {==}
    case True{} EQ{} GT{}: {==}
    case True{} GT{} LT{}: {==}
    case True{} GT{} EQ{}: {==}
    case True{} GT{} GT{}: {==}

def answered(+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
             +child: W.Code,+loop: W.Code,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
             key: {W.get(ls,1n) == W.Long{i} : W.Slot},shift: {W.get(ls,7n) == W.Small{k} : W.Slot}) ->
  {Bool.pick(U.View,Cmp.is_ge(Z.compare(S.cell(S.row_at(ys,i),11n),0n)),
     gate(child,loop,N.ready(R.owner(a,xs),i,ls),ys,m,W.Flag{own}),
     fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),False{},ys)) ==
   U.goal(R.owner(a,xs),i,k,X.Flagged{Q.link(own,S.row_at(ys,i)),ys}) : U.View}:
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +wide = Z.compare(S.cell(row,11n),0n)
  +pooled = Z.compare(S.cell(row,13n),0n)
  +want = U.goal(p,i,k,X.Flagged{Q.link(own,row),ys})
  %Equal.sym(U.View,gate(child,loop,N.ready(p,i,ls),ys,m,W.Flag{own}),
    Bool.pick(U.View,Bool.not(own),fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),True{},ys),
      fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),Cmp.is_lt(pooled),ys)),pool(a,xs,ys,ls,i,m,child,loop,own)) :
    {Bool.pick(U.View,Cmp.is_ge(wide),_,fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),False{},ys)) == want : U.View}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {refer(own,wide,pooled,_,W.get(ls,1n),W.get(ls,7n),ys) == want : U.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {refer(own,wide,pooled,p,_,W.get(ls,7n),ys) == want : U.View}
  %Equal.sym(W.Slot,W.get(ls,7n),W.Small{k},shift) : {refer(own,wide,pooled,p,W.Long{i},_,ys) == want : U.View}
  linked(own,wide,pooled,p,i,k,ys)

# Exactly one arm of the optimized kind tests is taken.
def choose(+b: Bool,+c: Bool,+p: W.Slot,+i: Nat,+k: Nat,+scan: U.View,+arr: U.View,+ref: U.View,
           +x: X.Reply,+r: X.Reply,+q: X.Reply,zero: {ref == U.goal(p,i,k,x) : U.View},
           one: {arr == U.goal(p,i,k,r) : U.View},two: {scan == U.goal(p,i,k,q) : U.View}) ->
  {Bool.pick(U.View,Bool.not(b),Bool.pick(U.View,Bool.not(c),scan,arr),ref) ==
   U.goal(p,i,k,Bool.pick(X.Reply,b,x,Bool.pick(X.Reply,c,r,q))) : U.View}:
  match b c:
    case True{} _: zero
    case False{} True{}: one
    case False{} False{}: two

def result(+sub: S.Schedule,+tail: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> X.Reply:
  Q.choose(own,xs,ys,S.row_at(ys,i),+zs => +k => Q.run(sub,own,S.Modulo{m},False{},xs,zs,D.At{k}),
    +t => +zs => +j => Q.run(S.Visit{sub,tail},own,S.Modulo{m},t,xs,zs,j))

def cases(+sub: S.Schedule,+tail: S.Schedule) -> W.Code:
  C.choice(C.code(sub),C.code(S.Visit{sub,tail}))

def execute(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(sub,a,own,xs,m),loops: U.Loops(S.Visit{sub,tail},a,own,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +mode: {W.get(ls,6n) == W.Flag{own} : W.Slot},+shift: {W.get(ls,7n) == W.Small{k} : W.Slot},
            inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(W.exec(N.source(cases(sub,tail)),R.start(ls,ys),m)) ==
   U.goal(R.owner(a,xs),i,k,result(sub,tail,own,xs,ys,i,m)) : U.View}:
  +p = R.owner(a,xs)
  +c = C.code(sub)
  +d = C.code(S.Visit{sub,tail})
  +all = cases(sub,tail)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +n = S.cell(row,0n)
  +wide = Z.compare(S.cell(row,11n),0n)
  +want = U.goal(p,i,k,result(sub,tail,own,xs,ys,i,m))
  +ask : W.Slot = W.Flag{own}
  U.use(W.exec(N.source(all),R.start(ls,ys),m),N.run(all,v,ys,m),want,
    N.prepare(a,xs,ys,ls,m,all,i,rec,key,inside),
    (%Equal.sym(U.View,U.look(N.run(all,v,ys,m)),raw(c,d,v,ys,row,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),W.get(ls,6n)),
        evaluate(a,xs,ys,ls,i,m,c,d)) : {_ == want : U.View}
      (%Equal.sym(W.Slot,W.get(ls,6n),ask,mode) :
          {raw(c,d,v,ys,row,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),_) == want : U.View}
        choose(Nat.is_eq(n,7n),Nat.is_eq(n,5n),p,i,k,
          V.out(W.exec(C.fields(d),R.start(v,ys),m)),V.out(array(c,d,v,ys,m)),
          Bool.pick(U.View,Cmp.is_ge(wide),gate(c,d,v,ys,m,ask),fixed(W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),False{},ys)),
          X.Flagged{Q.link(own,row),ys},Y.choice(sub,own,xs,ys,row,m),
          Q.run(S.Visit{sub,tail},own,S.Modulo{m},B.tupled(ys,i),xs,ys,K.first(xs,row)),
          answered(a,own,xs,ys,i,k,ls,m,c,d,rec,key,shift),
          element(sub,d,a,own,xs,ys,i,k,ls,m,ih,rec,key,mode,shift,length),
          V.execute(sub,tail,a,own,xs,ys,i,k,ls,m,loops,rec,key,mode,shift,length)))))
