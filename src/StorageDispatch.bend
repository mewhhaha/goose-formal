import Base
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./StorageArray.bend as Y
import ./StorageCode.bend as C
import ./StorageEnter.bend as N
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageSlot.bend as L
import ./StorageStart.bend as V
import ./Wasm.bend as W

# The array arm jumps over the field scan before the last three labels.
def array(+child: W.Code,+loop: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  skip : W.Code = W.Block{C.rest(loop),W.End{}}
  W.exec(skip,W.leave(W.exec(Y.arm(child),R.start(ls,ys),m)),m)

def shown(f: W.Flow) -> U.View:
  U.look(W.leave(W.leave(W.leave(f))))

def fixed(+p: W.Slot,+key: W.Slot,+b: Bool,+ys: List<&2,List<&2,Nat>>) -> U.View:
  U.LiveLoop{p,key,W.Flag{b},R.state(ys)}

def raw(+child: W.Code,+loop: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+m: Nat,+p: W.Slot,+key: W.Slot) -> U.View:
  +k = S.cell(row,0n)
  Bool.pick(U.View,Nat.is_ne(k,3n),
    Bool.pick(U.View,Nat.is_ne(k,7n),
      Bool.pick(U.View,Nat.is_ne(k,5n),V.out(W.exec(C.rest(loop),R.start(ls,ys),m)),shown(array(child,loop,ls,ys,m))),
      fixed(p,key,Nat.is_ne(S.cell(row,11n),0n),ys)),
    fixed(p,key,Nat.is_eq(S.cell(row,10n),0n),ys))

def evaluate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
             +child: W.Code,+loop: W.Code) ->
  {U.look(N.run(C.cases(child,loop),N.ready(R.owner(a,xs),i,ls),ys,m)) ==
   raw(child,loop,N.ready(R.owner(a,xs),i,ls),ys,S.row_at(ys,i),m,W.get(ls,0n),W.get(ls,1n)) : U.View}:
  {==}

def landed(+skip: W.Code,+ls: W.Locals,+m: Nat,+p: W.Slot,+i: Nat,+r: X.Reply,
           rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {shown(W.exec(skip,W.leave(Y.response(ls,r)),m)) == U.goal(p,i,r) : U.View}:
  match r:
    case X.Failed{}:
      %J.stop(skip,m) : {shown(_) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{+b,+ys}:
      +v : W.Locals = W.SetAt{5n,W.Flag{b},ls}
      %J.jump(skip,m,0n,v,R.state(ys)) : {shown(_) == U.goal(p,i,X.Flagged{b,ys}) : U.View}
      U.exit(v,p,i,ys,b,rec,key,{==})

def element(+s: S.Schedule,+loop: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {shown(array(C.code(s),loop,N.ready(R.owner(a,xs),i,ls),ys,m)) ==
   U.goal(R.owner(a,xs),i,Y.choice(s,xs,ys,S.row_at(ys,i),m)) : U.View}:
  +p = R.owner(a,xs)
  +v = N.ready(p,i,ls)
  +skip : W.Code = W.Block{C.rest(loop),W.End{}}
  +r = Y.choice(s,xs,ys,S.row_at(ys,i),m)
  +g = Y.response(v,r)
  +f = W.exec(Y.arm(C.code(s)),R.start(v,ys),m)
  +x = W.exec(skip,W.leave(f),m)
  +y = W.exec(skip,W.leave(g),m)
  +z = W.exec(skip,F.path(W.leave(g)),m)
  U.use(W.leave(W.leave(W.leave(x))),W.leave(W.leave(W.leave(y))),U.goal(p,i,r),
    L.leave(W.leave(W.leave(x)),W.leave(W.leave(y)),L.leave(W.leave(x),W.leave(y),L.leave(x,y,
      Equal.trans(W.Flow,F.path(x),F.path(z),F.path(y),
        F.exec(skip,W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,Y.execute(s,a,xs,ys,i,ls,m,ih,rec,length))),
        Equal.sym(W.Flow,F.path(y),F.path(z),F.through(skip,W.leave(g),m)))))),
    landed(skip,v,m,p,i,r,rec,key))

# Exactly one arm of the optimized kind tests is taken.
def choose(+a: Bool,+b: Bool,+c: Bool,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+x: Bool,+y: Bool,
           +arr: U.View,+scan: U.View,+r: X.Reply,+q: X.Reply,
           one: {arr == U.goal(p,i,r) : U.View},two: {scan == U.goal(p,i,q) : U.View}) ->
  {Bool.pick(U.View,Bool.not(a),Bool.pick(U.View,Bool.not(b),Bool.pick(U.View,Bool.not(c),scan,arr),
     fixed(p,W.Long{i},x,ys)),fixed(p,W.Long{i},y,ys)) ==
   U.goal(p,i,Bool.pick(X.Reply,a,X.Flagged{y,ys},Bool.pick(X.Reply,b,X.Flagged{x,ys},Bool.pick(X.Reply,c,r,q)))) : U.View}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: one
    case False{} False{} False{}: two

def result(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> X.Reply:
  Q.choose(xs,ys,S.row_at(ys,i),+zs => +k => Q.run(sub,S.Modulo{m},xs,zs,D.At{k}),
    +zs => +j => Q.run(S.Visit{sub,tail},S.Modulo{m},xs,zs,j))

def cases(+sub: S.Schedule,+tail: S.Schedule) -> W.Code:
  C.cases(C.code(sub),C.code(S.Visit{sub,tail}))

def execute(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(sub,a,xs,m),loops: U.Loops(S.Visit{sub,tail},a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(W.exec(N.source(cases(sub,tail)),R.start(ls,ys),m)) ==
   U.goal(R.owner(a,xs),i,result(sub,tail,xs,ys,i,m)) : U.View}:
  +p = R.owner(a,xs)
  +c = C.code(sub)
  +d = C.code(S.Visit{sub,tail})
  +all = cases(sub,tail)
  +v = N.ready(p,i,ls)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +want = U.goal(p,i,result(sub,tail,xs,ys,i,m))
  U.use(W.exec(N.source(all),R.start(ls,ys),m),N.run(all,v,ys,m),want,
    N.prepare(a,xs,ys,ls,m,all,i,rec,key,inside),
    (%Equal.sym(U.View,U.look(N.run(all,v,ys,m)),raw(c,d,v,ys,row,m,W.get(ls,0n),W.get(ls,1n)),
        evaluate(a,xs,ys,ls,i,m,c,d)) : {_ == want : U.View}
      (%Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {raw(c,d,v,ys,row,m,_,W.get(ls,1n)) == want : U.View}
        (%Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {raw(c,d,v,ys,row,m,p,_) == want : U.View}
          choose(Nat.is_eq(k,3n),Nat.is_eq(k,7n),Nat.is_eq(k,5n),p,i,ys,
            Nat.is_ne(S.cell(row,11n),0n),Nat.is_eq(S.cell(row,10n),0n),
            shown(array(c,d,v,ys,m)),V.out(W.exec(C.rest(d),R.start(v,ys),m)),
            Y.choice(sub,xs,ys,row,m),
            Bool.pick(X.Reply,Q.variable(k,S.cell(row,5n)),X.Flagged{False{},ys},
              V.scan(S.Visit{sub,tail},m,xs,ys,Q.first(xs,row))),
            element(sub,d,a,xs,ys,i,ls,m,ih,rec,key,length),
            V.execute(sub,tail,a,xs,ys,i,ls,m,loops,rec,key,length))))))
