import Base
import ./CallPath.bend as P
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./CloneCode.bend as C
import ./CloneArrayOwner.bend as O
import ./CloneAttempt.bend as B
import ./CloneDepth.bend as L
import ./CloneLoop.bend as U
import ./CloneProbe.bend as K
import ./CloneRule.bend as Q
import ./ImageTypeRule.bend as X
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./SizeLoad.bend as Y
import ./SizeExit.bend as E
import ./SelectedFlow.bend as F

def row(p: W.Slot,i: Nat) -> W.Slot:
  Y.addr(Y.table(Y.header(p)),i)

def block(child: W.Code) -> W.Code:
  A.block(11n,C.array(child))

def tail(child: W.Code) -> W.Code:
  A.after(1n,block(child))

def ask(child: W.Code) -> W.Code:
  A.take(15n,tail(child),W.End{})

def value(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),1n)

# The owner stays beneath the element key on the operand stack. The
# address was prepared before the inline test and remains live on miss.
def load(+c: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+ls: W.Locals,+m: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot}) ->
  {F.path(W.exec(ask(c),R.start(ls,ys),m)) ==
   F.path(B.invoke(c,R.owner(a,xs),value(ys,i),W.get(ls,2n),ls,ys,m)) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = F.path(B.invoke(c,p,value(ys,i),W.get(ls,2n),ls,ys,m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {F.path(W.exec(A.after(1n,ask(c)),W.push(_,ls,W.EmptyStack{},R.state(ys)),m)) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,4n),row(p,i),addr) :
    {F.path(W.exec(A.after(2n,ask(c)),W.push(_,ls,W.Push{p,W.EmptyStack{}},R.state(ys)),m)) == goal : W.Flow}
  {==}

def result(s: S.Schedule,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat,m: Nat) -> X.Reply:
  Q.run(s,S.Modulo{m},1n,xs,ys,H.At{value(ys,i)},L.next(d))

def child(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,ih: U.Query(s,a,xs,m),
          +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},depth: {W.get(ls,2n) == W.Long{d} : W.Slot},
          addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {F.path(W.exec(ask(U.code(s,1n,a,xs)),R.start(ls,ys),m)) ==
    R.bind(U.end(result(s,xs,ys,i,d,m)),ls) : W.Flow}:
  +c = U.code(s,1n,a,xs)
  +p = R.owner(a,xs)
  +key = value(ys,i)
  +out = R.bind(U.end(result(s,xs,ys,i,d,m)),ls)
  %Equal.sym(W.Flow,F.path(W.exec(ask(c),R.start(ls,ys),m)),
    F.path(B.invoke(c,p,key,W.get(ls,2n),ls,ys,m)),load(c,a,xs,ys,i,ls,m,rec,addr)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{d},depth) :
    {F.path(B.invoke(c,p,key,_,ls,ys,m)) == out : W.Flow}
  B.start(s,a,xs,ys,key,d,ls,m,ih,rec,length)

def received(+c: W.Code,+p: W.Slot,+i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,+r: X.Reply,
             rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             depth: {W.get(ls,2n) == W.Long{d} : W.Slot}) ->
  {U.look(W.leave(W.exec(A.after(15n,tail(c)),R.bind(U.end(r),ls),m))) == U.goal(p,i,d,r) : U.View}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+ys}:
      +st = R.state(ys)
      +v : W.Slot = W.Flag{b}
      +out = U.live(W.SetAt{6n,v,ls},st)
      %rec : {out == U.LiveLoop{_,W.Long{i},W.Long{d},v,st} : U.View}
      %key : {out == U.LiveLoop{W.get(ls,0n),_,W.Long{d},v,st} : U.View}
      %depth : {out == U.LiveLoop{W.get(ls,0n),W.get(ls,1n),_,v,st} : U.View}
      {==}

def recurse(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,ih: U.Query(s,a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +depth: {W.get(ls,2n) == W.Long{d} : W.Slot},addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(W.leave(W.exec(tail(U.code(s,1n,a,xs)),R.start(ls,ys),m))) ==
   U.goal(R.owner(a,xs),i,d,result(s,xs,ys,i,d,m)) : U.View}:
  +p = R.owner(a,xs)
  +c = U.code(s,1n,a,xs)
  +r = result(s,xs,ys,i,d,m)
  +f = R.start(ls,ys)
  +g = R.bind(U.end(r),ls)
  +t = A.after(15n,tail(c))
  +x = W.exec(tail(c),f,m)
  +y = W.exec(t,g,m)
  U.use(W.leave(x),W.leave(y),U.goal(p,i,d,r),
    E.step(x,y,B.bind(ask(c),t,f,g,m,{==},child(s,a,xs,ys,i,d,m,ls,ih,rec,depth,addr,length))),
    received(c,p,i,d,m,ls,r,rec,key,depth))

def after(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+m: Nat) -> X.Reply:
  Q.array(S.Modulo{m},ys,S.row_at(ys,i),d,+ts => +j => +e => Q.run(s,S.Modulo{m},1n,xs,ts,H.At{j},e))

def branch(+owner: Bool,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,+f: W.Flow,ih: U.Query(s,a,xs,m),
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           depth: {W.get(ls,2n) == W.Long{d} : W.Slot},addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           ok: O.Holds(Bool.pick(O.View,owner,O.yes(ls,R.state(ys)),O.no(ls,R.state(ys))),f)) ->
  {U.look(W.leave(W.exec(tail(U.code(s,1n,a,xs)),f,m))) ==
   U.goal(R.owner(a,xs),i,d,Bool.pick(X.Reply,owner,X.Flagged{True{},ys},result(s,xs,ys,i,d,m))) : U.View}:
  match owner:
    case True{}:
      (same,r,k,t,v) = ok
      +p = R.owner(a,xs)
      +z = K.frame(f)
      +st = R.state(ys)
      +c = tail(U.code(s,1n,a,xs))
      +yes = U.goal(p,i,d,X.Flagged{True{},ys})
      %Equal.sym(W.Flow,f,W.Jump{0n,z,st},same) : {U.look(W.leave(W.exec(c,_,m))) == yes : U.View}
      %J.jump(c,m,0n,z,st) : {U.look(W.leave(_)) == yes : U.View}
      %Equal.trans(W.Slot,W.get(z,0n),W.get(ls,0n),p,r,rec) :
        {U.live(z,st) == U.LiveLoop{_,W.Long{i},W.Long{d},W.Flag{True{}},st} : U.View}
      %Equal.trans(W.Slot,W.get(z,1n),W.get(ls,1n),W.Long{i},k,key) :
        {U.live(z,st) == U.LiveLoop{W.get(z,0n),_,W.Long{d},W.Flag{True{}},st} : U.View}
      %Equal.trans(W.Slot,W.get(z,2n),W.get(ls,2n),W.Long{d},t,depth) :
        {U.live(z,st) == U.LiveLoop{W.get(z,0n),W.get(z,1n),_,W.Flag{True{}},st} : U.View}
      %v : {U.live(z,st) == U.LiveLoop{W.get(z,0n),W.get(z,1n),W.get(z,2n),_,st} : U.View}
      {==}
    case False{}:
      (same,r,k,t,ptr) = ok
      +p = R.owner(a,xs)
      +z = K.frame(f)
      +c = tail(U.code(s,1n,a,xs))
      +out = U.goal(p,i,d,result(s,xs,ys,i,d,m))
      %Equal.sym(W.Flow,f,R.start(z,ys),same) : {U.look(W.leave(W.exec(c,_,m))) == out : U.View}
      recurse(s,a,xs,ys,i,d,m,z,ih,Equal.trans(W.Slot,W.get(z,0n),W.get(ls,0n),p,r,rec),
        Equal.trans(W.Slot,W.get(z,1n),W.get(ls,1n),W.Long{i},k,key),
        Equal.trans(W.Slot,W.get(z,2n),W.get(ls,2n),W.Long{d},t,depth),
        Equal.trans(W.Slot,W.get(z,4n),W.get(ls,4n),row(p,i),ptr,addr),length)

def execute(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,ih: U.Query(s,a,xs,m),
            +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            depth: {W.get(ls,2n) == W.Long{d} : W.Slot},addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot},
            inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
            valid: {X.outside(i,ys) == False{} : Bool}) ->
  {U.look(W.leave(W.exec(block(U.code(s,1n,a,xs)),R.start(ls,ys),m))) ==
   U.goal(R.owner(a,xs),i,d,after(s,xs,ys,i,d,m)) : U.View}:
  +c = tail(U.code(s,1n,a,xs))
  +f = O.run(ls,ys,m)
  +g = F.path(f)
  +b = Q.owner(S.cell(S.row_at(ys,i),9n))
  +v = Bool.pick(O.View,b,O.yes(ls,R.state(ys)),O.no(ls,R.state(ys)))
  +lhs = W.exec(c,f,m)
  +rhs = W.exec(c,g,m)
  +out = U.goal(R.owner(a,xs),i,d,after(s,xs,ys,i,d,m))
  U.use(W.leave(lhs),W.leave(rhs),out,E.step(lhs,rhs,F.through(c,f,m)),
    branch(b,s,a,xs,ys,i,d,m,ls,g,ih,rec,key,depth,addr,length,
      O.evidence(f,v,O.check(a,xs,ys,m,ls,i,rec,key,inside,length,array,valid))))

# The branch out of the array arm skips the aggregate alternatives.
# Its two surrounding label exits retain the complete receiver.
def leave(rest: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.leave(W.exec(rest,W.leave(W.exec(W.Step{W.Br{1n},W.End{}},f,m)),m))

def labels(+rest: W.Code,+f: W.Flow,+m: Nat,+p: W.Slot,+i: Nat,+d: Nat,+r: X.Reply,
           ok: U.Holds(U.goal(p,i,d,r),f)) ->
  {U.look(leave(rest,f,m)) == U.look(f) : U.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {U.look(leave(rest,_,m)) == U.look(_) : U.View}
      %J.stop(rest,m) : {U.look(W.leave(_)) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{b,+ys}:
      (same,rec,key,depth,flag) = ok
      +ls = U.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {U.look(leave(rest,_,m)) == U.look(_) : U.View}
      %J.jump(rest,m,0n,ls,R.state(ys)) : {U.look(W.leave(_)) == U.live(ls,R.state(ys)) : U.View}
      {==}

def wrap(+rest: W.Code,+f: W.Flow,+m: Nat,+p: W.Slot,+i: Nat,+d: Nat,+r: X.Reply,
         +ok: {U.look(f) == U.goal(p,i,d,r) : U.View}) ->
  {U.look(leave(rest,f,m)) == U.goal(p,i,d,r) : U.View}:
  +out = U.goal(p,i,d,r)
  +g = F.path(f)
  +br : W.Code = W.Step{W.Br{1n},W.End{}}
  +x = W.exec(br,f,m)
  +y = W.exec(br,g,m)
  +a = W.exec(rest,W.leave(x),m)
  +b = W.exec(rest,W.leave(y),m)
  U.use(W.leave(a),W.leave(b),out,E.step(a,b,P.block(rest,x,y,m,F.through(br,f,m))),
    Equal.trans(U.View,U.look(W.leave(b)),U.look(g),out,labels(rest,g,m,p,i,d,r,U.evidence(f,out,ok)),
      %U.path(f) : {_ == out : U.View}
      ok))

def surround(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,ih: U.Query(s,a,xs,m),
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             depth: {W.get(ls,2n) == W.Long{d} : W.Slot},addr: {W.get(ls,4n) == row(R.owner(a,xs),i) : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
             array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
             valid: {X.outside(i,ys) == False{} : Bool},+rest: W.Code) ->
  {U.look(W.leave(W.exec(rest,W.leave(W.exec(W.Block{block(U.code(s,1n,a,xs)),W.Step{W.Br{1n},W.End{}}},
    R.start(ls,ys),m)),m))) == U.goal(R.owner(a,xs),i,d,after(s,xs,ys,i,d,m)) : U.View}:
  +f = W.leave(W.exec(block(U.code(s,1n,a,xs)),R.start(ls,ys),m))
  wrap(rest,f,m,R.owner(a,xs),i,d,after(s,xs,ys,i,d,m),
    execute(s,a,xs,ys,i,d,m,ls,ih,rec,key,depth,addr,inside,length,array,valid))
