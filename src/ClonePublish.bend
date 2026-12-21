import Base
import ./CloneCode.bend as C
import ./CloneProbe.bend as K
import ./CloneRule.bend as Q
import ./CloneStore.bend as D
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeStores.bend as T
import ./Wasm.bend as W

def goal(r: X.Reply) -> K.Read:
  D.goal(r)

# Both root checks compare the incoming i64 depth to zero. In the
# nonzero case they bypass all tag preparation and both memo stores.
def attempt(+image: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.leave(W.exec(D.body(image),R.start(ls,ys),m))

def guarded(+image: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+d: Nat,+m: Nat,
            depth: {W.get(ls,2n) == W.Long{d} : W.Slot}) ->
  {D.output(image,attempt(image,ls,ys,m)) ==
    Bool.pick(K.Read,Nat.is_ne(d,0n),K.FoundClone{D.sent(image,ls),R.state(ys)},
      D.output(image,W.leave(W.exec(D.write(image),R.start(ls,ys),m)))) : K.Read}:
  match image:
    case True{}:
      +out = D.output(True{},W.leave(W.exec(D.write(True{}),R.start(ls,ys),m)))
      %Equal.sym(W.Slot,W.get(ls,2n),W.Long{d},depth) :
        {D.output(True{},W.leave(T.get(A.after(1n,D.body(True{})),ls,ys,_,m))) ==
         Bool.pick(K.Read,Nat.is_ne(d,0n),K.FoundClone{W.Flag{True{}},R.state(ys)},out) : K.Read}
      {==}
    case False{}:
      +out = D.output(False{},W.leave(W.exec(D.write(False{}),R.start(ls,ys),m)))
      %Equal.sym(W.Slot,W.get(ls,2n),W.Long{d},depth) :
        {D.output(False{},W.leave(T.get(A.after(1n,D.body(False{})),ls,ys,_,m))) ==
         Bool.pick(K.Read,Nat.is_ne(d,0n),K.FoundClone{W.get(ls,6n),R.state(ys)},out) : K.Read}
      {==}

def select(+cmp: Cmp,+b: Bool,+ys: List<&2,List<&2,Nat>>,+r: X.Reply) ->
  {Bool.pick(K.Read,Bool.not(Cmp.is_eq(cmp)),K.FoundClone{W.Flag{b},R.state(ys)},goal(r)) ==
    goal(Bool.pick(X.Reply,Cmp.is_eq(cmp),r,X.Flagged{b,ys})) : K.Read}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def commit(+image: Bool,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           depth: {W.get(ls,2n) == W.Long{d} : W.Slot},flag: D.Selected(image,b,ls),
           +result: {D.sent(image,ls) == W.Flag{Bool.or(image,b)} : W.Slot},
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {D.output(image,attempt(image,ls,ys,m)) == goal(Q.commit(i,d,X.Flagged{Bool.or(image,b),ys})) : K.Read}:
  +v = Bool.or(image,b)
  +ok = D.output(image,W.leave(W.exec(D.write(image),R.start(ls,ys),m)))
  +r = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{v,Q.changed(ys,i,v)},X.Failed{})
  +out = goal(Q.commit(i,d,X.Flagged{v,ys}))
  +skip = Nat.is_ne(d,0n)
  +old : K.Read = K.FoundClone{D.sent(image,ls),R.state(ys)}
  %Equal.sym(K.Read,D.output(image,attempt(image,ls,ys,m)),Bool.pick(K.Read,skip,old,ok),
    guarded(image,ls,ys,d,m,depth)) : {_ == out : K.Read}
  %Equal.sym(K.Read,ok,goal(r),D.stored(image,b,a,xs,ys,i,ls,m,rec,key,flag,result,count)) :
    {Bool.pick(K.Read,skip,old,_) == out : K.Read}
  %Equal.sym(W.Slot,D.sent(image,ls),W.Flag{v},result) :
    {Bool.pick(K.Read,skip,K.FoundClone{_,R.state(ys)},goal(r)) == out : K.Read}
  select(Nat.cmp(d,0n),v,ys,r)

def returned(image: Bool,f: W.Flow,m: Nat) -> W.Flow:
  match image:
    case True{}: W.leave(W.exec(A.after(6n,A.block(11n,C.main())),f,m))
    case False{}: W.exec(A.after(50n,C.main()),f,m)

def Returns(v: K.Read,out: K.Read) -> Type:
  match v:
    case K.FoundClone{v,st}: @+b: Bool -> @same: {v == W.Flag{b} : W.Slot} -> {out == K.FoundClone{W.Flag{b},st} : K.Read}
    case K.AbortClone{}: {out == K.AbortClone{} : K.Read}
    case _: Unit

def slot(+v: W.Slot,ls: W.Locals,+st: W.State,m: Nat) ->
  Returns(K.FoundClone{v,st},K.read(W.exec(A.after(51n,C.main()),W.push(v,ls,W.EmptyStack{},st),m))):
  +b => same =>
    %Equal.sym(W.Slot,v,W.Flag{b},same) :
      {K.read(W.exec(A.after(51n,C.main()),W.push(_,ls,W.EmptyStack{},st),m)) == K.FoundClone{W.Flag{b},st} : K.Read}
    {==}

def correct(+image: Bool,+f: W.Flow,+m: Nat) ->
  Returns(D.output(image,f),K.read(returned(image,f,m))):
  match image f:
    case True{} W.Fork{True{},x,y}: correct(True{},x,m)
    case True{} W.Fork{False{},x,y}: correct(True{},y,m)
    case False{} W.Fork{True{},x,y}: correct(False{},x,m)
    case False{} W.Fork{False{},x,y}: correct(False{},y,m)
    case True{} W.Run{ls,W.EmptyStack{},st}: +b => same => %same : {K.FoundClone{W.Flag{True{}},st} == K.FoundClone{_,st} : K.Read} {==}
    case False{} W.Run{+ls,W.EmptyStack{},st}: slot(W.get(ls,6n),ls,st,m)
    case True{} W.Trap{}: {==}
    case False{} W.Trap{}: {==}
    case _ W.Run{_,W.Push{_,_},_}: Unit{}
    case _ W.Jump{_,_,_}: Unit{}
    case _ W.Exited{_,_}: Unit{}

def complete(+image: Bool,+f: W.Flow,+m: Nat,+r: X.Reply,
             ok: {D.output(image,f) == goal(r) : K.Read}) ->
  {K.read(returned(image,f,m)) == goal(r) : K.Read}:
  match r:
    case X.Failed{}:
      %ok : Returns(_,K.read(returned(image,f,m)))
      correct(image,f,m)
    case X.Flagged{+b,+ys}:
      +v = goal(X.Flagged{b,ys})
      +out = K.read(returned(image,f,m))
      proof : Returns(v,out) = (%ok : Returns(_,out) correct(image,f,m))
      proof(b,{==})

def image(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          depth: {W.get(ls,2n) == W.Long{d} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.leave(W.exec(A.after(5n,A.block(11n,C.main())),R.start(ls,ys),m))) ==
    goal(Q.commit(i,d,X.Flagged{True{},ys})) : K.Read}:
  complete(True{},attempt(True{},ls,ys,m),m,Q.commit(i,d,X.Flagged{True{},ys}),
    commit(True{},True{},a,xs,ys,i,d,ls,m,rec,key,depth,Unit{},{==},count))

def regular(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,+b: Bool,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            depth: {W.get(ls,2n) == W.Long{d} : W.Slot},+flag: {W.get(ls,6n) == W.Flag{b} : W.Slot},
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.exec(A.after(49n,C.main()),R.start(ls,ys),m)) == goal(Q.commit(i,d,X.Flagged{b,ys})) : K.Read}:
  complete(False{},attempt(False{},ls,ys,m),m,Q.commit(i,d,X.Flagged{b,ys}),
    commit(False{},b,a,xs,ys,i,d,ls,m,rec,key,depth,flag,flag,count))
