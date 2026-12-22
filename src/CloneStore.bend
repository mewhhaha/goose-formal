import Base
import ./Bits.bend as B
import ./CloneCode.bend as C
import ./CloneProbe.bend as K
import ./CloneRule.bend as Q
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeStores.bend as T
import ./TwoBits.bend as U
import ./Wasm.bend as W

# Three concrete writer sites share a single masked update. The image
# branch returns true independently of local 6. Both other sites keep
# local 6 live across the write and copy it to the result afterwards.
def body(image: Bool) -> W.Code:
  match image:
    case True{}: A.block(5n,A.block(11n,C.main()))
    case False{}: A.block(49n,C.main())

def write(image: Bool) -> W.Code:
  A.after(4n,body(image))

def arm(image: Bool,b: Bool) -> W.Code:
  match image b:
    case True{} _: write(True{})
    case False{} True{}: A.after(3n,A.body(A.body(write(False{}))))
    case False{} False{}: A.after(1n,A.body(write(False{})))

def finish(image: Bool,b: Bool,f: W.Flow,m: Nat) -> W.Flow:
  match image b:
    case True{} _: W.leave(f)
    case False{} True{}: W.leave(W.leave(W.exec(arm(False{},False{}),W.leave(f),m)))
    case False{} False{}: W.leave(W.leave(f))

def sent(image: Bool,ls: W.Locals) -> W.Slot:
  Bool.pick(W.Slot,image,W.Flag{True{}},W.get(ls,6n))

def output(+image: Bool,f: W.Flow) -> K.Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(K.Read,b,output(image,x),output(image,y))
    case W.Run{ls,W.EmptyStack{},st}: K.FoundClone{sent(image,ls),st}
    case W.Trap{}: K.AbortClone{}
    case _: K.InvalidClone{}

def assign(+order: Cmp,r: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortClone{},Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,r,K.AbortClone{}),K.AbortClone{}))

def selected(+order: Cmp,miss: Bool,hit: K.Read,clear: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortClone{},
    Bool.pick(K.Read,ok,Bool.pick(K.Read,Bool.not(miss),assign(order,hit),
      Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,assign(order,clear),K.AbortClone{}),K.AbortClone{})),K.AbortClone{}))

def save(+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,v: W.Slot) -> K.Read:
  keep = B.truncate(32n,B.expand(W.negative32([127n,127n],15n),32n))
  low = B.intersect(B.digits(32n,M.bits(ys,i)),keep)
  hi = B.truncate(32n,B.expand([0n,0n,Bool.pick(Nat,b,32n,16n)],32n))
  bits = B.value(B.union(B.truncate(32n,low),hi))
  K.FoundClone{v,R.state(S.replaced(ys,i,25n,bits))}

def stage(+image: Bool,+b: Bool,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  finish(image,b,W.exec(arm(image,b),R.start(ls,ys),m),m)

def loaded(+image: Bool,+b: Bool,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,i: Nat,+m: Nat) -> W.Flow:
  finish(image,b,T.get(A.after(3n,arm(image,b)),W.SetAt{4n,p,ls},ys,W.Long{i},m),m)

def execute(+image: Bool,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {output(image,loaded(image,b,ls,ys,R.owner(a,xs),i,m)) ==
   selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(ys,i,Bool.or(image,b),sent(image,ls)),save(M.reset(ys,i,B.low(32n,i)),i,Bool.or(image,b),sent(image,ls))) : K.Read}:
  match image b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def mix(+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {save(ys,i,b,v) == K.FoundClone{v,R.state(S.replaced(ys,i,25n,
    B.value(U.mix(32n,M.bits(ys,i),U.place(32n,18n,3n),U.place(32n,18n,X.code(b))))))} : K.Read}:
  match b:
    case True{}: {==}
    case False{}: {==}

def insert(+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {save(ys,i,b,v) == K.FoundClone{v,R.state(I.replace(ys,i,18n,X.code(b)))} : K.Read}:
  %U.insert(32n,18n,M.bits(ys,i),X.code(b)) :
    {save(ys,i,b,v) == K.FoundClone{v,R.state(S.replaced(ys,i,25n,B.value(_)))} : K.Read}
  mix(b,ys,i,v)

def put(+b: Bool,+miss: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {selected(LT{},miss,save(ys,i,b,v),save(zs,i,b,v)) ==
    K.FoundClone{v,R.state(I.replace(Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys),i,18n,X.code(b)))} : K.Read}:
  match miss:
    case True{}: insert(b,zs,i,v)
    case False{}: insert(b,ys,i,v)

def load(+image: Bool,+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {stage(image,b,ls,ys,m) == loaded(image,b,ls,ys,R.owner(a,xs),i,m) : W.Flow}:
  match image b:
    case True{} +v:
      +p = R.owner(a,xs)
      +goal = loaded(True{},v,ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(True{},v,T.get(A.after(1n,arm(True{},v)),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(True{},v,T.get(A.after(3n,arm(True{},v)),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}
    case False{} True{}:
      +p = R.owner(a,xs)
      +goal = loaded(False{},True{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(False{},True{},T.get(A.after(1n,arm(False{},True{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(False{},True{},T.get(A.after(3n,arm(False{},True{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}
    case False{} False{}:
      +p = R.owner(a,xs)
      +goal = loaded(False{},False{},ls,ys,p,i,m)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {finish(False{},False{},T.get(A.after(1n,arm(False{},False{})),ls,ys,_,m),m) == goal : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {finish(False{},False{},T.get(A.after(3n,arm(False{},False{})),W.SetAt{4n,p,ls},ys,_,m),m) == goal : W.Flow}
      {==}

def choose(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> W.Flow:
  +f = T.get(A.after(1n,A.body(A.body(write(False{})))),ls,ys,v,m)
  W.leave(W.leave(W.exec(arm(False{},False{}),W.leave(f),m)))

def bit(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {output(False{},choose(ls,ys,m,W.Flag{b})) == output(False{},stage(False{},b,ls,ys,m)) : K.Read}:
  match b:
    case True{}: {==}
    case False{}: {==}

def Selected(image: Bool,b: Bool,ls: W.Locals) -> Type:
  match image:
    case True{}: Unit
    case False{}: {W.get(ls,6n) == W.Flag{b} : W.Slot}

def by_flag(+image: Bool,+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,flag: Selected(image,b,ls)) ->
  {output(image,W.leave(W.exec(write(image),R.start(ls,ys),m))) == output(image,stage(image,b,ls,ys,m)) : K.Read}:
  match image:
    case True{}: {==}
    case False{}:
      +goal = stage(False{},b,ls,ys,m)
      +f = T.get(A.after(1n,A.body(A.body(write(False{})))),ls,ys,W.get(ls,6n),m)
      +g = W.leave(W.exec(arm(False{},False{}),W.leave(f),m))
      %Equal.sym(W.Flow,W.exec(W.End{},g,m),g,F.end_in(g,m,W.scratch())) :
        {output(False{},W.leave(_)) == output(False{},goal) : K.Read}
      %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},flag) :
        {output(False{},choose(ls,ys,m,_)) == output(False{},goal) : K.Read}
      bit(b,ls,ys,m)

def goal(r: X.Reply) -> K.Read:
  match r:
    case X.Failed{}: K.AbortClone{}
    case X.Flagged{b,ys}: K.FoundClone{W.Flag{b},R.state(ys)}

def branch(+order: Cmp,+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(ys,i,b,W.Flag{b}),save(M.reset(ys,i,B.low(32n,i)),i,b,W.Flag{b})) ==
    goal(Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,Q.changed(ys,i,b)},X.Failed{})) : K.Read}:
  match order:
    case LT{}: put(b,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),ys,M.reset(ys,i,B.low(32n,i)),i,W.Flag{b})
    case EQ{}: {==}
    case GT{}: {==}

def sent_flag(+image: Bool,+b: Bool,+ls: W.Locals,ok: Selected(image,b,ls)) ->
  {sent(image,ls) == W.Flag{Bool.or(image,b)} : W.Slot}:
  match image:
    case True{}: {==}
    case False{}: ok

def stored(+image: Bool,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           flag: Selected(image,b,ls),result: {sent(image,ls) == W.Flag{Bool.or(image,b)} : W.Slot},
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {output(image,W.leave(W.exec(write(image),R.start(ls,ys),m))) ==
    goal(Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),
      X.Flagged{Bool.or(image,b),Q.changed(ys,i,Bool.or(image,b))},X.Failed{})) : K.Read}:
  +p = R.owner(a,xs)
  +v = Bool.or(image,b)
  +zs = M.reset(ys,i,B.low(32n,i))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +out = goal(Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{v,Q.changed(ys,i,v)},X.Failed{}))
  +f = W.leave(W.exec(write(image),R.start(ls,ys),m))
  +g = stage(image,b,ls,ys,m)
  +h = loaded(image,b,ls,ys,p,i,m)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +val = sent(image,ls)
  %Equal.sym(K.Read,output(image,f),output(image,g),by_flag(image,b,ls,ys,m,flag)) : {_ == out : K.Read}
  %Equal.sym(W.Flow,g,h,load(image,b,ls,ys,a,xs,i,m,rec,key)) : {output(image,_) == out : K.Read}
  %Equal.sym(K.Read,output(image,h),selected(order,miss,save(ys,i,v,val),save(zs,i,v,val)),
    execute(image,b,a,xs,ys,i,ls,m)) : {_ == out : K.Read}
  %Equal.sym(W.Slot,val,W.Flag{v},result) : {selected(order,miss,save(ys,i,v,_),save(zs,i,v,_)) == out : K.Read}
  %count : {selected(Nat.cmp(i,_),miss,save(ys,i,v,W.Flag{v}),save(zs,i,v,W.Flag{v})) == out : K.Read}
  branch(Nat.cmp(i,S.rows(ys)),v,ys,i)
