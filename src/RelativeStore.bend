import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RelativeCode.bend as C
import ./RelativeProbe.bend as K
import ./RelativeRule.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TwoBits.bend as U
import ./Wasm.bend as W

# The final write copies the record, id and shift to fresh locals. It
# picks code 2 or 1, checks the tag and then updates the selected pair.
def code() -> W.Code:
  A.after(54n,C.main())

def update() -> W.Code:
  A.block(10n,code())

def saved(+k: Nat,+b: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Flag{b},W.SetAt{6n,W.Small{k},W.SetAt{14n,W.Long{i},W.SetAt{4n,p,ls}}}}

def run(+k: Nat,+b: Bool,p: W.Slot,i: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.leave(W.exec(update(),R.start(saved(k,b,p,i,ls),ys),m))

# The answer stays in local 8 until the write is complete.
def output(f: W.Flow) -> K.Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(K.Read,b,output(x),output(y))
    case W.Run{ls,W.EmptyStack{},st}: K.FoundLink{W.get(ls,8n),st}
    case W.Trap{}: K.AbortLink{}
    case _: K.InvalidLink{}

def assign(+order: Cmp,r: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortLink{},Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,r,K.AbortLink{}),K.AbortLink{}))

def selected(+order: Cmp,miss: Bool,hit: K.Read,clear: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortLink{},
    Bool.pick(K.Read,ok,Bool.pick(K.Read,Bool.not(miss),assign(order,hit),
      Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,assign(order,clear),K.AbortLink{}),K.AbortLink{})),K.AbortLink{}))

# The word is written as the machine computes it. The shift count stays
# a parameter, so no later step expands the masks for a fixed count.
def word(+k: Nat,old: Nat,v: Nat) -> Nat:
  mask = B.xor(B.digits(32n,B.low(32n,B.shift(B.low(5n,k),3n))),B.expand([127n,127n,127n,127n,15n],32n))
  keep = B.intersect(B.digits(32n,old),B.truncate(32n,mask))
  B.value(B.union(B.truncate(32n,keep),B.digits(32n,B.low(32n,B.shift(B.low(5n,k),v)))))

def save(+k: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,v: W.Slot) -> K.Read:
  K.FoundLink{v,R.state(S.replaced(ys,i,25n,word(k,M.bits(ys,i),X.code(b))))}

def execute(+k: Nat,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {output(run(k,b,R.owner(a,xs),i,ls,ys,m)) ==
   selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(k,ys,i,b,W.get(ls,8n)),save(k,M.reset(ys,i,B.low(32n,i)),i,b,W.get(ls,8n))) : K.Read}:
  match b:
    case True{}: {==}
    case False{}: {==}

def full() -> {B.expand([127n,127n,127n,127n,15n],32n) == B.ones(32n) : List<&2,Bool>}:
  {==}

def raw(+k: Nat,+old: Nat,+v: Nat,+bits: List<&2,Bool>) -> Nat:
  keep = B.truncate(32n,B.xor(B.digits(32n,B.low(32n,B.shift(k,3n))),bits))
  B.value(B.union(B.truncate(32n,B.intersect(B.digits(32n,old),keep)),B.digits(32n,B.low(32n,B.shift(k,v)))))

def patched(+k: Nat,+old: Nat,+v: Nat) ->
  {raw(k,old,v,B.expand([127n,127n,127n,127n,15n],32n)) == B.value(U.patch(32n,k,old,v)) : Nat}:
  %Equal.sym(List<&2,Bool>,B.expand([127n,127n,127n,127n,15n],32n),B.ones(32n),full()) :
    {raw(k,old,v,_) == B.value(U.patch(32n,k,old,v)) : Nat}
  %U.faithful(32n,k,old,v) : {raw(k,old,v,B.ones(32n)) == B.value(_) : Nat}
  {==}

def insert(+own: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+v: W.Slot) ->
  {save(Q.shift(own),ys,i,b,v) == K.FoundLink{v,R.state(I.replace(ys,i,Q.shift(own),X.code(b)))} : K.Read}:
  %patched(B.low(5n,Q.shift(own)),M.bits(ys,i),X.code(b)) :
    {save(Q.shift(own),ys,i,b,v) == K.FoundLink{v,R.state(S.replaced(ys,i,25n,_))} : K.Read}
  {==}

def put(+own: Bool,+b: Bool,+miss: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {selected(LT{},miss,save(Q.shift(own),ys,i,b,v),save(Q.shift(own),zs,i,b,v)) ==
    K.FoundLink{v,R.state(I.replace(Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys),i,Q.shift(own),X.code(b)))} : K.Read}:
  match miss:
    case True{}: insert(own,zs,i,b,v)
    case False{}: insert(own,ys,i,b,v)

def goal(r: X.Reply) -> K.Read:
  match r:
    case X.Failed{}: K.AbortLink{}
    case X.Flagged{b,ys}: K.FoundLink{W.Flag{b},R.state(ys)}

def branch(+own: Bool,+order: Cmp,+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(Q.shift(own),ys,i,b,W.Flag{b}),save(Q.shift(own),M.reset(ys,i,B.low(32n,i)),i,b,W.Flag{b})) ==
    goal(Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,Q.changed(own,ys,i,b)},X.Failed{})) : K.Read}:
  match order:
    case LT{}: put(own,b,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),ys,M.reset(ys,i,B.low(32n,i)),i,W.Flag{b})
    case EQ{}: {==}
    case GT{}: {==}

def written(+own: Bool,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +ls: W.Locals,+m: Nat,flag: {W.get(ls,8n) == W.Flag{b} : W.Slot},
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {output(run(Q.shift(own),b,R.owner(a,xs),i,ls,ys,m)) == goal(Q.commit(own,i,X.Flagged{b,ys})) : K.Read}:
  +zs = M.reset(ys,i,B.low(32n,i))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +f = output(run(Q.shift(own),b,R.owner(a,xs),i,ls,ys,m))
  +out = goal(Q.commit(own,i,X.Flagged{b,ys}))
  +n = S.rows(R.initial(a))
  +v = W.get(ls,8n)
  %Equal.sym(K.Read,f,selected(Nat.cmp(i,n),miss,save(Q.shift(own),ys,i,b,v),save(Q.shift(own),zs,i,b,v)),
    execute(Q.shift(own),b,a,xs,ys,i,ls,m)) : {_ == out : K.Read}
  %Equal.sym(W.Slot,v,W.Flag{b},flag) :
    {selected(Nat.cmp(i,n),miss,save(Q.shift(own),ys,i,b,_),save(Q.shift(own),zs,i,b,_)) == out : K.Read}
  %count : {selected(Nat.cmp(i,_),miss,save(Q.shift(own),ys,i,b,W.Flag{b}),save(Q.shift(own),zs,i,b,W.Flag{b})) == out : K.Read}
  branch(own,Nat.cmp(i,S.rows(ys)),b,ys,i)

# The write starts by copying its four inputs out of the locals.
def push(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,W.EmptyStack{},R.state(ys)),m)

def last() -> W.Code:
  A.after(11n,code())

def answer(ls: W.Locals,st: W.State,m: Nat,v: W.Slot) -> K.Read:
  K.read(W.exec(A.after(1n,last()),W.push(v,ls,W.EmptyStack{},st),m))

def Returns(v: K.Read,out: K.Read) -> Type:
  match v:
    case K.FoundLink{v,st}: @+b: Bool -> @same: {v == W.Flag{b} : W.Slot} -> {out == K.FoundLink{W.Flag{b},st} : K.Read}
    case K.AbortLink{}: {out == K.AbortLink{} : K.Read}
    case _: Unit

def slot(+v: W.Slot,+ls: W.Locals,+st: W.State,+m: Nat) -> Returns(K.FoundLink{v,st},answer(ls,st,m,v)):
  +b => same =>
    %Equal.sym(W.Slot,v,W.Flag{b},same) : {answer(ls,st,m,_) == K.FoundLink{W.Flag{b},st} : K.Read}
    {==}

def correct(+f: W.Flow,+m: Nat) -> Returns(output(f),K.read(W.exec(last(),f,m))):
  match f:
    case W.Fork{True{},x,y}: correct(x,m)
    case W.Fork{False{},x,y}: correct(y,m)
    case W.Run{+ls,W.EmptyStack{},st}: slot(W.get(ls,8n),ls,st,m)
    case W.Trap{}: {==}
    case W.Run{_,W.Push{_,_},_}: Unit{}
    case W.Jump{_,_,_}: Unit{}
    case W.Exited{_,_}: Unit{}

def complete(+f: W.Flow,+m: Nat,+r: X.Reply,ok: {output(f) == goal(r) : K.Read}) ->
  {K.read(W.exec(last(),f,m)) == goal(r) : K.Read}:
  match r:
    case X.Failed{}:
      %ok : Returns(_,K.read(W.exec(last(),f,m)))
      correct(f,m)
    case X.Flagged{+b,+ys}:
      +v = goal(X.Flagged{b,ys})
      +out = K.read(W.exec(last(),f,m))
      proof : Returns(v,out) = (%ok : Returns(_,out) correct(f,m))
      proof(b,{==})

def prelude(+own: Bool,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            k: {W.get(ls,7n) == W.Small{Q.shift(own)} : W.Slot},flag: {W.get(ls,8n) == W.Flag{b} : W.Slot}) ->
  {W.exec(code(),R.start(ls,ys),m) == W.exec(last(),run(Q.shift(own),b,R.owner(a,xs),i,ls,ys,m),m) : W.Flow}:
  +p = R.owner(a,xs)
  +c = code()
  +goal = W.exec(last(),run(Q.shift(own),b,p,i,ls,ys,m),m)
  +one : W.Locals = W.SetAt{4n,p,ls}
  +two : W.Locals = W.SetAt{14n,W.Long{i},one}
  +three : W.Locals = W.SetAt{6n,W.Small{Q.shift(own)},two}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {push(A.after(1n,c),ls,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {push(A.after(3n,c),one,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,7n),W.Small{Q.shift(own)},k) : {push(A.after(5n,c),two,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,8n),W.Flag{b},flag) : {push(A.after(7n,c),three,ys,_,m) == goal : W.Flow}
  {==}

# The write acts on the receiver that the search returned, after all of
# its nested queries have updated the same table.
def commit(+own: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,
           +ls: W.Locals,+m: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},k: {W.get(ls,7n) == W.Small{Q.shift(own)} : W.Slot},
           +flag: {W.get(ls,8n) == W.Flag{b} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.exec(code(),R.start(ls,ys),m)) == goal(Q.commit(own,i,X.Flagged{b,ys})) : K.Read}:
  +p = R.owner(a,xs)
  +f = run(Q.shift(own),b,p,i,ls,ys,m)
  +r = Q.commit(own,i,X.Flagged{b,ys})
  %Equal.sym(W.Flow,W.exec(code(),R.start(ls,ys),m),W.exec(last(),f,m),prelude(own,b,a,xs,i,ls,ys,m,rec,key,k,flag)) :
    {K.read(_) == goal(r) : K.Read}
  complete(f,m,r,written(own,b,a,xs,ys,i,ls,m,flag,count))
