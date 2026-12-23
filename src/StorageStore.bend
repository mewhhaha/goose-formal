import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageProbe.bend as K
import ./StorageRule.bend as Q
import ./TwoBits.bend as U
import ./Wasm.bend as W

# The final write copies the record and id to fresh locals. It picks
# code 2 or 1, checks the tag and then updates bits 12 and 13.
def code() -> W.Code:
  A.after(47n,C.main())

def update() -> W.Code:
  A.block(10n,code())

# The same block with its shift count left open. Every later step keeps
# the count as a parameter, so no mask is expanded for a fixed count.
def shifted(k: Nat) -> W.Code:
  +c = A.block(3n,update())
  A.swap(3n,update(),A.take(80n,c,W.Step{W.Small32{k},A.after(81n,c)}))

def twelve() -> {update() == shifted(12n) : W.Code}:
  {==}

def saved(+b: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Flag{b},W.SetAt{10n,W.Long{i},W.SetAt{3n,p,ls}}}

def run_at(k: Nat,+b: Bool,p: W.Slot,i: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.leave(W.exec(shifted(k),R.start(saved(b,p,i,ls),ys),m))

def run(+b: Bool,p: W.Slot,i: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.leave(W.exec(update(),R.start(saved(b,p,i,ls),ys),m))

# The answer stays in local 5 until the write is complete.
def output(f: W.Flow) -> K.Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(K.Read,b,output(x),output(y))
    case W.Run{ls,W.EmptyStack{},st}: K.FoundStore{W.get(ls,5n),st}
    case W.Trap{}: K.AbortStore{}
    case _: K.InvalidStore{}

def assign(+order: Cmp,r: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortStore{},Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,r,K.AbortStore{}),K.AbortStore{}))

def selected(+order: Cmp,miss: Bool,hit: K.Read,clear: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.AbortStore{},
    Bool.pick(K.Read,ok,Bool.pick(K.Read,Bool.not(miss),assign(order,hit),
      Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,assign(order,clear),K.AbortStore{}),K.AbortStore{})),K.AbortStore{}))

# The word is written as the machine computes it, with the mask still
# in its encoded groups.
def mask() -> List<&2,Bool>:
  B.truncate(32n,B.expand(W.negative32([127n,31n],63n),32n))

def merged(k: Nat,old: Nat,v: Nat,keep: List<&2,Bool>) -> Nat:
  B.value(B.union(B.truncate(32n,B.intersect(B.digits(32n,old),keep)),B.digits(32n,B.low(32n,B.shift(k,v)))))

def save(+k: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,v: W.Slot) -> K.Read:
  K.FoundStore{v,R.state(S.replaced(ys,i,25n,merged(B.low(5n,k),M.bits(ys,i),X.code(b),mask())))}

def execute(+k: Nat,+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {output(run_at(k,b,R.owner(a,xs),i,ls,ys,m)) ==
   selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(k,ys,i,b,W.get(ls,5n)),save(k,M.reset(ys,i,B.low(32n,i)),i,b,W.get(ls,5n))) : K.Read}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cleared(k: Nat) -> List<&2,Bool>:
  B.truncate(32n,B.xor(B.digits(32n,B.low(32n,B.shift(k,3n))),B.ones(32n)))

def patched(+k: Nat,+old: Nat,+v: Nat) -> {merged(k,old,v,cleared(k)) == B.value(U.patch(32n,k,old,v)) : Nat}:
  %U.faithful(32n,k,old,v) : {merged(k,old,v,cleared(k)) == B.value(_) : Nat}
  {==}

def encoded() -> {mask() == cleared(B.low(5n,12n)) : List<&2,Bool>}:
  {==}

# The count is specialized only after both masks agree as closed terms.
def fixed(+k: Nat,+old: Nat,+v: Nat,ok: {mask() == cleared(k) : List<&2,Bool>}) ->
  {merged(k,old,v,mask()) == B.value(U.patch(32n,k,old,v)) : Nat}:
  %Equal.sym(List<&2,Bool>,mask(),cleared(k),ok) : {merged(k,old,v,_) == B.value(U.patch(32n,k,old,v)) : Nat}
  patched(k,old,v)

def insert(+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {save(12n,ys,i,b,v) == K.FoundStore{v,R.state(I.replace(ys,i,12n,X.code(b)))} : K.Read}:
  %fixed(B.low(5n,12n),M.bits(ys,i),X.code(b),encoded()) :
    {save(12n,ys,i,b,v) == K.FoundStore{v,R.state(S.replaced(ys,i,25n,_))} : K.Read}
  {==}

def put(+b: Bool,+miss: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+v: W.Slot) ->
  {selected(LT{},miss,save(12n,ys,i,b,v),save(12n,zs,i,b,v)) ==
    K.FoundStore{v,R.state(I.replace(Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys),i,12n,X.code(b)))} : K.Read}:
  match miss:
    case True{}: insert(b,zs,i,v)
    case False{}: insert(b,ys,i,v)

def goal(r: X.Reply) -> K.Read:
  match r:
    case X.Failed{}: K.AbortStore{}
    case X.Flagged{b,ys}: K.FoundStore{W.Flag{b},R.state(ys)}

def branch(+order: Cmp,+b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(12n,ys,i,b,W.Flag{b}),save(12n,M.reset(ys,i,B.low(32n,i)),i,b,W.Flag{b})) ==
    goal(Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,Q.changed(ys,i,b)},X.Failed{})) : K.Read}:
  match order:
    case LT{}: put(b,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),ys,M.reset(ys,i,B.low(32n,i)),i,W.Flag{b})
    case EQ{}: {==}
    case GT{}: {==}

def written(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +ls: W.Locals,+m: Nat,flag: {W.get(ls,5n) == W.Flag{b} : W.Slot},
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {output(run(b,R.owner(a,xs),i,ls,ys,m)) == goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}:
  +zs = M.reset(ys,i,B.low(32n,i))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +f = output(run_at(12n,b,R.owner(a,xs),i,ls,ys,m))
  +out = goal(Q.commit(i,X.Flagged{b,ys}))
  +n = S.rows(R.initial(a))
  +v = W.get(ls,5n)
  %Equal.sym(W.Code,update(),shifted(12n),twelve()) :
    {output(W.leave(W.exec(_,R.start(saved(b,R.owner(a,xs),i,ls),ys),m))) == out : K.Read}
  %Equal.sym(K.Read,f,selected(Nat.cmp(i,n),miss,save(12n,ys,i,b,v),save(12n,zs,i,b,v)),
    execute(12n,b,a,xs,ys,i,ls,m)) : {_ == out : K.Read}
  %Equal.sym(W.Slot,v,W.Flag{b},flag) :
    {selected(Nat.cmp(i,n),miss,save(12n,ys,i,b,_),save(12n,zs,i,b,_)) == out : K.Read}
  %count : {selected(Nat.cmp(i,_),miss,save(12n,ys,i,b,W.Flag{b}),save(12n,zs,i,b,W.Flag{b})) == out : K.Read}
  branch(Nat.cmp(i,S.rows(ys)),b,ys,i)

# The write starts by copying its three inputs out of the locals.
def push(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,W.EmptyStack{},R.state(ys)),m)

def last() -> W.Code:
  A.after(11n,code())

def answer(ls: W.Locals,st: W.State,m: Nat,v: W.Slot) -> K.Read:
  K.read(W.exec(A.after(1n,last()),W.push(v,ls,W.EmptyStack{},st),m))

def Returns(v: K.Read,out: K.Read) -> Type:
  match v:
    case K.FoundStore{v,st}: @+b: Bool -> @same: {v == W.Flag{b} : W.Slot} -> {out == K.FoundStore{W.Flag{b},st} : K.Read}
    case K.AbortStore{}: {out == K.AbortStore{} : K.Read}
    case _: Unit

def slot(+v: W.Slot,+ls: W.Locals,+st: W.State,+m: Nat) -> Returns(K.FoundStore{v,st},answer(ls,st,m,v)):
  +b => same =>
    %Equal.sym(W.Slot,v,W.Flag{b},same) : {answer(ls,st,m,_) == K.FoundStore{W.Flag{b},st} : K.Read}
    {==}

def correct(+f: W.Flow,+m: Nat) -> Returns(output(f),K.read(W.exec(last(),f,m))):
  match f:
    case W.Fork{True{},x,y}: correct(x,m)
    case W.Fork{False{},x,y}: correct(y,m)
    case W.Run{+ls,W.EmptyStack{},st}: slot(W.get(ls,5n),ls,st,m)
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

def prelude(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            flag: {W.get(ls,5n) == W.Flag{b} : W.Slot}) ->
  {W.exec(code(),R.start(ls,ys),m) == W.exec(last(),run(b,R.owner(a,xs),i,ls,ys,m),m) : W.Flow}:
  +p = R.owner(a,xs)
  +c = code()
  +goal = W.exec(last(),run(b,p,i,ls,ys,m),m)
  +one : W.Locals = W.SetAt{3n,p,ls}
  +two : W.Locals = W.SetAt{10n,W.Long{i},one}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {push(A.after(1n,c),ls,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {push(A.after(3n,c),one,ys,_,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Flag{b},flag) : {push(A.after(7n,c),two,ys,_,m) == goal : W.Flow}
  {==}

# The write acts on the receiver that the search returned, after all of
# its nested queries have updated the same table.
def commit(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,
           +ls: W.Locals,+m: Nat,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},+flag: {W.get(ls,5n) == W.Flag{b} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.exec(code(),R.start(ls,ys),m)) == goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}:
  +p = R.owner(a,xs)
  +f = run(b,p,i,ls,ys,m)
  +r = Q.commit(i,X.Flagged{b,ys})
  %Equal.sym(W.Flow,W.exec(code(),R.start(ls,ys),m),W.exec(last(),f,m),prelude(b,a,xs,i,ls,ys,m,rec,key,flag)) :
    {K.read(_) == goal(r) : K.Read}
  complete(f,m,r,written(b,a,xs,ys,i,ls,m,flag,count))
