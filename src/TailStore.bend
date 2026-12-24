import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailCode.bend as C
import ./TailProbe.bend as K
import ./TailRule.bend as Q
import ./TwoBits.bend as U
import ./Wasm.bend as W

# The final write copies the record and id to fresh locals. It picks
# code 2 or 1, checks the tag and then updates bits 24 and 25.
def code() -> W.Code:
  A.after(47n,C.main())

def update() -> W.Code:
  A.block(10n,code())

# The same block with its shift count left open. Every later step keeps
# the count as a parameter, so no mask is expanded for a fixed count.
def shifted(k: Nat) -> W.Code:
  +c = A.block(3n,update())
  A.swap(3n,update(),A.take(80n,c,W.Step{W.Small32{k},A.after(81n,c)}))

def fixed_shift() -> {update() == shifted(24n) : W.Code}:
  {==}

def saved(+b: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Flag{b},W.SetAt{12n,W.Long{i},W.SetAt{5n,p,ls}}}

def run_at(k: Nat,+b: Bool,p: W.Slot,i: Nat,ls: W.Locals,ys: Q.Rows(),+m: Nat,+n: Nat) -> W.Flow:
  W.leave(W.limited(shifted(k),R.start(saved(b,p,i,ls),ys),m,n))

# The answer stays in local 3 until the write is complete.
def output(f: W.Flow) -> K.Read:
  match f:
    case W.Fork{b,x,y}: Bool.pick(K.Read,b,output(x),output(y))
    case W.Run{ls,W.EmptyStack{},st}: K.Found{W.get(ls,3n),st}
    case W.Trap{}: K.Aborted{}
    case _: K.Unread{}

def assign(+order: Cmp,r: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.Aborted{},Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,r,K.Aborted{}),K.Aborted{}))

def selected(+order: Cmp,miss: Bool,hit: K.Read,clear: K.Read) -> K.Read:
  +ok = Cmp.is_lt(order)
  Bool.pick(K.Read,Cmp.is_ge(order),K.Aborted{},
    Bool.pick(K.Read,ok,Bool.pick(K.Read,Bool.not(miss),assign(order,hit),
      Bool.pick(K.Read,ok,Bool.pick(K.Read,ok,assign(order,clear),K.Aborted{}),K.Aborted{})),K.Aborted{}))

# The word is written as the machine computes it, with the mask still
# in its encoded groups.
def mask() -> List<&2,Bool>:
  B.truncate(32n,B.expand(W.negative32([127n,127n,127n],39n),32n))

def merged(k: Nat,old: Nat,v: Nat,keep: List<&2,Bool>) -> Nat:
  B.value(B.union(B.truncate(32n,B.intersect(B.digits(32n,old),keep)),B.digits(32n,B.low(32n,B.shift(k,v)))))

def save(+k: Nat,+ys: Q.Rows(),+i: Nat,b: Bool,v: W.Slot) -> K.Read:
  K.Found{v,R.state(S.replaced(ys,i,25n,merged(B.low(5n,k),M.bits(ys,i),X.code(b),mask())))}

def execute(+k: Nat,+b: Bool,+a: R.ABI,+xs: Q.Rows(),
            +ys: Q.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {output(run_at(k,b,R.owner(a,xs),i,ls,ys,m,n)) ==
   selected(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(k,ys,i,b,W.get(ls,3n)),save(k,M.reset(ys,i,B.low(32n,i)),i,b,W.get(ls,3n))) : K.Read}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Three shifted by this count is a large number, so the mask is placed
# bit by bit and never computed as a number.
def cleared(k: Nat) -> List<&2,Bool>:
  B.truncate(32n,B.xor(U.place(32n,k,3n),B.ones(32n)))

def patched(+k: Nat,+old: Nat,+v: Nat) -> {merged(k,old,v,cleared(k)) == B.value(U.patch(32n,k,old,v)) : Nat}:
  %U.faithful(32n,k,old,v) : {merged(k,old,v,cleared(k)) == B.value(_) : Nat}
  %U.align(32n,k,3n) :
    {merged(k,old,v,B.truncate(32n,B.xor(_,B.ones(32n)))) == B.value(U.raw(32n,k,old,v)) : Nat}
  {==}

def encoded() -> {mask() == cleared(B.low(5n,24n)) : List<&2,Bool>}:
  {==}

# The count is specialized only after both masks agree as closed terms.
def fixed(+k: Nat,+old: Nat,+v: Nat,ok: {mask() == cleared(k) : List<&2,Bool>}) ->
  {merged(k,old,v,mask()) == B.value(U.patch(32n,k,old,v)) : Nat}:
  %Equal.sym(List<&2,Bool>,mask(),cleared(k),ok) : {merged(k,old,v,_) == B.value(U.patch(32n,k,old,v)) : Nat}
  patched(k,old,v)

def insert(+b: Bool,+ys: Q.Rows(),+i: Nat,+v: W.Slot) ->
  {save(24n,ys,i,b,v) == K.Found{v,R.state(I.replace(ys,i,24n,X.code(b)))} : K.Read}:
  %fixed(B.low(5n,24n),M.bits(ys,i),X.code(b),encoded()) :
    {save(24n,ys,i,b,v) == K.Found{v,R.state(S.replaced(ys,i,25n,_))} : K.Read}
  {==}

def put(+b: Bool,+miss: Bool,+ys: Q.Rows(),+zs: Q.Rows(),+i: Nat,+v: W.Slot) ->
  {selected(LT{},miss,save(24n,ys,i,b,v),save(24n,zs,i,b,v)) ==
    K.Found{v,R.state(I.replace(Bool.pick(Q.Rows(),miss,zs,ys),i,24n,X.code(b)))} : K.Read}:
  match miss:
    case True{}: insert(b,zs,i,v)
    case False{}: insert(b,ys,i,v)

def goal(r: X.Reply) -> K.Read:
  match r:
    case X.Failed{}: K.Aborted{}
    case X.Flagged{b,ys}: K.Found{W.Flag{b},R.state(ys)}

def branch(+order: Cmp,+b: Bool,+ys: Q.Rows(),+i: Nat) ->
  {selected(order,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
    save(24n,ys,i,b,W.Flag{b}),save(24n,M.reset(ys,i,B.low(32n,i)),i,b,W.Flag{b})) ==
    goal(Bool.pick(X.Reply,Cmp.is_lt(order),X.Flagged{b,Q.changed(ys,i,b)},X.Failed{})) : K.Read}:
  match order:
    case LT{}: put(b,Nat.is_ne(M.tag(ys,i),B.low(32n,i)),ys,M.reset(ys,i,B.low(32n,i)),i,W.Flag{b})
    case EQ{}: {==}
    case GT{}: {==}

# Here the count is a variable with an equation. With the number itself
# in the code, a type comparison would run the shift on concrete words.
def written(+u: W.Code,+k: Nat,+b: Bool,+a: R.ABI,+xs: Q.Rows(),+ys: Q.Rows(),+i: Nat,
            +ls: W.Locals,+m: Nat,+n: Nat,same: {u == shifted(k) : W.Code},is_fixed: {k == 24n : Nat},
            flag: {W.get(ls,3n) == W.Flag{b} : W.Slot},
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {output(W.leave(W.limited(u,R.start(saved(b,R.owner(a,xs),i,ls),ys),m,n))) ==
    goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}:
  +zs = M.reset(ys,i,B.low(32n,i))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +f = output(run_at(k,b,R.owner(a,xs),i,ls,ys,m,n))
  +out = goal(Q.commit(i,X.Flagged{b,ys}))
  +rows = S.rows(R.initial(a))
  +v = W.get(ls,3n)
  %Equal.sym(W.Code,u,shifted(k),same) :
    {output(W.leave(W.limited(_,R.start(saved(b,R.owner(a,xs),i,ls),ys),m,n))) == out : K.Read}
  %Equal.sym(K.Read,f,selected(Nat.cmp(i,rows),miss,save(k,ys,i,b,v),save(k,zs,i,b,v)),
    execute(k,b,a,xs,ys,i,ls,m,n)) : {_ == out : K.Read}
  %Equal.sym(Nat,k,24n,is_fixed) :
    {selected(Nat.cmp(i,rows),miss,save(_,ys,i,b,v),save(_,zs,i,b,v)) == out : K.Read}
  %Equal.sym(W.Slot,v,W.Flag{b},flag) :
    {selected(Nat.cmp(i,rows),miss,save(24n,ys,i,b,_),save(24n,zs,i,b,_)) == out : K.Read}
  %count : {selected(Nat.cmp(i,_),miss,save(24n,ys,i,b,W.Flag{b}),save(24n,zs,i,b,W.Flag{b})) == out : K.Read}
  branch(Nat.cmp(i,S.rows(ys)),b,ys,i)

# The write starts by copying its three inputs out of the locals.
def push(c: W.Code,ls: W.Locals,ys: Q.Rows(),v: W.Slot,m: Nat,n: Nat) -> W.Flow:
  W.limited(c,W.push(v,ls,W.EmptyStack{},R.state(ys)),m,n)

def last() -> W.Code:
  A.after(11n,code())

def answer(ls: W.Locals,st: W.State,m: Nat,n: Nat,v: W.Slot) -> K.Read:
  K.read(W.limited(A.after(1n,last()),W.push(v,ls,W.EmptyStack{},st),m,n))

def Returns(v: K.Read,out: K.Read) -> Type:
  match v:
    case K.Found{v,st}: @+b: Bool -> @same: {v == W.Flag{b} : W.Slot} -> {out == K.Found{W.Flag{b},st} : K.Read}
    case K.Aborted{}: {out == K.Aborted{} : K.Read}
    case _: Unit

def slot(+v: W.Slot,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat) -> Returns(K.Found{v,st},answer(ls,st,m,n,v)):
  +b => same =>
    %Equal.sym(W.Slot,v,W.Flag{b},same) : {answer(ls,st,m,n,_) == K.Found{W.Flag{b},st} : K.Read}
    {==}

def correct(+f: W.Flow,+m: Nat,+n: Nat) -> Returns(output(f),K.read(W.limited(last(),f,m,n))):
  match f:
    case W.Fork{True{},x,y}: correct(x,m,n)
    case W.Fork{False{},x,y}: correct(y,m,n)
    case W.Run{+ls,W.EmptyStack{},st}: slot(W.get(ls,3n),ls,st,m,n)
    case W.Trap{}: {==}
    case W.Run{_,W.Push{_,_},_}: Unit{}
    case W.Jump{_,_,_}: Unit{}
    case W.Exited{_,_}: Unit{}

def complete(+f: W.Flow,+m: Nat,+n: Nat,+r: X.Reply,ok: {output(f) == goal(r) : K.Read}) ->
  {K.read(W.limited(last(),f,m,n)) == goal(r) : K.Read}:
  match r:
    case X.Failed{}:
      %ok : Returns(_,K.read(W.limited(last(),f,m,n)))
      correct(f,m,n)
    case X.Flagged{+b,+ys}:
      +v = goal(X.Flagged{b,ys})
      +out = K.read(W.limited(last(),f,m,n))
      proof : Returns(v,out) = (%ok : Returns(_,out) correct(f,m,n))
      proof(b,{==})

# The block that updates the word stays open here for the same reason.
def lead(u: W.Code) -> W.Code:
  A.take(10n,code(),W.Block{u,last()})

def leading() -> {code() == lead(update()) : W.Code}:
  {==}

def prelude(+u: W.Code,+b: Bool,+a: R.ABI,+xs: Q.Rows(),+i: Nat,+ls: W.Locals,+ys: Q.Rows(),+m: Nat,+n: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            flag: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {W.limited(lead(u),R.start(ls,ys),m,n) ==
    W.limited(last(),W.leave(W.limited(u,R.start(saved(b,R.owner(a,xs),i,ls),ys),m,n)),m,n) : W.Flow}:
  +p = R.owner(a,xs)
  +c = lead(u)
  +goal = W.limited(last(),W.leave(W.limited(u,R.start(saved(b,p,i,ls),ys),m,n)),m,n)
  +one : W.Locals = W.SetAt{5n,p,ls}
  +two : W.Locals = W.SetAt{12n,W.Long{i},one}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {push(A.after(1n,c),ls,ys,_,m,n) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {push(A.after(3n,c),one,ys,_,m,n) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Flag{b},flag) : {push(A.after(7n,c),two,ys,_,m,n) == goal : W.Flow}
  {==}

# The write acts on the receiver that the search returned, after all of
# its nested queries have updated the same table.
def committed(+c: W.Code,+u: W.Code,+k: Nat,+a: R.ABI,+xs: Q.Rows(),+i: Nat,+ys: Q.Rows(),+b: Bool,
              +ls: W.Locals,+m: Nat,+n: Nat,whole: {c == lead(u) : W.Code},
              same: {u == shifted(k) : W.Code},is_fixed: {k == 24n : Nat},
              rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
              +flag: {W.get(ls,3n) == W.Flag{b} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.limited(c,R.start(ls,ys),m,n)) == goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}:
  +f = W.leave(W.limited(u,R.start(saved(b,R.owner(a,xs),i,ls),ys),m,n))
  +r = Q.commit(i,X.Flagged{b,ys})
  %Equal.sym(W.Code,c,lead(u),whole) : {K.read(W.limited(_,R.start(ls,ys),m,n)) == goal(r) : K.Read}
  %Equal.sym(W.Flow,W.limited(lead(u),R.start(ls,ys),m,n),W.limited(last(),f,m,n),
    prelude(u,b,a,xs,i,ls,ys,m,n,rec,key,flag)) : {K.read(_) == goal(r) : K.Read}
  complete(f,m,n,r,written(u,k,b,a,xs,ys,i,ls,m,n,same,is_fixed,flag,count))

def commit(+a: R.ABI,+xs: Q.Rows(),+i: Nat,+ys: Q.Rows(),+b: Bool,+ls: W.Locals,+m: Nat,+n: Nat,
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           flag: {W.get(ls,3n) == W.Flag{b} : W.Slot},count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(W.limited(code(),R.start(ls,ys),m,n)) == goal(Q.commit(i,X.Flagged{b,ys})) : K.Read}:
  committed(code(),update(),24n,a,xs,i,ys,b,ls,m,n,leading(),fixed_shift(),{==},rec,key,flag,count)
