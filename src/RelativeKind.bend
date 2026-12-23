import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./RelativeBranch.bend as B
import ./RelativeFetch.bend as H
import ./RelativeLoop.bend as U
import ./RelativeRule.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageGraph.bend as G
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# The compiled test of one field: the padding bit, the kind of the
# owning type, and the kind of the child, which was a call in the source.
def yes(c: W.Code) -> W.Code:
  match c:
    case W.If32{a,_,_}: a
    case _: W.End{}

def outer() -> W.Code:
  yes(A.after(14n,H.test(W.End{})))

def inner() -> W.Code:
  yes(A.after(10n,outer()))

def gate() -> W.Code:
  A.take(15n,H.test(W.End{}),W.End{})

def rest(child: W.Code) -> W.Code:
  A.after(15n,H.test(child))

def join(+child: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(H.test(child),f,m) == W.exec(rest(child),W.exec(gate(),f,m),m) : W.Flow}:
  J.compose(J.prefix(gate()),rest(child),f,m)

def bit(ls: W.Locals,b: Bool,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def key(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  D.wide(S.row_at(xs,j),10n)

def owned(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,t: W.Slot,+m: Nat) -> W.Flow:
  F.path(W.leave(W.exec(A.after(1n,outer()),W.push(t,ls,W.EmptyStack{},R.state(ys)),m)))

def asked(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> W.Flow:
  F.path(W.leave(W.exec(A.after(11n,outer()),
    W.leave(W.exec(A.after(1n,inner()),W.push(p,ls,W.EmptyStack{},R.state(ys)),m)),m)))

def padding(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(gate(),R.start(H.ready(R.owner(a,xs),ls,j),ys),m)) ==
   Bool.pick(W.Flow,D.active(S.row_at(xs,j)),owned(H.ready(R.owner(a,xs),ls,j),ys,W.get(ls,4n),m),
     bit(H.ready(R.owner(a,xs),ls,j),False{},ys)) : W.Flow}:
  {==}

def owner(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {owned(H.ready(R.owner(a,xs),ls,j),ys,U.home(a,xs,i),m) ==
   Bool.pick(W.Flow,Nat.is_eq(S.cell(S.row_at(ys,i),0n),13n),asked(H.ready(R.owner(a,xs),ls,j),ys,W.get(ls,0n),m),
     bit(H.ready(R.owner(a,xs),ls,j),True{},ys)) : W.Flow}:
  {==}

def begun(p: W.Slot,k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Flag{False{}},W.SetAt{16n,W.Long{k},W.SetAt{11n,p,ls}}}

def below(p: W.Slot,k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{0n},begun(p,k,ls)}

def above(+p: W.Slot,k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{0n},W.SetAt{13n,L.types(p),begun(p,k,ls)}}

def found(+p: W.Slot,k: Nat,v: Nat,ls: W.Locals) -> W.Locals:
  +h = L.types(p)
  W.SetAt{14n,W.Long{v},W.SetAt{17n,L.table(h),W.SetAt{11n,h,W.SetAt{13n,h,begun(p,k,ls)}}}}

def child(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {asked(H.ready(R.owner(a,xs),ls,j),ys,R.owner(a,xs),m) ==
   Bool.pick(W.Flow,Cmp.is_lt(Z.compare(key(xs,j),0n)),bit(below(R.owner(a,xs),key(xs,j),H.ready(R.owner(a,xs),ls,j)),True{},ys),
     Bool.pick(W.Flow,Bool.not(Cmp.is_ge(Z.compare(key(xs,j),S.rows(R.initial(a))))),
       Bool.pick(W.Flow,Nat.is_lt(key(xs,j),S.rows(R.initial(a))),
         bit(found(R.owner(a,xs),key(xs,j),S.cell(S.row_at(ys,key(xs,j)),0n),H.ready(R.owner(a,xs),ls,j)),
           Bool.not(Nat.is_eq(S.cell(S.row_at(ys,key(xs,j)),0n),7n)),ys),W.Trap{}),
       bit(above(R.owner(a,xs),key(xs,j),H.ready(R.owner(a,xs),ls,j)),True{},ys))) : W.Flow}:
  {==}

# The kind test overwrites only its own temporaries.
def Stays(v: W.Locals,w: W.Locals) -> Type:
  {W.get(w,0n) == W.get(v,0n) : W.Slot} & {W.get(w,1n) == W.get(v,1n) : W.Slot} & {W.get(w,4n) == W.get(v,4n) : W.Slot} &
  {W.get(w,6n) == W.get(v,6n) : W.Slot} & {W.get(w,7n) == W.get(v,7n) : W.Slot} & {W.get(w,8n) == W.get(v,8n) : W.Slot} &
  {W.get(w,9n) == W.get(v,9n) : W.Slot} & {W.get(w,10n) == W.get(v,10n) : W.Slot}

def Marked(v: W.Locals,f: W.Flow,b: Bool,ys: List<&2,List<&2,Nat>>) -> Type:
  (&w: W.Locals -> ({f == bit(w,b,ys) : W.Flow} & Stays(v,w)))

def tested(act: Bool,t: Bool,low: Bool,high: Bool,inside: Bool,+p: W.Slot,+k: Nat,+n: Nat,+v: W.Locals,+ys: List<&2,List<&2,Nat>>) -> W.Flow:
  Bool.pick(W.Flow,act,Bool.pick(W.Flow,t,Bool.pick(W.Flow,low,bit(below(p,k,v),True{},ys),
    Bool.pick(W.Flow,Bool.not(high),Bool.pick(W.Flow,inside,bit(found(p,k,n,v),Bool.not(Nat.is_eq(n,7n)),ys),W.Trap{}),
      bit(above(p,k,v),True{},ys))),bit(v,True{},ys)),bit(v,False{},ys))

def settle(+act: Bool,+t: Bool,+low: Bool,+high: Bool,+inside: Bool,+p: W.Slot,+k: Nat,+n: Nat,+v: W.Locals,+ys: List<&2,List<&2,Nat>>,
           ok: @no: {Bool.or(low,high) == False{} : Bool} -> {inside == True{} : Bool}) ->
  Marked(v,tested(act,t,low,high,inside,p,k,n,v,ys),
    Bool.and(act,Bool.not(Bool.and(t,Nat.is_eq(Bool.pick(Nat,Bool.or(low,high),0n,n),7n)))),ys):
  match act t low high:
    case False{} _ _ _: (v,({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))))
    case True{} False{} _ _: (v,({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))))
    case True{} True{} True{} _: (below(p,k,v),({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))))
    case True{} True{} False{} True{}: (above(p,k,v),({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))))
    case True{} True{} False{} False{}:
      %Equal.sym(Bool,inside,True{},ok({==})) :
        Marked(v,tested(True{},True{},False{},False{},_,p,k,n,v,ys),Bool.not(Nat.is_eq(n,7n)),ys)
      (found(p,k,n,v),({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))))

def response(+p: W.Slot,+k: Nat,+n: Nat,+v: W.Locals,+ys: List<&2,List<&2,Nat>>,+size: Nat) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(Z.compare(k,0n)),bit(below(p,k,v),True{},ys),
    Bool.pick(W.Flow,Bool.not(Cmp.is_ge(Z.compare(k,size))),
      Bool.pick(W.Flow,Nat.is_lt(k,size),bit(found(p,k,n,v),Bool.not(Nat.is_eq(n,7n)),ys),W.Trap{}),
      bit(above(p,k,v),True{},ys)))

# After the test, one bit says whether the child is asked.
def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+tuple: Bool,+ls: W.Locals,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},row: {W.get(ls,4n) == U.home(a,xs,i) : W.Slot},
            same: {B.tupled(ys,i) == tuple : Bool},length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  Marked(H.ready(R.owner(a,xs),ls,j),F.path(W.exec(gate(),R.start(H.ready(R.owner(a,xs),ls,j),ys),m)),
    Q.active(tuple,ys,S.row_at(xs,j)),ys):
  +p = R.owner(a,xs)
  +v = H.ready(p,ls,j)
  +act = D.active(S.row_at(xs,j))
  +t = B.tupled(ys,i)
  +k = key(xs,j)
  +n = S.cell(S.row_at(ys,k),0n)
  +want = Q.active(tuple,ys,S.row_at(xs,j))
  +no = bit(v,False{},ys)
  +one = bit(v,True{},ys)
  +low = Cmp.is_lt(Z.compare(k,0n))
  +high = Cmp.is_ge(Z.compare(k,S.rows(ys)))
  +in = Nat.is_lt(k,S.rows(ys))
  %Equal.sym(W.Flow,F.path(W.exec(gate(),R.start(v,ys),m)),Bool.pick(W.Flow,act,owned(v,ys,W.get(ls,4n),m),no),padding(a,xs,ys,j,ls,m)) :
    Marked(v,_,want,ys)
  %Equal.sym(W.Slot,W.get(ls,4n),U.home(a,xs,i),row) : Marked(v,Bool.pick(W.Flow,act,owned(v,ys,_,m),no),want,ys)
  %Equal.sym(W.Flow,owned(v,ys,U.home(a,xs,i),m),Bool.pick(W.Flow,t,asked(v,ys,W.get(ls,0n),m),one),owner(a,xs,ys,i,j,ls,m)) :
    Marked(v,Bool.pick(W.Flow,act,_,no),want,ys)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    Marked(v,Bool.pick(W.Flow,act,Bool.pick(W.Flow,t,asked(v,ys,_,m),one),no),want,ys)
  %Equal.sym(W.Flow,asked(v,ys,p,m),response(p,k,n,v,ys,S.rows(R.initial(a))),child(a,xs,ys,j,ls,m)) :
    Marked(v,Bool.pick(W.Flow,act,Bool.pick(W.Flow,t,_,one),no),want,ys)
  %length : Marked(v,Bool.pick(W.Flow,act,Bool.pick(W.Flow,t,response(p,k,n,v,ys,_),one),no),want,ys)
  %same : Marked(v,tested(act,t,low,high,in,p,k,n,v,ys),Q.active(_,ys,S.row_at(xs,j)),ys)
  settle(act,t,low,high,in,p,k,n,v,ys,no => G.inside(k,ys,no))
