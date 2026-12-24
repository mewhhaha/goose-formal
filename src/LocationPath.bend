import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Grid.bend as G
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationLine.bend as Li
import ./LocationLoop.bend as Lo
import ./LocationNumber.bend as M
import ./LocationRest.bend as K
import ./LocationSign.bend as N
import ./LocationTrip.bend as Q
import ./DecimalWrite.bend as D
import ./SignedMath.bend as Sm
import ./SelectedFlow.bend as F
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The tests of the path's bounds and of its append, in their order.
def copied(+x: Bool,+y: Bool,+z: Bool,+w: Bool,+done: W.Flow) -> W.Flow:
  +t : W.Flow = W.Trap{}
  +tail = Bool.pick(W.Flow,z,Bool.pick(W.Flow,z,Bool.pick(W.Flow,z,Bool.pick(W.Flow,y,Bool.pick(W.Flow,w,done,t),t),t),t),t)
  Bool.pick(W.Flow,x,t,Bool.pick(W.Flow,y,Bool.pick(W.Flow,z,Bool.pick(W.Flow,z,tail,t),t),t))

def size(+a: Nat,+b: Nat) -> Nat: S.difference(64n,S.sum(64n,a,b),a)
def path(+text: List<&2,Nat>,+a: Nat,+n: Nat) -> List<&2,Nat>: S.take_bytes(n,S.drop_bytes(a,text))

# The locals after the path has been appended.
def held(+ls: W.Locals,+d: Nat,+h: Nat,+text: List<&2,Nat>,+a: Nat,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat) -> W.Locals:
  +view : W.Slot = W.Packed{d,S.count(text),text}
  W.SetAt{13n,W.Long{a},W.SetAt{12n,view,W.SetAt{7n,W.Header{h,view},W.SetAt{6n,O.out(ptr,xs,cap),ls}}}}

def looked(+ls: W.Locals,+d: Nat,+h: Nat,+text: List<&2,Nat>,+a: Nat,+b: Nat,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat) -> W.Locals:
  W.SetAt{14n,W.Long{S.sum(64n,a,b)},held(ls,d,h,text,a,ptr,xs,cap)}

def written(+ls: W.Locals,+d: Nat,+h: Nat,+text: List<&2,Nat>,+a: Nat,+b: Nat,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat) -> W.Locals:
  +n = size(a,b)
  +l1 : W.Locals = W.SetAt{7n,W.Offset{n},W.SetAt{12n,W.Region{d,a,n,text},looked(ls,d,h,text,a,b,ptr,xs,cap)}}
  +l2 : W.Locals = W.SetAt{13n,W.Long{n},W.SetAt{8n,W.Used{n,cap},W.SetAt{13n,W.Used64{n,cap},l1}}}
  W.SetAt{11n,W.Frontier{n,cap},W.SetAt{10n,W.Frontier{0n,cap},W.SetAt{9n,W.Pool{},l2}}}

def program(+q: Nat,+d: Nat,+h: Nat,+text: List<&2,Nat>,+r: W.Slot) -> W.Slot:
  W.Record{q,0n,W.Cell{0n,W.Header{h,W.Packed{d,S.count(text),text}},r}}

def fresh(+xs: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> W.State:
  W.Writing{W.Saved{},xs,[],0n,0n,cap,W.Area{64n,mem,W.Apart{}}}

def copies(+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+q: Nat,+d: Nat,+h: Nat,+text: List<&2,Nat>,+r: W.Slot,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
           +hp: O.Holds(ls,0n,program(q,d,h,text,r)),+out: O.Holds(ls,2n,O.out(ptr,xs,cap))) ->
  {F.path(L.part(J.emit(J.prefix(L.piece(74n,140n)),W.End{}),O.running(W.SetAt{5n,K.source_row(at,a,b,s),ls},fresh(xs,cap,mem)),m,limit)) ==
   copied(Bool.or(W.greater(a,S.sum(64n,a,b)),W.greater(S.sum(64n,a,b),S.count(text))),Nat.is_le(Nat.add(a,size(a,b)),S.count(text)),
     Nat.is_le(size(a,b),cap),Nat.is_le(S.count(path(text,a,size(a,b))),cap),
     O.running(written(W.SetAt{5n,K.source_row(at,a,b,s),ls},d,h,text,a,b,ptr,xs,cap),
       O.writing(xs,path(text,a,size(a,b)),size(a,b),cap,mem))) : W.Flow}:
  +l5 : W.Locals = W.SetAt{5n,K.source_row(at,a,b,s),ls}
  +want = copied(Bool.or(W.greater(a,S.sum(64n,a,b)),W.greater(S.sum(64n,a,b),S.count(text))),Nat.is_le(Nat.add(a,size(a,b)),S.count(text)),
     Nat.is_le(size(a,b),cap),Nat.is_le(S.count(path(text,a,size(a,b))),cap),
     O.running(written(l5,d,h,text,a,b,ptr,xs,cap),O.writing(xs,path(text,a,size(a,b)),size(a,b),cap,mem)))
  %Equal.sym(W.Slot,W.get(ls,2n),O.out(ptr,xs,cap),out) :
    {F.path(L.part(J.emit(J.prefix(L.piece(75n,139n)),W.End{}),W.push(_,l5,W.EmptyStack{},fresh(xs,cap,mem)),m,limit)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),program(q,d,h,text,r),hp) :
    {F.path(L.part(J.emit(J.prefix(L.piece(79n,135n)),W.End{}),W.push(_,W.SetAt{6n,O.out(ptr,xs,cap),l5},W.EmptyStack{},fresh(xs,cap,mem)),m,limit)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),program(q,d,h,text,r),hp) :
    {F.path(L.part(J.emit(J.prefix(L.piece(121n,93n)),W.End{}),W.add64(a,b,_,held(l5,d,h,text,a,ptr,xs,cap),W.EmptyStack{},fresh(xs,cap,mem)),m,limit)) == want : W.Flow}
  {==}

# The tests agree with the source's tests of the slice.
def flips(c: Cmp) -> {Cmp.is_gt(c) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def over(+a: Nat,+b: Nat) -> {W.greater(a,b) == Bool.not(Nat.is_le(a,b)) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ +i _: flips(Nat.cmp(1n+i,b))

def refused(+a: Nat,+s: Nat,+n: Nat,+u: Bool,+v: Bool,eu: {Nat.is_le(a,s) == u : Bool},ev: {Nat.is_le(s,n) == v : Bool}) ->
  {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(u),Bool.not(v)) : Bool}:
  %eu : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(_),Bool.not(v)) : Bool}
  %ev : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(Bool.not(Nat.is_le(a,s)),Bool.not(_)) : Bool}
  %over(a,s) : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(_,Bool.not(Nat.is_le(s,n))) : Bool}
  %over(s,n) : {Bool.or(W.greater(a,s),W.greater(s,n)) == Bool.or(W.greater(a,s),_) : Bool}
  {==}

# An ordered difference is exact, and leads back to the end.
def exact(a: Nat,s: Nat,p: A.Truth(Nat.is_le(a,s))) -> {S.difference(64n,s,a) == Nat.sub(s,a) : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+i 1n+j: exact(i,j,p)

def back(a: Nat,s: Nat,p: A.Truth(Nat.is_le(a,s))) -> {Nat.add(a,S.difference(64n,s,a)) == s : Nat}:
  match a s:
    case 0n 0n: {==}
    case 0n 1n+n: {==}
    case 1n+i 0n: match p:
    case 1n+ +i 1n+ +j: %back(i,j,p) : {1n+Nat.add(i,S.difference(64n,j,i)) == 1n+_ : Nat}
      {==}

def none(x: Nat,p: Z.Below(x,0n)) -> Empty:
  match x:
    case 0n: p
    case 1n+i: p

# A slice inside the text has exactly its length.
def taken(n: Nat,xs: List<&2,Nat>,p: G.Le(n,S.count(xs))) -> {S.count(S.take_bytes(n,xs)) == n : Nat}:
  match n xs:
    case 0n _: {==}
    case 1n+i Nil{}: Empty.absurd({S.count(S.take_bytes(1n+i,[])) == 1n+i : Nat},none(i,p))
    case 1n+ +i x <> +t: %taken(i,t,p) : {1n+S.count(S.take_bytes(i,t)) == 1n+_ : Nat}
      {==}

def cut(a: Nat,+n: Nat,xs: List<&2,Nat>,p: G.Le(Nat.add(a,n),S.count(xs))) -> {S.count(S.take_bytes(n,S.drop_bytes(a,xs))) == n : Nat}:
  match a xs:
    case 0n _: taken(n,xs,p)
    case 1n+ +i Nil{}: Empty.absurd({S.count(S.take_bytes(n,S.drop_bytes(1n+i,[]))) == n : Nat},none(Nat.add(i,n),p))
    case 1n+i x <> t: cut(i,n,t,p)

def truth(+b: Bool,eq: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},eq) : A.Truth(_)
  Unit{}

def least(+a: Nat,+b: Nat,+eq: {Nat.is_le(a,b) == True{} : Bool}) -> G.Le(a,b):
  Sm.at_most(a,b,truth(Nat.is_le(a,b),eq))

# The bounds of a path that lies inside the text.
def Fine(+text: List<&2,Nat>,+a: Nat,+b: Nat,+cap: Nat) -> Type:
  +n = size(a,b)
  {Nat.is_le(Nat.add(a,n),S.count(text)) == True{} : Bool} &
  ({Nat.is_le(n,cap) == True{} : Bool} & {S.count(path(text,a,n)) == n : Nat})

def fine(+text: List<&2,Nat>,+a: Nat,+b: Nat,+u: {Nat.is_le(a,S.sum(64n,a,b)) == True{} : Bool},+v: {Nat.is_le(S.sum(64n,a,b),S.count(text)) == True{} : Bool}) ->
  Fine(text,a,b,Nat.add(130n,S.count(text))):
  +s = S.sum(64n,a,b)
  +n = size(a,b)
  +c = S.count(text)
  +e = back(a,s,truth(Nat.is_le(a,s),u))
  +all = Nat.add(130n,c)
  (%Equal.sym(Nat,Nat.add(a,n),s,e) : {Nat.is_le(_,c) == True{} : Bool} v,
   Equal.sym(Bool,True{},Nat.is_le(n,all),M.allowed(n,all,
     G.chain(n,s,all,%e : G.Le(n,_) D.after_prefix(a,n),G.chain(s,c,all,least(s,c,v),D.after_prefix(130n,c))))),
   cut(a,n,text,%Equal.sym(Nat,Nat.add(a,n),s,e) : G.Le(_,c) least(s,c,v)))
