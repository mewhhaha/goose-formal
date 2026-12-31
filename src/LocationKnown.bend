import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DecimalWrite.bend as D
import ./Grid.bend as G
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationFuel.bend as Fu
import ./LocationLine.bend as Li
import ./LocationLoop.bend as Lo
import ./LocationPath.bend as P
import ./ReturnedSlice.bend as Sl
import ./LocationRest.bend as K
import ./LocationSign.bend as N
import ./LocationTrip.bend as Q
import ./SelectedFlow.bend as F
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def end(+a: Nat,+b: Nat) -> Nat: S.sum(64n,a,b)

# The value of a known location: its path, then the line and the column.
def spelled(+text: List<&2,Nat>,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+s: Nat,+p: Nat) -> S.Value:
  K.shown(xs,ys,Q.trip(1n+S.count(text),63n,text,1n,1n,s,B.extend(31n,32n,p)))

def placed(+text: List<&2,Nat>,+xs: List<&2,Nat>,+a: Nat,+b: Nat,+s: Nat,+p: Nat) -> S.Value:
  S.within(Nat.is_le(end(a,b),S.count(text)),S.within(Nat.is_le(a,end(a,b)),
    spelled(text,xs,P.path(text,a,Nat.sub(end(a,b),a)),s,p)))

def capacity(+text: List<&2,Nat>) -> Nat: Nat.add(130n,S.count(text))
def visits(+text: List<&2,Nat>) -> Nat: Nat.add(S.count(text),10n)

def rounds(c: Nat) -> {Nat.add(1n+Nat.add(c,10n),11n) == Nat.add(20n,2n+c) : Nat}:
  match c:
    case 0n: {==}
    case 1n+ +k: %rounds(k) : {1n+Nat.add(1n+Nat.add(k,10n),11n) == 1n+_ : Nat}
      {==}

# Everything after the path has been appended.
def after(+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+to: Nat,+p: Nat,+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,
          +ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,
          hp: O.Holds(ls,0n,Lo.program(q,d,hd,text,r)),out: O.Holds(ls,2n,O.out(ptr,xs,cap)),frame: O.Holds(ls,3n,W.Frame{0n}),
          token: O.Holds(ls,4n,K.token_row(to,p,k)),row: O.Holds(ls,5n,K.source_row(at,a,b,s)),room: Li.Free(ys,cap,44n)) ->
  {L.from(C.after(214n,L.line()),O.running(ls,O.state(xs,ys,cap,mem)),m,1n+visits(text)) == spelled(text,xs,ys,s,p) : S.Value}:
  +st = O.state(xs,ys,cap,mem)
  +n = visits(text)
  +e = B.extend(31n,32n,p)
  +f = O.running(ls,st)
  +g = O.running(K.counted(ls,s,p),st)
  Equal.trans(S.Value,L.from(C.after(214n,L.line()),f,m,1n+n),L.from(C.after(241n,L.line()),g,m,1n+n),spelled(text,xs,ys,s,p),
    L.forward(J.prefix(L.piece(214n,27n)),C.after(241n,L.line()),f,g,m,1n+n,K.prepares(ls,at,a,b,s,to,p,k,xs,ys,cap,mem,m,1n+n,token,row)),
    %Equal.sym(S.Value,Q.trip(1n+S.count(text),63n,text,1n,1n,s,e),Q.trip(1n+n,63n,text,1n,1n,s,e),Fu.enough(10n,63n,text,1n,1n,s,e)) :
      {L.from(C.after(241n,L.line()),g,m,1n+n) == K.shown(xs,ys,_) : S.Value}
    K.visited(n,K.counted(ls,s,p),q,d,hd,text,r,1n,1n,s,e,ptr,xs,ys,cap,mem,m,2n+S.count(text),rounds(S.count(text)),
      K.one(63n),K.one(63n),hp,{==},{==},{==},{==},out,frame,room))

def passed(+x: Bool,+y: Bool,+z: Bool,+w: Bool,+done: W.Flow,ex: {x == False{} : Bool},ey: {y == True{} : Bool},ez: {z == True{} : Bool},ew: {w == True{} : Bool}) ->
  {P.copied(x,y,z,w,done) == done : W.Flow}:
  %Equal.sym(Bool,x,False{},ex) : {P.copied(_,y,z,w,done) == done : W.Flow}
  %Equal.sym(Bool,y,True{},ey) : {P.copied(False{},_,z,w,done) == done : W.Flow}
  %Equal.sym(Bool,z,True{},ez) : {P.copied(False{},True{},_,w,done) == done : W.Flow}
  %Equal.sym(Bool,w,True{},ew) : {P.copied(False{},True{},True{},_,done) == done : W.Flow}
  {==}

def stopped(+x: Bool,+y: Bool,+z: Bool,+w: Bool,+done: W.Flow,ex: {x == True{} : Bool}) -> {P.copied(x,y,z,w,done) == W.Trap{} : W.Flow}:
  %Equal.sym(Bool,x,True{},ex) : {P.copied(_,y,z,w,done) == W.Trap{} : W.Flow}
  {==}

def Path(+text: List<&2,Nat>,+a: Nat,+b: Nat) -> List<&2,Nat>: P.path(text,a,P.size(a,b))

# A path of at most the whole text leaves the space for the rest.
def spare(+text: List<&2,Nat>,+ys: List<&2,Nat>,le: G.Le(S.count(ys),S.count(text))) -> Li.Free(ys,capacity(text),44n):
  +c = S.count(text)
  +y = S.count(ys)
  +all = capacity(text)
  R.smaller(Nat.add(y,44n),1n+all,
    %A.swap(44n,y) : Z.Below(_,1n+all)
    G.chain(Nat.add(44n,y),Nat.add(44n,c),all,G.left(44n,y,c,le),D.after_prefix(86n,Nat.add(44n,c))))

def Decided(+u: Bool,+v: Bool,+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+p: Nat,+text: List<&2,Nat>,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat) -> Type:
  {L.from(C.after(74n,L.line()),O.running(W.SetAt{5n,K.source_row(at,a,b,s),ls},P.fresh(xs,capacity(text),mem)),m,1n+visits(text)) ==
   S.within(v,S.within(u,spelled(text,xs,P.path(text,a,Nat.sub(end(a,b),a)),s,p))) : S.Value}

def dead(+u: Bool,+v: Bool,+x: S.Value,no: {Bool.or(Bool.not(u),Bool.not(v)) == True{} : Bool}) -> {S.Fault{} == S.within(v,S.within(u,x)) : S.Value}:
  match u v:
    case True{} True{}: Empty.absurd({S.Fault{} == x : S.Value},%Equal.sym(Bool,False{},True{},no) : A.Truth(_) Unit{})
    case False{} True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: {==}

# A path outside the text stops the compiled code like the source.
def refused(+u: Bool,+v: Bool,+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+p: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,
            +ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,
            hp: O.Holds(ls,0n,Lo.program(q,d,hd,text,r)),out: O.Holds(ls,2n,O.out(ptr,xs,capacity(text))),
            eu: {Nat.is_le(a,end(a,b)) == u : Bool},ev: {Nat.is_le(end(a,b),S.count(text)) == v : Bool},
            +no: {Bool.or(Bool.not(u),Bool.not(v)) == True{} : Bool}) ->
  Decided(u,v,ls,at,a,b,s,p,text,xs,mem,m):
  +cap = capacity(text)
  +c = S.count(text)
  +t = end(a,b)
  +n = P.size(a,b)
  +l5 : W.Locals = W.SetAt{5n,K.source_row(at,a,b,s),ls}
  +f = O.running(l5,P.fresh(xs,cap,mem))
  +x = Bool.or(W.greater(a,t),W.greater(t,c))
  +y = Nat.is_le(Nat.add(a,n),c)
  +z = Nat.is_le(n,cap)
  +w = Nat.is_le(S.count(P.path(text,a,n)),cap)
  +done = O.running(P.written(l5,d,hd,text,a,b,ptr,xs,cap),O.writing(xs,P.path(text,a,n),n,cap,mem))
  +tail = C.after(214n,L.line())
  +value = spelled(text,xs,P.path(text,a,Nat.sub(t,a)),s,p)
  Equal.trans(S.Value,L.from(C.after(74n,L.line()),f,m,1n+visits(text)),S.Fault{},S.within(v,S.within(u,value)),
    L.forward(J.prefix(L.piece(74n,140n)),tail,f,W.Trap{},m,1n+visits(text),
      Equal.trans(W.Flow,F.path(L.part(J.emit(J.prefix(L.piece(74n,140n)),W.End{}),f,m,1n+visits(text))),P.copied(x,y,z,w,done),W.Trap{},
        P.copies(ls,at,a,b,s,q,d,hd,text,r,ptr,xs,cap,mem,m,1n+visits(text),hp,out),
        stopped(x,y,z,w,done,Equal.trans(Bool,x,Bool.or(Bool.not(u),Bool.not(v)),True{},Sl.refused(a,t,c,u,v,eu,ev),no)))),
    dead(u,v,value,no))

# A path inside the text is appended, and the loop follows.
def inside(+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+to: Nat,+p: Nat,+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,
           +ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,
           +hp: O.Holds(ls,0n,Lo.program(q,d,hd,text,r)),+out: O.Holds(ls,2n,O.out(ptr,xs,capacity(text))),frame: O.Holds(ls,3n,W.Frame{0n}),
           token: O.Holds(ls,4n,K.token_row(to,p,k)),
           +eu: {Nat.is_le(a,end(a,b)) == True{} : Bool},+ev: {Nat.is_le(end(a,b),S.count(text)) == True{} : Bool}) ->
  Decided(True{},True{},ls,at,a,b,s,p,text,xs,mem,m):
  +cap = capacity(text)
  +c = S.count(text)
  +t = end(a,b)
  +n = P.size(a,b)
  +ys = P.path(text,a,n)
  +l5 : W.Locals = W.SetAt{5n,K.source_row(at,a,b,s),ls}
  +f = O.running(l5,P.fresh(xs,cap,mem))
  +x = Bool.or(W.greater(a,t),W.greater(t,c))
  +y = Nat.is_le(Nat.add(a,n),c)
  +z = Nat.is_le(n,cap)
  +w = Nat.is_le(S.count(ys),cap)
  +l6 = P.written(l5,d,hd,text,a,b,ptr,xs,cap)
  +done = O.running(l6,O.writing(xs,ys,n,cap,mem))
  +tail = C.after(214n,L.line())
  +limit : Nat = 1n+visits(text)
  +value = spelled(text,xs,P.path(text,a,Nat.sub(t,a)),s,p)
  +fy = P.ends(text,a,b,eu,ev)
  +len = P.length(text,a,n,fy)
  Equal.trans(S.Value,L.from(C.after(74n,L.line()),f,m,limit),L.from(tail,done,m,limit),value,
    L.forward(J.prefix(L.piece(74n,140n)),tail,f,done,m,limit,
      Equal.trans(W.Flow,F.path(L.part(J.emit(J.prefix(L.piece(74n,140n)),W.End{}),f,m,limit)),P.copied(x,y,z,w,done),done,
        P.copies(ls,at,a,b,s,q,d,hd,text,r,ptr,xs,cap,mem,m,limit,hp,out),
        passed(x,y,z,w,done,Sl.refused(a,t,c,True{},True{},eu,ev),fy,P.fitting(a,n,c,fy),
          %Equal.sym(Nat,S.count(ys),n,len) : {Nat.is_le(_,cap) == True{} : Bool} P.fitting(a,n,c,fy)))),
    %Sl.exact(a,t,Sl.truth(Nat.is_le(a,t),eu)) :
      {L.from(tail,done,m,limit) == spelled(text,xs,P.path(text,a,_),s,p) : S.Value}
    %len : {L.from(tail,O.running(l6,O.writing(xs,ys,_,cap,mem)),m,limit) == spelled(text,xs,ys,s,p) : S.Value}
    after(l6,at,a,b,s,to,p,k,q,d,hd,text,r,ptr,xs,ys,cap,mem,m,hp,out,frame,token,{==},
      spare(text,ys,%Equal.sym(Nat,S.count(ys),n,len) : G.Le(_,c) P.inner(a,n,c,fy))))

def known(+u: Bool,+v: Bool,+ls: W.Locals,+at: Nat,+a: Nat,+b: Nat,+s: Nat,+to: Nat,+p: Nat,+k: Nat,+q: Nat,+d: Nat,+hd: Nat,+text: List<&2,Nat>,+r: W.Slot,
          +ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,
          hp: O.Holds(ls,0n,Lo.program(q,d,hd,text,r)),out: O.Holds(ls,2n,O.out(ptr,xs,capacity(text))),frame: O.Holds(ls,3n,W.Frame{0n}),
          token: O.Holds(ls,4n,K.token_row(to,p,k)),
          +eu: {Nat.is_le(a,end(a,b)) == u : Bool},+ev: {Nat.is_le(end(a,b),S.count(text)) == v : Bool}) ->
  Decided(u,v,ls,at,a,b,s,p,text,xs,mem,m):
  match u v:
    case True{} True{}: inside(ls,at,a,b,s,to,p,k,q,d,hd,text,r,ptr,xs,mem,m,hp,out,frame,token,eu,ev)
    case False{} True{}: refused(False{},True{},ls,at,a,b,s,p,q,d,hd,text,r,ptr,xs,mem,m,hp,out,eu,ev,{==})
    case True{} False{}: refused(True{},False{},ls,at,a,b,s,p,q,d,hd,text,r,ptr,xs,mem,m,hp,out,eu,ev,{==})
    case False{} False{}: refused(False{},False{},ls,at,a,b,s,p,q,d,hd,text,r,ptr,xs,mem,m,hp,out,eu,ev,{==})
