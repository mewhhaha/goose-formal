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
