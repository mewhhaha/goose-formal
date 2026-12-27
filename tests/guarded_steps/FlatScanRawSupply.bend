import Base
import ./FlatScanCalls.bend as C
import ./FlatScanPath.bend as P
import ./FlatScanRawAnswers.bend as A
import ./FlatScanRawInvoke.bend as Q
import ./FlatScanRawSwitch.bend as B
import ./FlatScanRawVisit.bend as V
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def Four(c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+n: Nat) -> Type:
  match c:
    case C.Bodies{im,fx,wd,fr}:
      A.ImageAnswer(im,a,mode,xs,ls,j,m,n) & A.FixedAnswer(fx,a,mode,xs,ls,j,m,n) &
      A.WidthAnswer(wd,a,mode,xs,ls,j,m,n) & A.FrameAnswer(fr,a,mode,xs,ls,j,m,n)

def Queries(c: C.Code,a: R.ABI,mode: K.Mode,xs: K.Rows(),m: Nat,n: Nat) -> Type:
  @+ls: W.Locals -> @+j: Nat -> @+base: {W.shared(ls) == W.BaseLocals{} : W.Locals} ->
    Four(c,a,mode,xs,ls,j,m,n)

def execute(+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),
            +ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
            live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),same: A.Count(a,ys),calls: Four(c,a,mode,xs,ls,j,m,n)) ->
  T.Turn(B.active(C.ops(c),a,xs,ys,ls,j,m,n),P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,Z.Reference{})):
  match c:
    case C.Bodies{+im,+fx,+wd,+fr}:
      (first,second,third,fourth) = calls
      Q.execute(im,fx,wd,fr,a,mode,xs,ys,ls,i,j,b,m,n,live,same,first,second,third,fourth)

def answer(+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),
           +ls: W.Locals,+i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,
           live: T.Live(ls,P.owner(a,xs),i,j,b,True{}),same: A.Count(a,ys),calls: Queries(c,a,mode,xs,m,n)) ->
  T.Turn(B.active(C.ops(c),a,xs,ys,ls,j,m,n),P.owner(a,xs),i,Z.select(mode,xs,ys,j,b,Z.Reference{})):
  (owner,key,cur,flag,ok,alias,rest) = live
  +base : {W.shared(ls) == W.BaseLocals{} : W.Locals} = rest
  execute(c,a,mode,xs,ys,ls,i,j,b,m,n,(owner,key,cur,flag,ok,alias,base),same,calls(ls,j,base))

# A later field is irrelevant after a trap or break. A reference
# needs the four call contracts, consumed only on the selected paths.
def Required(c: C.Code,a: R.ABI,mode: K.Mode,xs: K.Rows(),m: Nat,n: Nat,r: Z.Route) -> Type:
  match r:
    case Z.Reference{}: Queries(c,a,mode,xs,m,n)
    case _: Unit

def asked(+c: C.Code,+a: R.ABI,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),
          +i: Nat,+j: Nat,+b: Bool,+m: Nat,+n: Nat,+r: Z.Route,
          same: A.Count(a,ys),calls: Required(c,a,mode,xs,m,n,r)) ->
  V.Requested(C.ops(c),a,mode,xs,ys,i,j,b,m,n,r):
  match r:
    case Z.Reference{}: +ls => live => answer(c,a,mode,xs,ys,ls,i,j,b,m,n,live,same,calls)
    case Z.EndScan{}: Unit{}
    case Z.Invalid{}: Unit{}
    case Z.Skip{}: Unit{}
    case Z.Stop{}: Unit{}
