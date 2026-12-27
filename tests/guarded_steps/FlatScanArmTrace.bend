import Base
import ./FlatScanRule.bend as Z
import ./FrameGraph.bend as G
import ./FrameRows.bend as R
import ./FrameRule.bend as F
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailCount.bend as T
import ./TailRule.bend as K

# Recover the selected replies from the independent rule. Each query
# reads the element from its own input. The number of rows is preserved
# even when a nested query changes several memo fields.
def ImageReply(m: K.Mode,xs: K.Rows(),+ys: K.Rows(),k: Nat,b: Bool,a: K.Rows()) -> Type:
  {F.imaged(m,xs,ys,Z.element(ys,k)) == X.Flagged{b,a} : X.Reply}

def FixedReply(m: K.Mode,xs: K.Rows(),+ys: K.Rows(),k: Nat,b: Bool,a: K.Rows()) -> Type:
  {K.fixed(m,xs,ys,Z.element(ys,k)) == X.Flagged{b,a} : X.Reply}

def WidthReply(m: K.Mode,xs: K.Rows(),+ys: K.Rows(),k: Nat,w: Nat,a: K.Rows()) -> Type:
  {F.width(m,xs,ys,Z.element(ys,k)) == C.Width{w,a} : C.Reply}

def FrameReply(m: K.Mode,xs: K.Rows(),+ys: K.Rows(),k: Nat,w: Nat,a: K.Rows()) -> Type:
  {Z.frame(m,xs,ys,Z.element(ys,k)) == C.Width{w,a} : C.Reply}

def Same(ys: K.Rows(),zs: K.Rows()) -> Type:
  {S.rows(zs) == S.rows(ys) : Nat}

# On failure identify the first failed call. Keep the successful
# replies leading up to it, and no premises on the skipped children.
type Failure is Data:
  AtImage{}
  AtFixed{a: K.Rows()}
  AtWidth{a: K.Rows(),b: K.Rows()}
  AtFrame{a: K.Rows(),b: K.Rows(),c: K.Rows()}

def Reason(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,f: Failure) -> Type:
  match f:
    case AtImage{}:
      {F.imaged(m,xs,ys,Z.element(ys,k)) == X.Failed{} : X.Reply}
    case AtFixed{+a}:
      ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) &
      {K.fixed(m,xs,a,Z.element(a,k)) == X.Failed{} : X.Reply}
    case AtWidth{+a,+b}:
      ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) & FixedReply(m,xs,a,k,True{},b) & Same(ys,b) &
      {F.width(m,xs,b,Z.element(b,k)) == C.Failed{} : C.Reply}
    case AtFrame{+a,+b,+c}:
      ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) & FixedReply(m,xs,a,k,True{},b) & Same(ys,b) &
      WidthReply(m,xs,b,k,0n,c) & Same(ys,c) & {Z.frame(m,xs,c,Z.element(c,k)) == C.Failed{} : C.Reply}

def Trace(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,r: Z.Calls) -> Type:
  match r:
    case Z.Failed{}: (&f: Failure -> Reason(m,xs,ys,k,f))
    case Z.Image{+a}: ImageReply(m,xs,ys,k,True{},a) & Same(ys,a)
    case Z.Unfixed{+a,+b}: ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) & FixedReply(m,xs,a,k,False{},b) & Same(ys,b)
    case Z.Region{+a,+b,+w,+c}:
      ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) & FixedReply(m,xs,a,k,True{},b) & Same(ys,b) &
      WidthReply(m,xs,b,k,w,c) & Same(ys,c) & {Nat.is_ne(w,0n) == True{} : Bool}
    case Z.Frame{+a,+b,+c,w,+d}:
      ImageReply(m,xs,ys,k,False{},a) & Same(ys,a) & FixedReply(m,xs,a,k,True{},b) & Same(ys,b) &
      WidthReply(m,xs,b,k,0n,c) & Same(ys,c) & FrameReply(m,xs,c,k,w,d) & Same(ys,d)

def kept(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat) ->
  R.Kept(S.rows(ys),Z.frame(m,xs,ys,i)):
  +schedule = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +reply = F.run(schedule,m,F.Owner{},xs,ys,D.At{i},0n)
  R.allow(S.rows(ys),m,G.allowed(xs,ys,i),reply,R.frame(schedule,m,F.Owner{},xs,ys,D.At{i},0n))

def fourth(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+a: K.Rows(),+b: K.Rows(),+c: K.Rows(),+r: C.Reply,
           image: ImageReply(m,xs,ys,k,False{},a),one: Same(ys,a),
           fixed: FixedReply(m,xs,a,k,True{},b),two: Same(ys,b),
           width: WidthReply(m,xs,b,k,0n,c),three: Same(ys,c),
           frame: {Z.frame(m,xs,c,Z.element(c,k)) == r : C.Reply},
           count: R.Kept(S.rows(ys),r)) ->
  Trace(m,xs,ys,k,Z.framed(a,b,c,r)):
  match r:
    case C.Failed{}: (AtFrame{a,b,c},image,one,fixed,two,width,three,frame)
    case C.Width{w,d}: (image,one,fixed,two,width,three,frame,count)

def third(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+a: K.Rows(),+b: K.Rows(),+r: C.Reply,
          image: ImageReply(m,xs,ys,k,False{},a),one: Same(ys,a),
          fixed: FixedReply(m,xs,a,k,True{},b),two: Same(ys,b),
          width: {F.width(m,xs,b,Z.element(b,k)) == r : C.Reply},
          count: R.Kept(S.rows(ys),r)) ->
  Trace(m,xs,ys,k,Z.width(m,xs,k,a,b,r)):
  match r:
    case C.Failed{}: (AtWidth{a,b},image,one,fixed,two,width)
    case C.Width{1n+w,c}: (image,one,fixed,two,width,count,{==})
    case C.Width{0n,+c}:
      +i = Z.element(c,k)
      +v = Z.frame(m,xs,c,i)
      +len : {S.rows(c) == S.rows(ys) : Nat} = count
      fourth(m,xs,ys,k,a,b,c,v,image,one,fixed,two,width,len,{==},R.moved(S.rows(ys),c,v,len,kept(m,xs,c,i)))

def second(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+a: K.Rows(),+r: X.Reply,
           image: ImageReply(m,xs,ys,k,False{},a),one: Same(ys,a),
           fixed: {K.fixed(m,xs,a,Z.element(a,k)) == r : X.Reply},
           count: T.Count(S.rows(ys),r)) ->
  Trace(m,xs,ys,k,Z.fixed(m,xs,k,a,r)):
  match r:
    case X.Failed{}: (AtFixed{a},image,one,fixed)
    case X.Flagged{False{},b}: (image,one,fixed,count)
    case X.Flagged{True{},+b}:
      +i = Z.element(b,k)
      +v = F.width(m,xs,b,i)
      +len : {S.rows(b) == S.rows(ys) : Nat} = count
      third(m,xs,ys,k,a,b,v,image,one,fixed,len,{==},R.moved(S.rows(ys),b,v,len,R.width(m,xs,b,i)))

def first(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+r: X.Reply,
          image: {F.imaged(m,xs,ys,Z.element(ys,k)) == r : X.Reply},count: T.Count(S.rows(ys),r)) ->
  Trace(m,xs,ys,k,Z.image(m,xs,k,r)):
  match r:
    case X.Failed{}: (AtImage{},image)
    case X.Flagged{True{},a}: (image,count)
    case X.Flagged{False{},+a}:
      +i = Z.element(a,k)
      +len : {S.rows(a) == S.rows(ys) : Nat} = count
      second(m,xs,ys,k,a,K.fixed(m,xs,a,i),image,len,{==},T.fixed(S.rows(ys),m,xs,i)(a,len))

def calls(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat) ->
  Trace(m,xs,ys,k,Z.calls(m,xs,ys,k)):
  +i = Z.element(ys,k)
  first(m,xs,ys,k,F.imaged(m,xs,ys,i),{==},R.imaged(m,xs,ys,i))
