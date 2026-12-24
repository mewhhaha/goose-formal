import Base
import ./FrameGraph.bend as G
import ./FrameMagnitude.bend as A
import ./FrameOutcome.bend as O
import ./FrameRule.bend as E
import ./GuardEntry.bend as J
import ./GuardRule.bend as VR
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as IT
import ./LayoutSchedule.bend as LS
import ./WidthEffect.bend as Q
import ./RegionCache.bend as C
import ./RegionGraph.bend as RG
import ./RegionGraphFrame.bend as T
import ./RegionGraphOutcome.bend as RO
import ./RegionGraphPreserve.bend as GP
import ./RegionGraphRun.bend as N
import ./RegionGraphTotal.bend as RT
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./RunRule.bend as RR
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./StorageRule.bend as F
import ./TailAnswer.bend as TA
import ./TailGraph.bend as TG
import ./TailHistory.bend as P
import ./TailLater.bend as TL
import ./TailRule.bend as K
import ./TailSafety.bend as Y
import ./TailTotal.bend as V

# The four queries that a frame needs, each on the table that the one
# before it returned. All of them were admitted for the first table.
def pictured(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+r: X.Reply,
             same: {X.run(S.Exact{},xs,zs,i) == r : X.Reply},done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),good: IT.Success(r)) ->
  V.Good(xs,ys,r):
  match r:
    case X.Failed{}: good
    case X.Flagged{+b,+ts}: (T.Image{log,i},T.after(xs,ys,zs,log,i,b,ts,done,same),safe)

def imaged(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {RG.call(xs,ys,i) == True{} : Bool}) ->
  V.Good(xs,ys,E.imaged(K.Checked{},xs,zs,i)):
  +r = X.run(S.Exact{},xs,zs,i)
  +now = V.moved(RG.call(xs,zs,i),RG.call(xs,ys,i),GP.call(xs,ys,zs,log,i,done,safe),ok)
  V.only(xs,ys,RG.call(xs,zs,i),r,now,pictured(xs,ys,zs,log,i,r,{==},done,safe,
    IT.total(xs,zs,i,(%Equal.sym(Bool,RG.call(xs,zs,i),True{},now) : {Bool.or(X.outside(i,zs),_) == True{} : Bool} V.later(X.outside(i,zs))))))

# Mode 4 stops before the image query, and so does any other kind.
def Element(+xs: K.Rows(),+ys: K.Rows(),+i: Nat) -> Data:
  {Bool.or(Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n),Y.opens(S.cell(S.row_at(ys,i),9n),TG.image(xs,ys,S.cell(S.row_at(ys,i),1n)))) == True{} : Bool}

def element(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: Element(xs,ys,i)) -> Element(xs,zs,i):
  +old = S.row_at(ys,i)
  +new = S.row_at(zs,i)
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    {Bool.or(Nat.is_ne(_,5n),Y.opens(S.cell(new,9n),TG.image(xs,zs,S.cell(new,1n)))) == True{} : Bool}
  TL.sign(Nat.is_ne(S.cell(old,0n),5n),Y.opens(S.cell(old,9n),TG.image(xs,ys,S.cell(old,1n))),
    Y.opens(S.cell(new,9n),TG.image(xs,zs,S.cell(new,1n))),+x => Y.reference(xs,ys,zs,log,i,done,safe,x),ok)

def refused(+a: Bool,+v: S.Value) -> {J.either(S.bit(a),J.both(S.bit(True{}),J.either(S.bit(True{}),v))) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def admits(+xs: K.Rows(),+zs: K.Rows(),+k: Nat,+b: Bool,test: {Nat.is_ne(S.cell(S.row_at(zs,k),0n),5n) == b : Bool},
           +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
           +ok: {Bool.or(b,Y.opens(S.cell(S.row_at(zs,k),9n),TG.image(xs,zs,S.cell(S.row_at(zs,k),1n)))) == True{} : Bool}) ->
  {K.admits(xs,zs,k) == S.bit(True{}) : S.Value}:
  match b:
    case False{}: V.admits(xs,zs,k,inside,ok)
    case True{}:
      +row = S.row_at(zs,k)
      +a = Cmp.is_lt(Z.compare(k,0n))
      +v = J.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),J.require(xs,zs,S.cell(row,1n)))
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(zs)),True{},inside) :
        {J.either(S.bit(a),J.both(S.bit(_),J.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),v))) == S.bit(True{}) : S.Value}
      %Equal.sym(Bool,Nat.is_ne(S.cell(row,0n),5n),True{},test) :
        {J.either(S.bit(a),J.both(S.bit(True{}),J.either(S.bit(_),v))) == S.bit(True{}) : S.Value}
      refused(a,v)

def selfrun(+xs: K.Rows(),+zs: K.Rows(),+k: Nat,+b: Bool,test: {Nat.is_ne(S.cell(S.row_at(zs,k),0n),5n) == b : Bool},
            +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
            +ok: {Bool.or(b,Y.opens(S.cell(S.row_at(zs,k),9n),TG.image(xs,zs,S.cell(S.row_at(zs,k),1n)))) == True{} : Bool}) ->
  IT.Success(RR.run(S.Exact{},xs,zs,k)):
  match b:
    case False{}: V.selfrun(xs,zs,k,inside,ok)
    case True{}:
      +row = S.row_at(zs,k)
      +no : X.Reply = X.Flagged{False{},zs}
      +r = Bool.pick(X.Reply,Nat.is_ne(S.cell(row,9n),3n),no,VR.run(S.Exact{},xs,zs,S.cell(row,1n)))
      +w = Bool.pick(X.Reply,Nat.is_ne(S.cell(row,0n),5n),no,r)
      V.split(Cmp.is_lt(Z.compare(k,0n)),no,Bool.pick(X.Reply,Nat.is_lt(k,S.rows(zs)),w,X.Failed{}),+a => Unit{},
        +a => %Equal.sym(Bool,Nat.is_lt(k,S.rows(zs)),True{},inside) : IT.Success(Bool.pick(X.Reply,_,w,X.Failed{}))
          %Equal.sym(Bool,Nat.is_ne(S.cell(row,0n),5n),True{},test) : IT.Success(Bool.pick(X.Reply,_,no,r)) Unit{})

def repeated(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
             +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+ok: Element(xs,ys,i)) ->
  V.Good(xs,ys,K.self(K.Checked{},xs,zs,i)):
  +r = RR.run(S.Exact{},xs,zs,i)
  +b = Nat.is_ne(S.cell(S.row_at(zs,i),0n),5n)
  +now = element(xs,ys,zs,log,i,done,safe,ok)
  +in = Y.live(xs,ys,zs,log,i,done,safe,inside)
  V.permitted(xs,ys,K.admits(xs,zs,i),r,admits(xs,zs,i,b,{==},in,now),
    V.asked(xs,ys,zs,log,Q.Run{i},r,{==},{==},selfrun(xs,zs,i,b,{==},in,now),done,safe))

def tailed(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {TG.allowed(xs,ys,i) == True{} : Bool}) ->
  V.Good(xs,ys,E.tailed(K.Checked{},xs,zs,i)):
  V.only(xs,ys,TG.allowed(xs,zs,i),K.run(1n+S.rows(zs),K.Checked{},xs,zs,i),TL.allowed(xs,ys,zs,log,i,done,safe,ok),
    %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) : V.Good(xs,ys,K.run(1n+_,K.Checked{},xs,zs,i))
    Y.run(1n+S.rows(ys),xs,ys)(zs,log,i,done,safe,ok))

def guarded(+e: Bool,+b: Bool,+r: X.Reply,good: Y.Truthful(e,r)) -> Y.Truthful(e,Bool.pick(X.Reply,b,r,X.Failed{})):
  match b:
    case True{}: good
    case False{}: {==}

def truth(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
          +ok: {Bool.or(Bool.not(G.answered(ys,i)),G.ends(xs,S.row_at(ys,i))) == True{} : Bool}) ->
  Y.Truthful(G.ends(xs,S.row_at(ys,i)),E.tailed(K.Checked{},xs,zs,i)):
  guarded(G.ends(xs,S.row_at(ys,i)),TG.allowed(xs,zs,i),K.run(1n+S.rows(zs),K.Checked{},xs,zs,i),
    TA.answer(S.rows(zs),xs,ys,zs,log,i,done,safe,ok))

def widened(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+n: Nat,+m: Nat,+v: Nat,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+fit: A.Fits(n,m),+small: A.Small(Nat.add(m,8n))) ->
  O.Outcome(xs,ys,Nat.add(m,8n),E.region(S.Exact{},n,C.Width{v,zs})):
  O.pick(xs,ys,Nat.add(m,8n),Cmp.is_gt(Z.compare(v,0n)),E.plus(S.Exact{},n,8n,zs),C.Width{n,zs},
    +yes => O.plus(xs,ys,zs,log,n,8n,m,8n,fit,M.fit(8n,8n,Unit{},Unit{}),small,done,safe),
    +no => (log,M.grow(n,m,Nat.add(m,8n),fit,O.before(m,8n)),done,safe))

# An enum adds one pointer when it owns a region.
def region(+xs: K.Rows(),+ys: K.Rows(),+n: Nat,+m: Nat,+w: Nat,+r: C.Reply,+fit: A.Fits(n,m),+small: A.Small(Nat.add(m,8n)),
           good: RO.Outcome(xs,ys,w,r)) -> O.Outcome(xs,ys,Nat.add(m,8n),E.region(S.Exact{},n,r)):
  match r:
    case C.Failed{}: good
    case C.Width{+v,+zs}:
      (+log,own,+done,safe) = good
      widened(xs,ys,zs,log,n,m,v,done,safe,fit,small)

def width(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+i: Nat,+n: Nat,+m: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {TG.width(xs,ys,i) == True{} : Bool},
          +fit: A.Fits(n,m),+small: A.Small(Nat.add(m,8n))) -> O.Outcome(xs,ys,Nat.add(m,8n),E.region(S.Exact{},n,E.width(K.Checked{},xs,zs,i))):
  +s = F.plan(xs,ys)
  +w = RG.weight(s,1n,xs,ys,D.At{i})
  +a = RG.valid(s,1n,xs,ys,D.At{i})
  +b = Bool.not(Z.high(31n,w))
  %Equal.sym(Bool,RG.allowed(xs,zs,i),True{},V.certified(xs,ys,zs,log,i,done,safe,ok)) :
    O.Outcome(xs,ys,Nat.add(m,8n),E.region(S.Exact{},n,Bool.pick(C.Reply,_,R.run(S.schedule(1n+S.rows(zs),1n+S.rows(xs)),S.Exact{},1n,xs,zs,D.At{i},0n),C.Failed{})))
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) :
    O.Outcome(xs,ys,Nat.add(m,8n),E.region(S.Exact{},n,R.run(S.schedule(1n+_,1n+S.rows(xs)),S.Exact{},1n,xs,zs,D.At{i},0n)))
  region(xs,ys,n,m,w,R.run(s,S.Exact{},1n,xs,zs,D.At{i},0n),fit,small,
    N.run(s,True{},xs,ys,LS.schedule(1n+S.rows(ys),1n+S.rows(xs)))(zs,log,i,done,safe,U.left(a,b,ok),RT.small(Z.high(31n,w),U.right(a,b,ok))))
