import Base
import ./Bounds.bend as AR
import ./FrameGraph.bend as G
import ./FrameMagnitude.bend as A
import ./FrameOutcome.bend as O
import ./FrameRule.bend as E
import ./Grid.bend as L
import ./RegionCache.bend as C
import ./RegionGraphFrame.bend as T
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./TailHistory.bend as P
import ./TailRule.bend as K
import ./TailSafety.bend as Y
import ./TailTotal.bend as V

def skips(g: E.Group) -> Bool:
  match g:
    case E.Owner{}: True{}
    case E.Record{}: True{}
    case E.Items{}: False{}
    case E.Payloads{}: False{}

# A field without a type is allowed where the loop asks for its frame first.
def loosens(g: E.Group) -> Bool:
  match g:
    case E.Owner{}: True{}
    case E.Record{}: False{}
    case E.Items{}: False{}
    case E.Payloads{}: True{}

def Queries(+sub: S.Schedule,+xs: K.Rows(),+ys: K.Rows()) -> Type:
  @+zs: K.Rows() -> @+log: T.Trace -> @+k: Nat -> @+done: T.Done(xs,ys,zs,log) -> @+safe: T.Safe(xs,ys,log) ->
  @+ok: {G.query(sub,xs,ys,k) == True{} : Bool} -> @+small: A.Small(G.score(sub,xs,ys,k)) ->
  O.Outcome(xs,ys,G.score(sub,xs,ys,k),E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n))

def Fields(+s: S.Schedule,+xs: K.Rows(),+ys: K.Rows()) -> Type:
  @+g: E.Group -> @+zs: K.Rows() -> @+log: T.Trace -> @+at: D.Cursor -> @+acc: Nat -> @+a: Nat ->
  @+done: T.Done(xs,ys,zs,log) -> @+safe: T.Safe(xs,ys,log) -> @+ok: {G.valid(s,skips(g),loosens(g),xs,ys,at) == True{} : Bool} ->
  @+fit: A.Fits(acc,a) -> @+small: A.Small(Nat.add(a,G.weight(s,skips(g),xs,ys,at))) ->
  O.Outcome(xs,ys,Nat.add(a,G.weight(s,skips(g),xs,ys,at)),E.run(s,K.Checked{},g,xs,zs,at,acc))

# The size of a field, its frame, and ten bytes for an encoded integer.
def charge(+ys: K.Rows(),+k: Nat,n: Nat) -> Nat:
  Nat.add(10n,Nat.add(S.frame_size(S.cell(S.row_at(ys,k),7n)),n))

def frame(+ys: K.Rows(),+k: Nat,+n: Nat) -> L.Le(n,charge(ys,k,n)):
  +c = S.frame_size(S.cell(S.row_at(ys,k),7n))
  L.chain(n,Nat.add(c,n),charge(ys,k,n),O.behind(c,n),O.behind(10n,Nat.add(c,n)))

def inside(+ys: K.Rows(),+k: Nat,ok: {G.inside(True{},ys,k) == True{} : Bool},sign: {D.nonnegative(k) == True{} : Bool}) ->
  {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}:
  V.either(Cmp.is_lt(Z.compare(k,0n)),Nat.is_lt(k,S.rows(ys)),ok,Y.negative(Z.compare(k,0n),sign))

def part(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+n: Nat,+b: Bool,sign: {D.nonnegative(k) == b : Bool},+c: Bool,+r: C.Reply,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.inside(True{},ys,k) == True{} : Bool},
         ten: L.Le(10n,n),good: O.Outcome(xs,ys,n,r)) ->
  O.Outcome(xs,ys,n,Bool.pick(C.Reply,b,Bool.pick(C.Reply,Nat.is_lt(k,S.rows(zs)),Bool.pick(C.Reply,c,C.Width{10n,zs},r),C.Failed{}),r)):
  match b c:
    case False{} _: good
    case True{} True{}:
      O.only(xs,ys,n,Nat.is_lt(k,S.rows(zs)),C.Width{10n,zs},Y.live(xs,ys,zs,log,k,done,safe,inside(ys,k,ok,sign)),
        (log,M.fit(10n,n,Unit{},ten),done,safe))
    case True{} False{}:
      O.only(xs,ys,n,Nat.is_lt(k,S.rows(zs)),r,Y.live(xs,ys,zs,log,k,done,safe,inside(ys,k,ok,sign)),good)

def component(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+n: Nat,+r: C.Reply,
              +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.inside(True{},ys,k) == True{} : Bool},
              good: O.Outcome(xs,ys,n,r)) -> O.Outcome(xs,ys,charge(ys,k,n),E.component(zs,k,r)):
  +most = charge(ys,k,n)
  part(xs,ys,zs,log,k,most,D.nonnegative(k),{==},E.encoded(S.row_at(zs,k)),r,done,safe,ok,O.before(10n,Nat.add(S.frame_size(S.cell(S.row_at(ys,k),7n)),n)),
    O.raised(xs,ys,n,most,r,frame(ys,k,n),good))

def item(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+acc: Nat,+a: Nat,+n: Nat,+r: C.Reply,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
         +fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,charge(ys,k,n))),good: O.Outcome(xs,ys,n,r)) ->
  O.Outcome(xs,ys,Nat.add(a,charge(ys,k,n)),E.item(S.Exact{},zs,k,acc,r)):
  +c = charge(ys,k,n)
  +eight = M.fit(8n,c,Unit{},L.chain(8n,10n,c,Unit{},O.before(10n,Nat.add(S.frame_size(S.cell(S.row_at(ys,k),7n)),n))))
  O.only(xs,ys,Nat.add(a,c),Nat.is_lt(k,S.rows(zs)),Bool.pick(C.Reply,E.pointer(S.row_at(zs,k)),E.plus(S.Exact{},acc,8n,zs),E.add(S.Exact{},acc,r)),
    Y.live(xs,ys,zs,log,k,done,safe,ok),
    O.pick(xs,ys,Nat.add(a,c),E.pointer(S.row_at(zs,k)),E.plus(S.Exact{},acc,8n,zs),E.add(S.Exact{},acc,r),
      +yes => O.plus(xs,ys,zs,log,acc,8n,a,c,fit,eight,small,done,safe),
      +no => O.add(xs,ys,acc,a,c,r,fit,small,O.raised(xs,ys,n,c,r,frame(ys,k,n),good))))

def covers(+ys: K.Rows(),+k: Nat,+n: Nat) -> L.Le(Nat.add(n,S.frame_size(S.cell(S.row_at(ys,k),7n))),charge(ys,k,n)):
  +z = S.frame_size(S.cell(S.row_at(ys,k),7n))
  %AR.swap(z,n) : L.Le(_,charge(ys,k,n))
  O.behind(10n,Nat.add(z,n))

# The size of the field is the one that the first table holds.
def swap(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+acc: Nat,+a: Nat,+n: Nat,+w: Nat,+own: A.Fits(w,n),
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
         +fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,charge(ys,k,n)))) ->
  O.Outcome(xs,ys,Nat.add(a,charge(ys,k,n)),E.exchange(S.Exact{},k,acc,C.Width{w,zs})):
  +old = S.cell(S.row_at(ys,k),7n)
  +z = S.frame_size(old)
  +c = charge(ys,k,n)
  +m = Nat.add(n,z)
  +tight = O.within(a,m,c,small,covers(ys,k,n))
  +narrow = A.down(m,Nat.add(a,m),O.behind(a,m),tight)
  +size = O.word(old,z,N.self(z),A.down(z,m,O.behind(n,z),narrow))
  %Equal.sym(Nat,S.cell(S.row_at(zs,k),7n),old,P.cell(xs,ys,zs,log,k,7n,done,safe,{==},{==})) :
    O.Outcome(xs,ys,Nat.add(a,c),Bool.pick(C.Reply,Nat.is_lt(k,S.rows(zs)),
      E.add(S.Exact{},acc,R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(w),S.word(_)),zs)),C.Failed{}))
  O.only(xs,ys,Nat.add(a,c),Nat.is_lt(k,S.rows(zs)),E.add(S.Exact{},acc,R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(w),S.word(old)),zs)),
    Y.live(xs,ys,zs,log,k,done,safe,ok),
    O.raised(xs,ys,Nat.add(a,m),Nat.add(a,c),E.add(S.Exact{},acc,R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(w),S.word(old)),zs)),L.left(a,m,c,covers(ys,k,n)),
      O.add(xs,ys,acc,a,m,R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(w),S.word(old)),zs),fit,tight,
        O.minus(xs,ys,zs,log,w,old,n,z,own,size,narrow,done,safe))))

def exchange(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+acc: Nat,+a: Nat,+n: Nat,+r: C.Reply,
             +ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},+fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,charge(ys,k,n))),
             good: O.Outcome(xs,ys,n,r)) -> O.Outcome(xs,ys,Nat.add(a,charge(ys,k,n)),E.exchange(S.Exact{},k,acc,r)):
  match r:
    case C.Failed{}: good
    case C.Width{+w,+zs}:
      (+log,+own,+done,safe) = good
      swap(xs,ys,zs,log,k,acc,a,n,w,own,done,safe,ok,fit,small)

def combine(+g: E.Group,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+acc: Nat,+a: Nat,+n: Nat,+r: C.Reply,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.inside(loosens(g),ys,k) == True{} : Bool},
            +fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,charge(ys,k,n))),good: O.Outcome(xs,ys,n,r)) ->
  O.Outcome(xs,ys,Nat.add(a,charge(ys,k,n)),E.combine(S.Exact{},g,zs,k,acc,r)):
  match g:
    case E.Owner{}: O.add(xs,ys,acc,a,charge(ys,k,n),E.component(zs,k,r),fit,small,component(xs,ys,zs,log,k,n,r,done,safe,ok,good))
    case E.Record{}: exchange(xs,ys,k,acc,a,n,r,ok,fit,small,good)
    case E.Items{}: item(xs,ys,zs,log,k,acc,a,n,r,done,safe,ok,fit,small,good)
    case E.Payloads{}:
      O.raised(xs,ys,Nat.add(a,n),Nat.add(a,charge(ys,k,n)),E.largest(acc,r),L.left(a,n,charge(ys,k,n),frame(ys,k,n)),
        O.largest(xs,ys,acc,a,n,r,fit,good))
