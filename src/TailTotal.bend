import Base
import ./GuardEntry.bend as J
import ./GuardRule.bend as VR
import ./GuardTotal.bend as V
import ./ImageGraph.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as M
import ./LayoutSchedule.bend as L
import ./WidthEffect.bend as Q
import ./RegionCache.bend as C
import ./RegionGraph.bend as E
import ./RegionGraphFrame.bend as T
import ./RegionGraphLater.bend as GL
import ./RegionGraphOutcome.bend as O
import ./RegionGraphPreserve.bend as GP
import ./RegionGraphRows.bend as GR
import ./RegionGraphRun.bend as N
import ./RegionGraphTotal.bend as Y
import ./RegionMagnitude.bend as RM
import ./RegionRule.bend as YR
import ./RelativeRule.bend as RL
import ./RelativeTotal.bend as RT
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeSafety.bend as B
import ./SizeTotal.bend as K
import ./StageRule.bend as W
import ./StorageGraph.bend as H
import ./StorageRule.bend as F
import ./StorageTotal.bend as ST
import ./TailGraph.bend as G
import ./TailHistory.bend as P
import ./TailRule.bend as U

# A successful step names the history that led to its table.
def Good(+xs: U.Rows(),+ys: U.Rows(),r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Empty
    case X.Flagged{_,zs}: &log:T.Trace -> T.Done(xs,ys,zs,log) & T.Safe(xs,ys,log)

def Next(+xs: U.Rows(),+ys: U.Rows(),-f: @+zs: U.Rows() -> X.Reply) -> Type:
  @+zs: U.Rows() -> @+log: T.Trace -> @+done: T.Done(xs,ys,zs,log) -> @+safe: T.Safe(xs,ys,log) -> Good(xs,ys,f(zs))

def also(+xs: U.Rows(),+ys: U.Rows(),+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
         ok: Good(xs,ys,r),y: Next(xs,ys,yes),n: Next(xs,ys,no)) -> Good(xs,ys,U.also(r,yes,no)):
  match r:
    case X.Failed{}: ok
    case X.Flagged{True{},+zs}:
      (log,done,safe) = ok
      y(zs,log,done,safe)
    case X.Flagged{False{},+zs}:
      (log,done,safe) = ok
      n(zs,log,done,safe)

def keep(+xs: U.Rows(),+ys: U.Rows(),+b: Bool) -> Next(xs,ys,U.keep(b)):
  +zs => +log => done => safe => (log,done,safe)

def pick(+xs: U.Rows(),+ys: U.Rows(),+b: Bool,+x: X.Reply,+y: X.Reply,
         yes: @+ok: {b == True{} : Bool} -> Good(xs,ys,x),no: @+ok: {b == False{} : Bool} -> Good(xs,ys,y)) ->
  Good(xs,ys,Bool.pick(X.Reply,b,x,y)):
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def only(+xs: U.Rows(),+ys: U.Rows(),+b: Bool,+x: X.Reply,ok: {b == True{} : Bool},good: Good(xs,ys,x)) ->
  Good(xs,ys,Bool.pick(X.Reply,b,x,X.Failed{})):
  %Equal.sym(Bool,b,True{},ok) : Good(xs,ys,Bool.pick(X.Reply,_,x,X.Failed{}))
  good

def asked(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+op: Q.Query,+r: X.Reply,
          same: {Q.apply(op,xs,zs) == Q.table(zs,r) : U.Rows()},+free: {T.allows(op,xs,ys) == True{} : Bool},good: M.Success(r),
          done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) -> Good(xs,ys,r):
  match r:
    case X.Failed{}: good
    case X.Flagged{_,+ts}:
      (T.Query{log,op},Equal.trans(U.Rows(),T.apply(xs,ys,T.Query{log,op}),Q.apply(op,xs,zs),ts,
        T.queried(xs,ys,zs,log,op,done),same),(%Equal.sym(Bool,T.allows(op,xs,ys),True{},free) : {Bool.and(_,T.safe(xs,ys,log)) == True{} : Bool} safe))

def moved(+a: Bool,+b: Bool,same: {a == b : Bool},ok: {b == True{} : Bool}) -> {a == True{} : Bool}:
  Equal.trans(Bool,a,b,True{},same,ok)

def fixed(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),ok: {H.allowed(xs,ys,k) == True{} : Bool}) ->
  Good(xs,ys,U.fixed(U.Checked{},xs,zs,k)):
  +r = F.run(F.plan(xs,zs),S.Exact{},xs,zs,D.At{k})
  +now = moved(H.allowed(xs,zs,k),H.allowed(xs,ys,k),P.storage(xs,ys,zs,log,k,done,safe),ok)
  only(xs,ys,H.allowed(xs,zs,k),r,now,asked(xs,ys,zs,log,Q.Fixed{k},r,{==},{==},ST.total(xs,zs,k,now),done,safe))

def relative(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
             +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),ok: {H.allowed(xs,ys,k) == True{} : Bool}) ->
  Good(xs,ys,U.relative(U.Checked{},xs,zs,k)):
  +r = RL.run(F.plan(xs,zs),True{},S.Exact{},False{},xs,zs,D.At{k})
  +now = moved(H.allowed(xs,zs,k),H.allowed(xs,ys,k),P.storage(xs,ys,zs,log,k,done,safe),ok)
  only(xs,ys,H.allowed(xs,zs,k),r,now,asked(xs,ys,zs,log,Q.Relative{k},r,{==},{==},RT.total(True{},xs,zs,k,now),done,safe))

def weighed(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,+r: D.Reply,
            same: {X.classify(xs,zs,k,S.Exact{}) == r : D.Reply},good: K.Good(r),
            done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) -> Good(xs,ys,U.heavy(r)):
  match r:
    case D.Failed{}: good
    case D.Sized{_,+ts}:
      +op : Q.Query = Q.Size{k}
      (T.Query{log,op},Equal.trans(U.Rows(),T.apply(xs,ys,T.Query{log,op}),Q.apply(op,xs,zs),ts,
        T.queried(xs,ys,zs,log,op,done),
        (%same : {Q.apply(op,xs,zs) == Q.sized(zs,_) : U.Rows()} {==})),safe)

def size(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),ok: {A.allowed(xs,ys,k) == True{} : Bool}) ->
  Good(xs,ys,U.size(U.Checked{},xs,zs,k)):
  +r = X.classify(xs,zs,k,S.Exact{})
  +now = moved(A.allowed(xs,zs,k),A.allowed(xs,ys,k),P.layout(xs,ys,zs,log,k,done,safe),ok)
  only(xs,ys,A.allowed(xs,zs,k),U.heavy(r),now,
    weighed(xs,ys,zs,log,k,r,{==},B.total(F.plan(xs,zs),xs)(zs,D.At{k},D.Class0{},now),done,safe))

def zero(+xs: U.Rows(),+ys: U.Rows(),+n: Nat,+r: C.Reply,ok: O.Outcome(xs,ys,n,r)) -> Good(xs,ys,U.zero(r)):
  match r:
    case C.Failed{}: ok
    case C.Width{w,zs}:
      (log,fit,done,safe) = ok
      (log,done,safe)

def later(+b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def joint(+a: Bool,+b: Bool,ok: {a == True{} : Bool}) -> {Bool.and(a,Bool.or(b,True{})) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},ok) : {Bool.and(_,Bool.or(b,True{})) == True{} : Bool}
  later(b)

# The width query is certified against the starting table, whatever the
# earlier queries stored since.
def certified(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
              +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.width(xs,ys,k) == True{} : Bool}) ->
  {E.allowed(xs,zs,k) == True{} : Bool}:
  +s = F.plan(xs,ys)
  +old = E.valid(s,1n,xs,ys,D.At{k})
  +n = E.weight(s,1n,xs,ys,D.At{k})
  +m = E.weight(s,1n,xs,zs,D.At{k})
  +left = K.left(old,Bool.not(Z.high(31n,n)),ok)
  +low = Y.small(Z.high(31n,n),K.right(old,Bool.not(Z.high(31n,n)),ok))
  +hit = Bool.and(S.region_hit(E.memo(),S.row_at(zs,k),k),Bool.not(Z.high(32n,S.region_raw(E.memo(),S.row_at(zs,k)))))
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) :
    {Bool.and(E.valid(S.schedule(1n+_,1n+S.rows(xs)),1n,xs,zs,D.At{k}),
      Bool.or(hit,Bool.not(Z.high(31n,E.weight(S.schedule(1n+_,1n+S.rows(xs)),1n,xs,zs,D.At{k}))))) == True{} : Bool}
  %Equal.sym(Bool,Z.high(31n,m),False{},RM.limit(31n,m,n,
      GL.weight(s,True{},1n,xs,ys,zs,log,D.At{k},done,safe,L.schedule(1n+S.rows(ys),1n+S.rows(xs)),left),low)) :
    {Bool.and(E.valid(s,1n,xs,zs,D.At{k}),Bool.or(hit,Bool.not(_))) == True{} : Bool}
  joint(E.valid(s,1n,xs,zs,D.At{k}),hit,
    moved(E.valid(s,1n,xs,zs,D.At{k}),old,GR.valid(s,1n,xs,ys,zs,D.At{k},GP.Logged{log},done,safe),left))

def width(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.width(xs,ys,k) == True{} : Bool}) ->
  Good(xs,ys,U.width(U.Checked{},xs,zs,k)):
  +s = F.plan(xs,ys)
  +n = E.weight(s,1n,xs,ys,D.At{k})
  +a = E.valid(s,1n,xs,ys,D.At{k})
  +b = Bool.not(Z.high(31n,n))
  +r = U.zero(YR.run(F.plan(xs,zs),S.Exact{},1n,xs,zs,D.At{k},0n))
  only(xs,ys,E.allowed(xs,zs,k),r,certified(xs,ys,zs,log,k,done,safe,ok),
    (%Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) :
      Good(xs,ys,U.zero(YR.run(S.schedule(1n+_,1n+S.rows(xs)),S.Exact{},1n,xs,zs,D.At{k},0n)))
    zero(xs,ys,n,YR.run(s,S.Exact{},1n,xs,zs,D.At{k},0n),
      N.run(s,True{},xs,ys,L.schedule(1n+S.rows(ys),1n+S.rows(xs)))(zs,log,k,done,safe,
        K.left(a,b,ok),Y.small(Z.high(31n,n),K.right(a,b,ok))))))

def split(+b: Bool,+x: X.Reply,+y: X.Reply,
          yes: @+ok: {b == True{} : Bool} -> M.Success(x),no: @+ok: {b == False{} : Bool} -> M.Success(y)) ->
  M.Success(Bool.pick(X.Reply,b,x,y)):
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def either(+a: Bool,+b: Bool,ok: {Bool.or(a,b) == True{} : Bool},out: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: K.impossible({b == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{}: ok

def joined(+a: Bool,+b: Bool,+c: Bool,+d: Bool) ->
  {J.either(S.invert(S.bit(a)),J.both(J.both(S.bit(b),S.bit(c)),S.bit(d))) ==
   S.bit(Bool.or(Bool.not(a),Bool.and(Bool.and(b,c),d))) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# The contract of the nested image query is written with source operators.
def declared(+row: Bool,+k: Nat,+d: Nat,+n: Nat,+b: Bool,inside: {row == True{} : Bool},
             ok: {Bool.or(Nat.is_ne(k,8n),Bool.and(Bool.and(D.nonnegative(d),Nat.is_lt(d,n)),b)) == True{} : Bool}) ->
  {J.check(row,k,d,n,b) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,row,True{},inside) : {J.check(_,k,d,n,b) == S.bit(True{}) : S.Value}
  %ok : {J.check(True{},k,d,n,b) == S.bit(_) : S.Value}
  joined(Nat.is_eq(k,8n),D.nonnegative(d),Nat.is_lt(d,n),b)

def branch(+out: Bool,+a: Bool,+b: Bool,+v: S.Value,
           ok: {Bool.or(out,Bool.and(a,b)) == True{} : Bool},
           sound: @+no: {out == False{} : Bool} -> @+yes: {b == True{} : Bool} -> {v == S.bit(True{}) : S.Value}) ->
  {J.either(S.bit(out),J.both(S.bit(a),v)) == S.bit(True{}) : S.Value}:
  match out a:
    case True{} _: {==}
    case False{} True{}: sound({==},ok)
    case False{} False{}: K.impossible({S.bit(False{}) == S.bit(True{}) : S.Value},ok)

def contract(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {G.image(xs,ys,i) == True{} : Bool}) -> J.Raw(xs,ys,i):
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +b = Bool.or(Nat.is_ne(k,8n),Bool.and(Bool.and(D.nonnegative(d),Nat.is_lt(d,S.rows(xs))),I.allowed(xs,ys,i)))
  %Equal.sym(S.Value,J.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys))))),
    S.bit(X.outside(i,ys)),J.combined(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {J.either(_,J.both(S.bit(A.allowed(xs,ys,i)),J.extra(xs,ys,i))) == S.bit(True{}) : S.Value}
  branch(X.outside(i,ys),A.allowed(xs,ys,i),b,J.extra(xs,ys,i),ok,
    +no => +yes => declared(Nat.is_lt(i,S.rows(ys)),k,d,S.rows(xs),I.allowed(xs,ys,i),H.inside(i,ys,no),yes))

# The query is reached only for a growing array. Mode 4 stops at once.
def selfrun(+xs: U.Rows(),+ys: U.Rows(),+k: Nat,+inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
         +ok: {Bool.or(Nat.is_ne(S.cell(S.row_at(ys,k),9n),3n),G.image(xs,ys,S.cell(S.row_at(ys,k),1n))) == True{} : Bool}) ->
  M.Success(R.run(S.Exact{},xs,ys,k)):
  +row = S.row_at(ys,k)
  +e = S.cell(row,1n)
  +v = VR.run(S.Exact{},xs,ys,e)
  +no : X.Reply = X.Flagged{False{},ys}
  +open = Nat.is_ne(S.cell(row,9n),3n)
  +r = Bool.pick(X.Reply,open,no,v)
  +w = Bool.pick(X.Reply,Nat.is_ne(S.cell(row,0n),5n),no,r)
  split(Cmp.is_lt(Z.compare(k,0n)),no,Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),w,X.Failed{}),+a => Unit{},
    +a => %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},inside) : M.Success(Bool.pick(X.Reply,_,w,X.Failed{}))
      split(Nat.is_ne(S.cell(row,0n),5n),no,r,+b => Unit{},
        +b => split(open,no,v,+c => Unit{},+c => V.raw_total(xs,ys,e,contract(xs,ys,e,either(open,G.image(xs,ys,e),ok,c))))))

def always(+a: Bool) -> {J.either(S.bit(a),S.bit(True{})) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def admitted(+a: Bool,+c: Bool,+d: Bool,+v: S.Value,
             ok: @closed: {d == False{} : Bool} -> {v == S.bit(True{}) : S.Value}) ->
  {J.either(S.bit(a),J.both(S.bit(True{}),J.either(S.bit(c),J.either(S.bit(d),v)))) == S.bit(True{}) : S.Value}:
  match d:
    case True{}:
      %Equal.sym(S.Value,J.either(S.bit(c),S.bit(True{})),S.bit(True{}),always(c)) :
        {J.either(S.bit(a),J.both(S.bit(True{}),_)) == S.bit(True{}) : S.Value}
      always(a)
    case False{}:
      %Equal.sym(S.Value,v,S.bit(True{}),ok({==})) :
        {J.either(S.bit(a),J.both(S.bit(True{}),J.either(S.bit(c),J.either(S.bit(False{}),_)))) == S.bit(True{}) : S.Value}
      %Equal.sym(S.Value,J.either(S.bit(c),S.bit(True{})),S.bit(True{}),always(c)) :
        {J.either(S.bit(a),J.both(S.bit(True{}),_)) == S.bit(True{}) : S.Value}
      always(a)

# The same premises admit the checked call.
def admits(+xs: U.Rows(),+ys: U.Rows(),+k: Nat,inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
           +ok: {Bool.or(Nat.is_ne(S.cell(S.row_at(ys,k),9n),3n),G.image(xs,ys,S.cell(S.row_at(ys,k),1n))) == True{} : Bool}) ->
  {U.admits(xs,ys,k) == S.bit(True{}) : S.Value}:
  +row = S.row_at(ys,k)
  +e = S.cell(row,1n)
  +a = Cmp.is_lt(Z.compare(k,0n))
  +c = Nat.is_ne(S.cell(row,0n),5n)
  +d = Nat.is_ne(S.cell(row,9n),3n)
  +v = J.require(xs,ys,e)
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},inside) :
    {J.either(S.bit(a),J.both(S.bit(_),J.either(S.bit(c),J.either(S.bit(d),v)))) == S.bit(True{}) : S.Value}
  admitted(a,c,d,v,closed => contract(xs,ys,e,either(d,G.image(xs,ys,e),ok,closed)))

def permitted(+xs: U.Rows(),+ys: U.Rows(),+v: S.Value,+r: X.Reply,ok: {v == S.bit(True{}) : S.Value},
              good: Good(xs,ys,r)) -> Good(xs,ys,U.permit(v,r)):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Good(xs,ys,U.permit(_,r))
  good
