import Base
import ./CallExecution.bend as E
import ./CallCode.bend as CC
import ./ClonePlan.bend as CP
import ./GuardIteration.bend as Loop
import ./GuardScanCode.bend as G
import ./GuardScanExecution.bend as Scan
import ./GuardScanLimit.bend as G2
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as LS
import ./MemoFlagPublish.bend as Pub
import ./RegionCache.bend as W0
import ./RegionCode.bend as RC
import ./RegionInduction.bend as RI
import ./RegionLoop.bend as RL
import ./RegionRule.bend as RR
import ./RelativeCode.bend as LC
import ./RelativeLoop.bend as LL
import ./RelativeExecution.bend as LI
import ./RelativeProbe.bend as LP
import ./RelativeRule.bend as LR
import ./RunMachine.bend as Self
import ./RunMachineCode.bend as RM
import ./RunRule.bend as RU
import ./SearchCall.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeCode.bend as V
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./StorageCode.bend as FC
import ./StorageInduction.bend as FI
import ./StorageLoop.bend as FL
import ./StorageRule.bend as F
import ./TailCode.bend as B
import ./TailLink.bend as J
import ./TailRule.bend as U
import ./Wasm.bend as W

# The replies of the five linked searches on any later table. The kit is
# opaque to every caller, which holds only the equation below.
def Linked(+a: R.ABI,+xs: U.Rows(),+k: B.Kit) -> Data:
  {k == J.kit(1n+S.rows(R.initial(a)),S.rows(xs)) : B.Kit}

def Count(+a: R.ABI,+ys: U.Rows()) -> Data:
  {S.rows(ys) == S.rows(R.initial(a)) : Nat}

def mode(m: Nat) -> U.Mode:
  U.Plain{S.Modulo{m}}

def ended(+r: X.Reply) -> {FL.end(r) == Pub.end(r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

def asked(+r: X.Reply) -> {LL.end(r) == Pub.end(r) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

# The depth stays a variable while the linked code meets its rule.
def storage_at(+a: R.ABI,+xs: U.Rows(),+d: Nat,+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,length: Count(a,zs)) ->
  {R.finish(W.limited(FC.linked(d,S.rows(xs)),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) ==
   Pub.end(F.run(S.schedule(d,1n+S.rows(xs)),S.Modulo{m},xs,zs,D.At{j})) : W.Flow}:
  +s = S.schedule(d,1n+S.rows(xs))
  +e = R.start(P.params(False{},R.owner(a,xs),j,ls),zs)
  +c = FC.linked(d,S.rows(xs))
  +r = F.run(s,S.Modulo{m},xs,zs,D.At{j})
  %ended(r) : {R.finish(W.limited(c,e,m,1n+S.rows(xs))) == _ : W.Flow}
  E.carry(c,FC.code(s),e,m,1n+S.rows(xs),FL.end(r),Equal.sym(W.Code,FC.code(s),c,FC.descent(d,S.rows(xs))),
    Q.storage_fixed(d,S.rows(xs)),FI.induction(s,True{},False{},a,xs,m,CP.schedule(d,S.rows(xs)))(zs,j,ls,length))

def relative_at(+a: R.ABI,+xs: U.Rows(),+d: Nat,+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,length: Count(a,zs)) ->
  {R.finish(W.limited(LC.linked(d,S.rows(xs)),R.start(LP.params(False{},R.owner(a,xs),j,True{},ls),zs),m,1n+S.rows(xs))) ==
   Pub.end(LR.run(S.schedule(d,1n+S.rows(xs)),True{},S.Modulo{m},False{},xs,zs,D.At{j})) : W.Flow}:
  +s = S.schedule(d,1n+S.rows(xs))
  +e = R.start(LP.params(False{},R.owner(a,xs),j,True{},ls),zs)
  +c = LC.linked(d,S.rows(xs))
  +r = LR.run(s,True{},S.Modulo{m},False{},xs,zs,D.At{j})
  %asked(r) : {R.finish(W.limited(c,e,m,1n+S.rows(xs))) == _ : W.Flow}
  E.carry(c,LC.code(s),e,m,1n+S.rows(xs),LL.end(r),Equal.sym(W.Code,LC.code(s),c,LC.schedule(d,S.rows(xs))),
    Q.relative_fixed(d,S.rows(xs)),LI.induction(s,True{},a,True{},xs,m,LI.scheduled(d,S.rows(xs)))(False{},zs,j,ls,length))

def region_at(+a: R.ABI,+xs: U.Rows(),+q: W.Code,+d: Nat,+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,
              one: {q == CC.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)) : W.Code},+fixed: {G2.quote(RC.linked(d,1n+S.rows(xs),q)) == RC.linked(d,1n+S.rows(xs),q) : W.Code},
              length: Count(a,zs)) ->
  {R.finish(W.limited(RC.linked(d,1n+S.rows(xs),q),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) ==
   RL.end(RR.run(S.schedule(d,1n+S.rows(xs)),S.Modulo{m},1n,xs,zs,D.At{j},0n)) : W.Flow}:
  +n : Nat = 1n+S.rows(xs)
  +s = S.schedule(d,n)
  +e = R.start(P.params(False{},R.owner(a,xs),j,ls),zs)
  +c = RC.linked(d,n,q)
  +want = RL.end(RR.run(s,S.Modulo{m},1n,xs,zs,D.At{j},0n))
  E.carry(c,RC.code(s,1n,q),e,m,n,want,Equal.sym(W.Code,RC.code(s,1n,q),c,RC.descent(d,n,q)),fixed,
    (%Equal.sym(W.Code,q,CC.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)),one) : {R.finish(W.exec(RC.code(s,1n,_),e,m)) == want : W.Flow}
      RI.induction(s,True{},a,xs,m,LS.schedule(d,n))(zs,j,False{},ls,length)))

# From here on the kit is a variable, tied to the linked searches by one
# equation, and the plans count the rows that a query receives.
def planned(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+f: W.Flow,-out: @+s: S.Schedule -> W.Flow,length: Count(a,zs),
            ok: {R.finish(f) == out(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs))) : W.Flow}) ->
  {R.finish(f) == out(F.plan(xs,zs)) : W.Flow}:
  %Equal.sym(Nat,S.rows(zs),S.rows(R.initial(a)),length) : {R.finish(f) == out(S.schedule(1n+_,1n+S.rows(xs))) : W.Flow}
  ok

def kept(+c: W.Code,+d: W.Code,+e: W.Flow,+xs: U.Rows(),+m: Nat,+u: W.Flow,+v: W.Flow,same: {c == d : W.Code},rule: {u == v : W.Flow},
         ok: {R.finish(W.limited(d,e,m,1n+S.rows(xs))) == u : W.Flow}) -> {R.finish(W.limited(c,e,m,1n+S.rows(xs))) == v : W.Flow}:
  %rule : {R.finish(W.limited(c,e,m,1n+S.rows(xs))) == _ : W.Flow}
  %Equal.sym(W.Code,c,d,same) : {R.finish(W.limited(_,e,m,1n+S.rows(xs))) == u : W.Flow}
  ok

def is_storage(+k: B.Kit,+d: Nat,+n: Nat,same: {k == J.kit(d,n) : B.Kit}) -> {B.storage(k) == FC.linked(d,n) : W.Code}:
  %Equal.sym(B.Kit,k,J.kit(d,n),same) : {B.storage(_) == FC.linked(d,n) : W.Code}
  {==}

def is_relative(+k: B.Kit,+d: Nat,+n: Nat,same: {k == J.kit(d,n) : B.Kit}) -> {B.relative(k) == LC.linked(d,n) : W.Code}:
  %Equal.sym(B.Kit,k,J.kit(d,n),same) : {B.relative(_) == LC.linked(d,n) : W.Code}
  {==}

def is_region(+k: B.Kit,+d: Nat,+n: Nat,same: {k == J.kit(d,n) : B.Kit}) -> {B.region(k) == RC.linked(d,1n+n,CC.image(d,1n+n)) : W.Code}:
  %Equal.sym(B.Kit,k,J.kit(d,n),same) : {B.region(_) == RC.linked(d,1n+n,CC.image(d,1n+n)) : W.Code}
  {==}

def is_size(+k: B.Kit,+d: Nat,+n: Nat,same: {k == J.kit(d,n) : B.Kit}) -> {B.size(k) == V.linked(d,1n+n) : W.Code}:
  %Equal.sym(B.Kit,k,J.kit(d,n),same) : {B.size(_) == V.linked(d,1n+n) : W.Code}
  {==}

def is_run(+k: B.Kit,+d: Nat,+n: Nat,same: {k == J.kit(d,n) : B.Kit}) -> {B.run(k) == RM.whole(G.whole(G.size(d,1n+n))) : W.Code}:
  %Equal.sym(B.Kit,k,J.kit(d,n),same) : {B.run(_) == RM.whole(G.whole(G.size(d,1n+n))) : W.Code}
  {==}

# The nested entry of cc_self_run in the words of the other searches.
def is_child(+c: W.Code,+p: W.Slot,+j: Nat,+zs: U.Rows(),+m: Nat,+n: Nat,+out: W.Flow,
             ok: {R.finish(RM.child(c,p,j,zs,m,n)) == out : W.Flow}) ->
  {R.finish(W.limited(c,R.start(P.params(False{},p,j,W.BaseLocals{}),zs),m,n)) == out : W.Flow}:
  ok
