import Base
import ./CallExecution.bend as E
import ./CallCode.bend as CC
import ./ClonePlan.bend as CP
import ./GuardIteration.bend as Loop
import ./GuardPublish.bend as GP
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
import ./TailCall.bend as C
import ./TailCode.bend as B
import ./TailLink.bend as J
import ./TailRule.bend as U
import ./Wasm.bend as W

# Every nested search answers with its rule, on any later table.
def fixed_rule(+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+m: Nat) ->
  {Pub.end(F.run(F.plan(xs,zs),S.Modulo{m},xs,zs,D.At{j})) == Pub.end(U.fixed(C.mode(m),xs,zs,j)) : W.Flow}:
  {==}

def relative_rule(+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+m: Nat) ->
  {Pub.end(LR.run(F.plan(xs,zs),True{},S.Modulo{m},False{},xs,zs,D.At{j})) == Pub.end(U.relative(C.mode(m),xs,zs,j)) : W.Flow}:
  {==}

def self_rule(+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+m: Nat) ->
  {GP.end(RU.run(S.Modulo{m},xs,zs,j)) == Pub.end(U.self(C.mode(m),xs,zs,j)) : W.Flow}:
  {==}

def storage(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: C.Linked(a,xs,k),+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,+length: C.Count(a,zs)) ->
  {R.finish(W.limited(B.storage(k),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == Pub.end(U.fixed(C.mode(m),xs,zs,j)) : W.Flow}:
  C.kept(B.storage(k),FC.linked(1n+S.rows(R.initial(a)),S.rows(xs)),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),xs,m,
    Pub.end(F.run(F.plan(xs,zs),S.Modulo{m},xs,zs,D.At{j})),Pub.end(U.fixed(C.mode(m),xs,zs,j)),
    C.is_storage(k,1n+S.rows(R.initial(a)),S.rows(xs),same),fixed_rule(xs,zs,j,m),
    C.planned(a,xs,zs,W.limited(FC.linked(1n+S.rows(R.initial(a)),S.rows(xs)),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs)),
      +s => Pub.end(F.run(s,S.Modulo{m},xs,zs,D.At{j})),length,C.storage_at(a,xs,1n+S.rows(R.initial(a)),zs,j,m,ls,length)))

def relative(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: C.Linked(a,xs,k),+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,+length: C.Count(a,zs)) ->
  {R.finish(W.limited(B.relative(k),R.start(LP.params(False{},R.owner(a,xs),j,True{},ls),zs),m,1n+S.rows(xs))) == Pub.end(U.relative(C.mode(m),xs,zs,j)) : W.Flow}:
  C.kept(B.relative(k),LC.linked(1n+S.rows(R.initial(a)),S.rows(xs)),R.start(LP.params(False{},R.owner(a,xs),j,True{},ls),zs),xs,m,
    Pub.end(LR.run(F.plan(xs,zs),True{},S.Modulo{m},False{},xs,zs,D.At{j})),Pub.end(U.relative(C.mode(m),xs,zs,j)),
    C.is_relative(k,1n+S.rows(R.initial(a)),S.rows(xs),same),relative_rule(xs,zs,j,m),
    C.planned(a,xs,zs,W.limited(LC.linked(1n+S.rows(R.initial(a)),S.rows(xs)),R.start(LP.params(False{},R.owner(a,xs),j,True{},ls),zs),m,1n+S.rows(xs)),
      +s => Pub.end(LR.run(s,True{},S.Modulo{m},False{},xs,zs,D.At{j})),length,C.relative_at(a,xs,1n+S.rows(R.initial(a)),zs,j,m,ls,length)))

def region(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: C.Linked(a,xs,k),+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,+length: C.Count(a,zs)) ->
  {R.finish(W.limited(B.region(k),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == RL.end(RR.run(F.plan(xs,zs),S.Modulo{m},1n,xs,zs,D.At{j},0n)) : W.Flow}:
  +q = CC.image(1n+S.rows(R.initial(a)),1n+S.rows(xs))
  C.kept(B.region(k),RC.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs),q),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),xs,m,
    RL.end(RR.run(F.plan(xs,zs),S.Modulo{m},1n,xs,zs,D.At{j},0n)),RL.end(RR.run(F.plan(xs,zs),S.Modulo{m},1n,xs,zs,D.At{j},0n)),C.is_region(k,1n+S.rows(R.initial(a)),S.rows(xs),same),{==},
    C.planned(a,xs,zs,W.limited(RC.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs),q),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs)),
      +s => RL.end(RR.run(s,S.Modulo{m},1n,xs,zs,D.At{j},0n)),length,
      C.region_at(a,xs,q,1n+S.rows(R.initial(a)),zs,j,m,ls,{==},Q.region_fixed(1n+S.rows(R.initial(a)),1n+S.rows(xs)),length)))

def size(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: C.Linked(a,xs,k),+zs: U.Rows(),+j: Nat,+m: Nat,+ls: W.Locals,+length: C.Count(a,zs)) ->
  {R.finish(W.limited(B.size(k),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == R.end(X.classify(xs,zs,j,S.Modulo{m})) : W.Flow}:
  C.kept(B.size(k),V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),R.start(P.params(False{},R.owner(a,xs),j,ls),zs),xs,m,
    R.end(X.classify(xs,zs,j,S.Modulo{m})),R.end(X.classify(xs,zs,j,S.Modulo{m})),C.is_size(k,1n+S.rows(R.initial(a)),S.rows(xs),same),{==},
    E.size(a,xs,zs,j,m,False{},ls,length))

# The guarded scan starts from fresh locals.
def run(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: C.Linked(a,xs,k),+zs: U.Rows(),+j: Nat,+m: Nat,+length: C.Count(a,zs)) ->
  {R.finish(W.limited(B.run(k),R.start(P.params(False{},R.owner(a,xs),j,W.BaseLocals{}),zs),m,1n+S.rows(xs))) == Pub.end(U.self(C.mode(m),xs,zs,j)) : W.Flow}:
  C.kept(B.run(k),RM.whole(G.whole(G.size(1n+S.rows(R.initial(a)),1n+S.rows(xs)))),R.start(P.params(False{},R.owner(a,xs),j,W.BaseLocals{}),zs),xs,m,
    GP.end(RU.run(S.Modulo{m},xs,zs,j)),Pub.end(U.self(C.mode(m),xs,zs,j)),
    C.is_run(k,1n+S.rows(R.initial(a)),S.rows(xs),same),self_rule(xs,zs,j,m),
    C.is_child(RM.whole(G.whole(G.size(1n+S.rows(R.initial(a)),1n+S.rows(xs)))),R.owner(a,xs),j,zs,m,1n+S.rows(xs),
      GP.end(RU.run(S.Modulo{m},xs,zs,j)),Self.nested(G.whole(G.size(1n+S.rows(R.initial(a)),1n+S.rows(xs))),a,xs,zs,j,m,length,
      Scan.execute(a,xs,zs,S.cell(S.row_at(zs,j),1n),m,False{},W.BaseLocals{},length,Loop.loop(a,xs,S.cell(S.row_at(zs,j),1n),m)))))
