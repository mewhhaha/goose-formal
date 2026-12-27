import Base
import ./Bits.bend as B
import ./Finite.bend as Fin
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameCold.bend as Cold
import ./FrameFresh.bend as A
import ./FrameReadback.bend as H
import ./FrameRetry.bend as R
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./ScheduleOrder.bend as O
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./SizeClass.bend as D
import ./SizeTotal.bend as V
import ./StorageGraph.bend as L
import ./TailRule.bend as U

# Compare with the uncached layout rule, before the final frame store.
# Reject failure and a missing destination for that store. Neither a
# memo tag nor a child's answer from the supplied cache is trusted.
def agrees(i: Nat,w: Nat,r: C.Reply) -> Bool:
  match r:
    case C.Failed{}: False{}
    case C.Width{a,ts}: Bool.and(Nat.is_eq(w,a),Nat.is_lt(i,S.rows(ts)))

def check(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,w: Nat) -> Bool:
  agrees(i,w,E.compute(xs,Cold.table(ys),i))

def Valid(+xs: U.Rows(),+ys: U.Rows()) -> Type:
  @+i: Nat -> @hit: {F.hit(ys,i) == True{} : Bool} ->
    {check(xs,ys,i,F.cached(ys,i)) == True{} : Bool}

def empty(+xs: U.Rows(),+ys: U.Rows()) -> Valid(xs,Cold.table(ys)):
  +i => hit =>
    V.impossible({check(xs,Cold.table(ys),i,F.cached(Cold.table(ys),i)) == True{} : Bool},
      Equal.trans(Bool,False{},F.hit(Cold.table(ys),i),True{},
        Equal.sym(Bool,F.hit(Cold.table(ys),i),False{},A.uncached(Cold.table(ys),i,Cold.blank(ys,i))),hit))

def index(+i: Nat,+j: Nat,ok: {Nat.is_eq(i,j) == True{} : Bool}) -> {i == j : Nat}:
  Fin.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},ok) : Fin.Passed(Some{_}) Unit{})

def ready(+row: List<&2,Nat>,i: Nat) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,24n),B.low(32n,i)),B.test(21n,S.cell(row,25n)))

# Publishing a certified entry preserves every other certificate, even
# when the destination had a wrong tag and all its bits were cleared.
def after(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+j: Nat,+same: Bool,
          test: {Nat.is_eq(i,j) == same : Bool},live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          prior: Valid(xs,ys),cert: {check(xs,ys,i,w) == True{} : Bool},
          hit: {F.hit(F.changed(ys,i,w),j) == True{} : Bool}) ->
  {check(xs,ys,j,F.cached(F.changed(ys,i,w),j)) == True{} : Bool}:
  match same:
    case True{}:
      +out = F.changed(ys,i,w)
      %index(i,j,test) : {check(xs,ys,_,F.cached(out,_)) == True{} : Bool}
      %Equal.sym(Nat,F.cached(out,i),w,H.exact(ys,i,w,live)) : {check(xs,ys,i,_) == True{} : Bool}
      cert
    case False{}:
      +out = F.changed(ys,i,w)
      +row = H.other(ys,i,j,w,test)
      old : {F.hit(ys,j) == True{} : Bool} =
        %row : {ready(_,j) == True{} : Bool}
        hit
      %Equal.sym(List<&2,Nat>,S.row_at(out,j),S.row_at(ys,j),row) : {check(xs,ys,j,S.cell(_,26n)) == True{} : Bool}
      prior(j,old)

def put(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,
        live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},prior: Valid(xs,ys),
        cert: {check(xs,ys,i,w) == True{} : Bool}) -> Valid(xs,F.changed(ys,i,w)):
  +out = F.changed(ys,i,w)
  +j => hit =>
    %Equal.sym(U.Rows(),Cold.table(out),Cold.table(ys),Cold.put(ys,i,w)) :
      {agrees(j,F.cached(out,j),E.compute(xs,_,j)) == True{} : Bool}
    after(xs,ys,i,w,j,Nat.is_eq(i,j),{==},live,prior,cert,hit)

# Force the cold path. The destination bound in the certificate
# justifies the final store independently of any old cache bits.
def miss(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
         +in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {E.reply(U.Plain{S.Exact{}},xs,Cold.table(ys),i) == E.miss(xs,Cold.table(ys),i) : C.Reply}:
  +zs = Cold.table(ys)
  +here = R.inside(ys,zs,i,in,Cold.size(S.rows(ys),0n,ys))
  +valid = Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i))
  +goal = E.miss(xs,zs,i)
  +next = Bool.pick(C.Reply,F.hit(zs,i),C.Width{F.cached(zs,i),zs},goal)
  %Equal.sym(Bool,X.outside(i,zs),False{},here) :
    {Bool.pick(C.Reply,_,C.Width{0n,zs},Bool.pick(C.Reply,valid,next,C.Failed{})) == goal : C.Reply}
  %Equal.sym(Bool,valid,True{},O.both(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i),L.inside(i,zs,here),fits)) :
    {Bool.pick(C.Reply,_,next,C.Failed{}) == goal : C.Reply}
  %Equal.sym(Bool,F.hit(zs,i),False{},A.uncached(zs,i,Cold.blank(ys,i))) :
    {Bool.pick(C.Reply,_,C.Width{F.cached(zs,i),zs},goal) == goal : C.Reply}
  {==}

def commit(+i: Nat,+w: Nat,+r: C.Reply,ok: {agrees(i,w,r) == True{} : Bool}) ->
  (&zs:U.Rows() -> {F.write(i,r) == C.Width{w,zs} : C.Reply}):
  match r:
    case C.Failed{}: V.impossible((&zs:U.Rows() -> {C.Failed{} == C.Width{w,zs} : C.Reply}),ok)
    case C.Width{+a,+ts}:
      +ok = ok
      +out = F.changed(ts,i,a)
      +good = Nat.is_lt(i,S.rows(ts))
      +same = Nat.is_eq(w,a)
      written : {F.write(i,C.Width{a,ts}) == C.Width{w,out} : C.Reply} =
        %Equal.sym(Bool,good,True{},V.right(same,good,ok)) :
          {Bool.pick(C.Reply,_,C.Width{a,out},C.Failed{}) == C.Width{w,out} : C.Reply}
        %Equal.sym(Nat,w,a,index(w,a,V.left(same,good,ok))) :
          {C.Width{a,out} == C.Width{_,out} : C.Reply}
        {==}
      (out,written)

def combine(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,
            in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool},
            proof: (&zs:U.Rows() -> {E.miss(xs,Cold.table(ys),i) == C.Width{w,zs} : C.Reply})) ->
  (&zs:U.Rows() -> {E.reply(U.Plain{S.Exact{}},xs,Cold.table(ys),i) == C.Width{w,zs} : C.Reply}):
  (+zs,stored) = proof
  +start = Cold.table(ys)
  (zs,Equal.trans(C.Reply,E.reply(U.Plain{S.Exact{}},xs,start,i),E.miss(xs,start,i),
    C.Width{w,zs},miss(xs,ys,i,in,fits),stored))

def fresh(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
          in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool},
          hit: {F.hit(ys,i) == True{} : Bool},prior: Valid(xs,ys)) ->
  (&zs:U.Rows() ->
    {E.reply(U.Plain{S.Exact{}},xs,Cold.table(ys),i) == C.Width{F.cached(ys,i),zs} : C.Reply}):
  +w = F.cached(ys,i)
  combine(xs,ys,i,w,in,fits,commit(i,w,E.compute(xs,Cold.table(ys),i),prior(i,hit)))

# Every successful cold call supplies a new certificate. This direction
# uses the store test in the rule itself, without assuming the answer.
def Checked(+i: Nat,+before: C.Reply,out: C.Reply) -> Type:
  match out:
    case C.Failed{}: Unit
    case C.Width{w,_}: {agrees(i,w,before) == True{} : Bool}

def guarded(+i: Nat,+w: Nat,+ts: U.Rows(),+live: Bool,test: {Nat.is_lt(i,S.rows(ts)) == live : Bool}) ->
  Checked(i,C.Width{w,ts},Bool.pick(C.Reply,live,C.Width{w,F.changed(ts,i,w)},C.Failed{})):
  match live:
    case False{}: Unit{}
    case True{}: O.both(Nat.is_eq(w,w),Nat.is_lt(i,S.rows(ts)),Seq.reflexive(w),test)

def checked(+i: Nat,+r: C.Reply) -> Checked(i,r,F.write(i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+ts}: guarded(i,w,ts,Nat.is_lt(i,S.rows(ts)),{==})

def certified(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,
              in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  Checked(i,E.compute(xs,Cold.table(ys),i),E.reply(U.Plain{S.Exact{}},xs,Cold.table(ys),i)):
  +start = Cold.table(ys)
  %Equal.sym(C.Reply,E.reply(U.Plain{S.Exact{}},xs,start,i),E.miss(xs,start,i),miss(xs,ys,i,in,fits)) :
    Checked(i,E.compute(xs,start,i),_)
  checked(i,E.compute(xs,start,i))

# Two certificates for the same key cannot carry different answers.
def unique(+i: Nat,+w: Nat,+v: Nat,+r: C.Reply,
           first: {agrees(i,w,r) == True{} : Bool},second: {agrees(i,v,r) == True{} : Bool}) ->
  {w == v : Nat}:
  match r:
    case C.Failed{}: V.impossible({w == v : Nat},first)
    case C.Width{+a,+ts}:
      +live = Nat.is_lt(i,S.rows(ts))
      Equal.trans(Nat,w,a,v,index(w,a,V.left(Nat.is_eq(w,a),live,first)),
        Equal.sym(Nat,v,a,index(v,a,V.left(Nat.is_eq(v,a),live,second))))

# A different width cannot pass a check for the same key and layout.
def different(+i: Nat,+w: Nat,+v: Nat,+r: C.Reply,out: Bool,
              test: {agrees(i,w,r) == out : Bool},cert: {agrees(i,v,r) == True{} : Bool},
              wrong: {Nat.is_eq(w,v) == False{} : Bool}) -> {out == False{} : Bool}:
  match out:
    case False{}: {==}
    case True{}:
      same : {Nat.is_eq(w,v) == True{} : Bool} =
        %unique(i,w,v,r,test,cert) : {Nat.is_eq(w,_) == True{} : Bool}
        Seq.reflexive(w)
      V.impossible({True{} == False{} : Bool},Equal.trans(Bool,False{},Nat.is_eq(w,v),True{},
        Equal.sym(Bool,Nat.is_eq(w,v),False{},wrong),same))
