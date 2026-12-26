import Base
import ./Bits.bend as B
import ./FrameCache.bend as F
import ./FrameCases.bend as Q
import ./FrameRetry.bend as A
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./Revision.bend as V
import ./ScheduleOrder.bend as O
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeTotal.bend as T
import ./StorageGraph.bend as L
import ./TailRule.bend as U
import ./TwoBits.bend as K

# A variable array or a limited array with a negative count is an image
# without consulting its element. Clearing its whole memo word forces
# both the frame and image queries to run, even on a previously stale row.
def array(+ys: U.Rows(),+i: Nat) -> Bool:
  +row = S.row_at(ys,i)
  Bool.and(Nat.is_eq(S.cell(row,0n),5n),I.open(S.cell(row,9n),S.cell(row,2n)))

def clear(ys: U.Rows(),i: Nat) -> U.Rows():
  S.replaced(ys,i,25n,0n)

def refreshed(ys: U.Rows(),+i: Nat) -> U.Rows():
  F.changed(X.changed(clear(ys,i),i,True{}),i,24n)

def unchanged(+ys: U.Rows(),+i: Nat) -> {array(clear(ys,i),i) == array(ys,i) : Bool}:
  +row = S.row_at(ys,i)
  +out = S.row_at(clear(ys,i),i)
  %H.field(ys,i,i,0n,25n,0n,Unit{}) :
    {array(clear(ys,i),i) == Bool.and(Nat.is_eq(_,5n),I.open(S.cell(row,9n),S.cell(row,2n))) : Bool}
  %H.field(ys,i,i,9n,25n,0n,Unit{}) :
    {array(clear(ys,i),i) == Bool.and(Nat.is_eq(S.cell(out,0n),5n),I.open(_,S.cell(row,2n))) : Bool}
  %H.field(ys,i,i,2n,25n,0n,Unit{}) :
    {array(clear(ys,i),i) == Bool.and(Nat.is_eq(S.cell(out,0n),5n),I.open(S.cell(out,9n),_)) : Bool}
  {==}

def absent(+miss: Bool) -> {D.cached(miss,False{},False{}) == None{} : Maybe<&2,D.Class>}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def empty(+ys: U.Rows(),+i: Nat,zero: {M.bits(ys,i) == 0n : Nat}) ->
  {X.lookup(ys,i) == None{} : Maybe<&2,D.Class>}:
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  %Equal.sym(Nat,M.bits(ys,i),0n,zero) :
    {D.cached(miss,B.odd(B.high(2n,_)),B.odd(B.high(3n,_))) == None{} : Maybe<&2,D.Class>}
  absent(miss)

def image_miss(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {array(ys,i) == True{} : Bool},
               live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i)) == X.Flagged{True{},X.changed(ys,i,True{})} : X.Reply}:
  +row = S.row_at(ys,i)
  +kind = S.cell(row,0n)
  +arr = Nat.is_eq(kind,5n)
  +open = I.open(S.cell(row,9n),S.cell(row,2n))
  +en = Nat.is_eq(kind,9n)
  +rest = Bool.pick(X.Reply,Bool.or(Nat.is_eq(kind,8n),en),
    X.after(xs,i,en,X.classify(xs,ys,i,S.Exact{})),X.write(ys,i,Some{False{}}))
  +goal : X.Reply = X.Flagged{True{},X.changed(ys,i,True{})}
  %Equal.sym(Bool,arr,True{},T.left(arr,open,ok)) :
    {Bool.pick(X.Reply,_,X.write(ys,i,Some{open}),rest) == goal : X.Reply}
  %Equal.sym(Bool,open,True{},T.right(arr,open,ok)) : {X.write(ys,i,Some{_}) == goal : X.Reply}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) :
    {Bool.pick(X.Reply,_,goal,X.Failed{}) == goal : X.Reply}
  {==}

def image(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {array(ys,i) == True{} : Bool},zero: {M.bits(ys,i) == 0n : Nat},
          +in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {X.run(S.Exact{},xs,ys,i) == X.Flagged{True{},X.changed(ys,i,True{})} : X.Reply}:
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +live = L.inside(i,ys,in)
  +miss = X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))
  +next = X.select(ys,X.lookup(ys,i),miss)
  +goal : X.Reply = X.Flagged{True{},X.changed(ys,i,True{})}
  %Equal.sym(Bool,X.outside(i,ys),False{},in) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,valid,next,X.Failed{})) == goal : X.Reply}
  %Equal.sym(Bool,valid,True{},O.both(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),live,fits)) :
    {Bool.pick(X.Reply,_,next,X.Failed{}) == goal : X.Reply}
  %Equal.sym(Maybe<&2,D.Class>,X.lookup(ys,i),None{},empty(ys,i,zero)) :
    {X.select(ys,_,miss) == goal : X.Reply}
  image_miss(xs,ys,i,ok,live)

def uncached(+ys: U.Rows(),+i: Nat,zero: {M.bits(ys,i) == 0n : Nat}) ->
  {F.hit(ys,i) == False{} : Bool}:
  +tag = Nat.is_eq(M.tag(ys,i),B.low(32n,i))
  %Equal.sym(Nat,M.bits(ys,i),0n,zero) : {Bool.and(tag,B.test(21n,_)) == False{} : Bool}
  H.never(tag)

def cold(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {array(ys,i) == True{} : Bool},+zero: {M.bits(ys,i) == 0n : Nat},
         +in: {X.outside(i,ys) == False{} : Bool},+fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {Q.reply(U.Plain{S.Exact{}},xs,ys,i) == C.Width{24n,F.changed(X.changed(ys,i,True{}),i,24n)} : C.Reply}:
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +live = L.inside(i,ys,in)
  +base = C.prepared(ys,i)
  +zs = X.changed(ys,i,True{})
  +word = B.value(K.patch(32n,2n,M.bits(base,i),2n))
  +ready = V.length(base,i,25n,word,E.ready(ys,i,live))
  +goal : C.Reply = C.Width{24n,F.changed(zs,i,24n)}
  +next = Bool.pick(C.Reply,F.hit(ys,i),C.Width{F.cached(ys,i),ys},Q.miss(xs,ys,i))
  %Equal.sym(Bool,X.outside(i,ys),False{},in) :
    {Bool.pick(C.Reply,_,C.Width{0n,ys},Bool.pick(C.Reply,valid,next,C.Failed{})) == goal : C.Reply}
  %Equal.sym(Bool,valid,True{},O.both(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),live,fits)) :
    {Bool.pick(C.Reply,_,next,C.Failed{}) == goal : C.Reply}
  %Equal.sym(Bool,F.hit(ys,i),False{},uncached(ys,i,zero)) :
    {Bool.pick(C.Reply,_,C.Width{F.cached(ys,i),ys},Q.miss(xs,ys,i)) == goal : C.Reply}
  %Equal.sym(X.Reply,X.run(S.Exact{},xs,ys,i),X.Flagged{True{},zs},image(xs,ys,i,ok,zero,in,fits)) :
    {F.write(i,Q.with_image(xs,ys,i,_)) == goal : C.Reply}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},ready) : {Bool.pick(C.Reply,_,goal,C.Failed{}) == goal : C.Reply}
  {==}

def fresh(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {array(ys,i) == True{} : Bool},
          +in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {Q.reply(U.Plain{S.Exact{}},xs,clear(ys,i),i) == C.Width{24n,refreshed(ys,i)} : C.Reply}:
  cold(xs,clear(ys,i),i,Equal.trans(Bool,array(clear(ys,i),i),array(ys,i),True{},unchanged(ys,i),ok),
    V.read(ys,i,25n,0n,V.active(Nat.is_lt(i,S.rows(ys)),L.inside(i,ys,in))),
    A.inside(ys,clear(ys,i),i,in,M.length(ys,i,25n,0n)),fits)
