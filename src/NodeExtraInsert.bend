import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as C
import ./NodeExtraModel.bend as M
import ./NodeExtraRebuild.bend as R
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeExact.bend as V
import ./ProbeTable.bend as T
import ./RowPush.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z

# A key whose low half represents it.
def Narrow(+id: Nat) -> Data:
  {S.cast32(S.Exact{},S.word(id)) == S.word(B.low(32n,id)) : S.Value}

def pushed(+a: S.Value, +b: S.Value, +r: S.Value, +goal: S.Value, same: {a == b : S.Value},
           rest: {S.update(S.apply(~S.push_row,S.member(r,8n),W.cons(b,W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(S.boundary(False{},64n),W.empty())))))))),r,8n) == goal : S.Value}) ->
  {S.update(S.apply(~S.push_row,S.member(r,8n),W.cons(a,W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(S.boundary(False{},64n),W.empty())))))))),r,8n) == goal : S.Value}:
  %Equal.sym(S.Value,a,b,same) : {S.update(S.apply(~S.push_row,S.member(r,8n),W.cons(_,W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(S.boundary(False{},64n),W.empty())))))))),r,8n) == goal : S.Value}
  rest

def row(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +low: Nat) ->
  {S.update(S.apply(~S.push_row,S.member(S.Good{C.content(nodes,slots,direct,extras,count)},8n),W.cons(S.word(low),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(W.minus_one32(),W.cons(S.boundary(False{},64n),W.empty())))))))),S.Good{C.content(nodes,slots,direct,extras,count)},8n) ==
   S.Good{C.content(nodes,slots,direct,S.extend_cells(extras,[S.Scalar{low},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{64n}]),count)} : S.Value}:
  {==}

def appended(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +narrow: Narrow(id)) ->
  {M.append(S.Good{C.content(nodes,slots,direct,extras,count)},S.word(id)) == S.Good{C.content(nodes,slots,direct,X.added(extras,id),count)} : S.Value}:
  pushed(S.cast32(S.Exact{},S.word(id)),S.word(B.low(32n,id)),S.Good{C.content(nodes,slots,direct,extras,count)},S.Good{C.content(nodes,slots,direct,X.added(extras,id),count)},narrow,
    row(nodes,slots,direct,extras,count,B.low(32n,id)))

def raised(+a: S.Value, +b: S.Value, +r: S.Value, +goal: S.Value, same: {a == b : S.Value}, rest: {S.update(b,r,9n) == goal : S.Value}) -> {S.update(a,r,9n) == goal : S.Value}:
  %Equal.sym(S.Value,a,b,same) : {S.update(_,r,9n) == goal : S.Value}
  rest

def counted(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +few: P.Few(count)) ->
  {M.counted(S.Good{C.content(nodes,slots,direct,extras,count)}) == S.Good{C.content(nodes,slots,direct,extras,1n+count)} : S.Value}:
  raised(M.following(S.word(count)),S.word(1n+count),S.Good{C.content(nodes,slots,direct,extras,count)},S.Good{C.content(nodes,slots,direct,extras,1n+count)},P.following(count,few),{==})

# The three steps that record a row under its slot.
def after_store(+a: S.Value, +x: S.Atom, +id: S.Value, +row: S.Value, +goal: S.Value, same: {a == S.Good{x} : S.Value},
                rest: {S.chain(M.append(S.Good{x},id),+r => S.chain(M.counted(r),+r => M.finished(row,r))) == goal : S.Value}) ->
  {S.chain(a,+r => S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(row,r)))) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},same) : {S.chain(_,+r => S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(row,r)))) == goal : S.Value}
  rest

def after_append(+a: S.Value, +x: S.Atom, +row: S.Value, +goal: S.Value, same: {a == S.Good{x} : S.Value}, rest: {S.chain(M.counted(S.Good{x}),+r => M.finished(row,r)) == goal : S.Value}) ->
  {S.chain(a,+r => S.chain(M.counted(r),+r => M.finished(row,r))) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},same) : {S.chain(_,+r => S.chain(M.counted(r),+r => M.finished(row,r))) == goal : S.Value}
  rest

def after_count(+a: S.Value, +x: S.Atom, +row: S.Value, same: {a == S.Good{x} : S.Value}) -> {S.chain(a,+r => M.finished(row,r)) == M.finished(row,S.Good{x}) : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},same) : {S.chain(_,+r => M.finished(row,r)) == M.finished(row,S.Good{x}) : S.Value}
  {==}

def probe_in(+r: S.Value, +a: S.Value, +b: S.Value, +row: S.Value, +goal: S.Value, same: {a == b : S.Value}, rest: {M.store(r,6n,b,row) == goal : S.Value}) -> {M.store(r,6n,a,row) == goal : S.Value}:
  %Equal.sym(S.Value,a,b,same) : {M.store(r,6n,_,row) == goal : S.Value}
  rest

def opened(+l: S.Value, +a: S.Atom, same: {l == S.Good{a} : S.Value}, -f: @+v:S.Value -> S.Value) -> {S.bind(l,f) == f(S.Good{a}) : S.Value}:
  %Equal.sym(S.Value,l,S.Good{a},same) : {S.bind(_,f) == f(S.Good{a}) : S.Value}
  {==}

def unfolded(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value, +n: Nat, same: {S.length(S.member(r,8n)) == S.word(n) : S.Value}) ->
  {M.recorded(checked,r,id,key) == S.chain(M.store(r,6n,M.probe(checked,r,key),S.word(n)),+r => S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(S.word(n),r)))) : S.Value}:
  opened(S.length(S.member(r,8n)),S.Word{n},same,+row => S.chain(M.store(r,6n,M.probe(checked,r,key),row),+r => S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(row,r)))))

# A new row is recorded under the slot of its key.
def recorded(+checked: Bool, +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
             +few: P.Few(S.rows(extras)), +some: P.Few(count), +narrow: Narrow(id), +ready: Q.Ready(slots,S.rows(extras)),
             slot: +Sigma<{M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(id)) == S.word(X.position(h,slots,extras,id)) : S.Value}, _ =>
               {Nat.is_lt(X.position(h,slots,extras,id),S.rows(slots)) == True{} : Bool}>) ->
  {M.recorded(checked,X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) ==
   M.finished(S.word(S.rows(extras)),S.Good{C.content(nodes,X.put(slots,X.position(h,slots,extras,id),1n+S.rows(extras)),direct,X.added(extras,id),1n+count)}) : S.Value}:
  (+found,+inside) = slot
  +n = S.rows(extras)
  +j = X.position(h,slots,extras,id)
  +r = X.record(nodes,slots,direct,extras,count)
  +one = C.content(nodes,X.put(slots,j,1n+n),direct,extras,count)
  +two = C.content(nodes,X.put(slots,j,1n+n),direct,X.added(extras,id),count)
  +three = C.content(nodes,X.put(slots,j,1n+n),direct,X.added(extras,id),1n+count)
  +goal = M.finished(S.word(n),S.Good{three})
  %Equal.sym(S.Value,M.recorded(checked,r,S.word(id),S.word(id)),S.chain(M.store(r,6n,M.probe(checked,r,S.word(id)),S.word(n)),+r => S.chain(M.append(r,S.word(id)),+r => S.chain(M.counted(r),+r => M.finished(S.word(n),r)))),
      unfolded(checked,r,S.word(id),S.word(id),n,{==})) : {_ == goal : S.Value}
  after_store(M.store(r,6n,M.probe(checked,r,S.word(id)),S.word(n)),one,S.word(id),S.word(n),goal,
    probe_in(r,M.probe(checked,r,S.word(id)),S.word(j),S.word(n),S.Good{one},found,P.slot_stored(nodes,slots,direct,extras,count,j,n,few,inside)),
    after_append(M.append(S.Good{one},S.word(id)),two,S.word(n),goal,appended(nodes,X.put(slots,j,1n+n),direct,extras,count,id,narrow),
      after_count(M.counted(S.Good{two}),three,S.word(n),counted(nodes,X.put(slots,j,1n+n),direct,X.added(extras,id),count,some))))

def compared(+x: S.Value, +m: Nat, +l: S.Value, +n: Nat, one: {x == S.word(m) : S.Value}, two: {l == S.word(n) : S.Value}, a: P.Low(m), b: P.Low(n)) ->
  {S.binary(S.SignedGe{},S.Exact{},x,l) == S.bit(Bool.not(Nat.is_lt(m,n))) : S.Value}:
  %Equal.sym(S.Value,x,S.word(m),one) : {S.binary(S.SignedGe{},S.Exact{},_,l) == S.bit(Bool.not(Nat.is_lt(m,n))) : S.Value}
  %Equal.sym(S.Value,l,S.word(n),two) : {S.binary(S.SignedGe{},S.Exact{},S.word(m),_) == S.bit(Bool.not(Nat.is_lt(m,n))) : S.Value}
  P.most(m,n,a,b)

def load(+r: S.Value) -> {M.crowded(r) == S.binary(S.SignedGe{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.member(r,9n),S.word(2n)),S.length(S.member(r,6n))) : S.Value}:
  {==}

def wide(+n: Nat, few: P.Few(n)) -> P.Low(Z.twice(n)):
  E.above(32n,31n,Z.twice(n),C.fits(n,few))

def crowded(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +some: P.Few(count), +small: P.Few(S.rows(slots))) ->
  {M.crowded(X.record(nodes,slots,direct,extras,count)) == S.bit(X.crowded(slots,count)) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  %Equal.sym(S.Value,M.crowded(r),S.binary(S.SignedGe{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.member(r,9n),S.word(2n)),S.length(S.member(r,6n))),load(r)) :
    {_ == S.bit(Bool.not(Nat.is_lt(Z.twice(count),S.rows(slots)))) : S.Value}
  compared(S.binary(S.SignedMul{False{}},S.Exact{},S.member(r,9n),S.word(2n)),Z.twice(count),S.length(S.member(r,6n)),S.rows(slots),
    C.scaled(S.member(r,9n),count,{==},some),{==},wide(count,some),P.low(S.rows(slots),small))

# Either the table is rebuilt or it can be searched as it is.
def Fit(b: Bool, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>) -> Data:
  match b:
    case True{}: C.Room(slots,extras)
    case False{}: Q.Ready(slots,S.rows(extras))

def table(b: Bool, +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,b,X.rebuilt(h,slots,extras),slots)

def searchable(b: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +few: P.Few(S.rows(extras)), +fit: Fit(b,slots,extras)) ->
  Q.Ready(table(b,h,slots,extras),S.rows(extras)):
  match b:
    case True{}: R.ready(w,depth,X.rebuilt(h,slots,extras),S.rows(extras),0n,C.after(w,h,slots,extras,few,C.started(w,depth,slots,extras,fit)))
    case False{}: fit

def ratio(+c: S.Value, +b: Bool, +x: S.Value, +y: S.Value, +goal: S.Value, same: {c == S.bit(b) : S.Value}, rest: {S.choose(S.bit(b),x,y) == goal : S.Value}) -> {S.choose(c,x,y) == goal : S.Value}:
  %Equal.sym(S.Value,c,S.bit(b),same) : {S.choose(_,x,y) == goal : S.Value}
  rest

def picked(b: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +few: P.Few(S.rows(extras)), +small: P.Few(S.rows(slots)), +fit: Fit(b,slots,extras)) ->
  {S.choose(S.bit(b),M.rebuilt(checked,X.record(nodes,slots,direct,extras,count)),X.record(nodes,slots,direct,extras,count)) == S.Good{C.content(nodes,table(b,h,slots,extras),direct,extras,count)} : S.Value}:
  match b:
    case True{}: C.rebuilt(checked,w,depth,h,hash,nodes,slots,direct,extras,count,few,small,C.started(w,depth,slots,extras,fit))
    case False{}: {==}

def refreshed(+b: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
              +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +full: {X.crowded(slots,count) == b : Bool}, +fit: Fit(b,slots,extras)) ->
  {S.choose(M.crowded(X.record(nodes,slots,direct,extras,count)),M.rebuilt(checked,X.record(nodes,slots,direct,extras,count)),X.record(nodes,slots,direct,extras,count)) == S.Good{C.content(nodes,table(b,h,slots,extras),direct,extras,count)} : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  ratio(M.crowded(r),b,M.rebuilt(checked,r),r,S.Good{C.content(nodes,table(b,h,slots,extras),direct,extras,count)},
    %full : {M.crowded(r) == S.bit(_) : S.Value} crowded(nodes,slots,direct,extras,count,some,small),
    picked(b,checked,w,depth,h,hash,nodes,slots,direct,extras,count,few,small,fit))

def carried(+checked: Bool, +a: S.Value, +x: S.Atom, +id: S.Value, +goal: S.Value, same: {a == S.Good{x} : S.Value}, rest: {M.recorded(checked,S.Good{x},id,id) == goal : S.Value}) ->
  {S.chain(a,+r => M.recorded(checked,r,id,id)) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},same) : {S.chain(_,+r => M.recorded(checked,r,id,id)) == goal : S.Value}
  rest

# The record after a new row has been put in the table t.
def newer(+h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  X.record(nodes,X.put(t,X.position(h,t,extras,id),1n+S.rows(extras)),direct,X.added(extras,id),1n+count)

def placed(+checked: Bool, +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           +few: P.Few(S.rows(extras)), +some: P.Few(count), +narrow: Narrow(id), +ready: Q.Ready(t,S.rows(extras))) ->
  {M.recorded(checked,X.record(nodes,t,direct,extras,count),S.word(id),S.word(id)) == M.finished(S.word(S.rows(extras)),newer(h,nodes,t,direct,extras,count,id)) : S.Value}:
  recorded(checked,h,hash,nodes,t,direct,extras,count,id,few,some,narrow,ready,R.probed(checked,h,hash,nodes,t,direct,extras,count,id,ready))

def inserted(+b: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
             +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +narrow: Narrow(id), +full: {X.crowded(slots,count) == b : Bool}, +fit: Fit(b,slots,extras)) ->
  {M.inserted(checked,X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) == M.finished(S.word(S.rows(extras)),newer(h,nodes,table(b,h,slots,extras),direct,extras,count,id)) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +t = table(b,h,slots,extras)
  carried(checked,S.choose(M.crowded(r),M.rebuilt(checked,r),r),C.content(nodes,t,direct,extras,count),S.word(id),M.finished(S.word(S.rows(extras)),newer(h,nodes,t,direct,extras,count,id)),
    refreshed(b,checked,w,depth,h,hash,nodes,slots,direct,extras,count,few,some,small,full,fit),
    placed(checked,h,hash,nodes,t,direct,extras,count,id,few,some,narrow,searchable(b,w,depth,h,slots,extras,few,fit)))

def entry(+a: S.Value, +r: S.Value, +made: S.Value) -> {M.known(a,r,made) == S.choose(S.binary(S.Ne{},S.Exact{},a,S.word(0n)),M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r),made) : S.Value}:
  {==}

def returned(+a: S.Value, +b: S.Value, +r: S.Value, same: {a == b : S.Value}) -> {M.finished(a,r) == M.finished(b,r) : S.Value}:
  %same : {M.finished(a,r) == M.finished(_,r) : S.Value} {==}

def decided(b: Bool, +x: S.Value, +y: S.Value) -> {S.choose(S.bit(b),x,y) == Bool.pick(S.Value,b,x,y) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def shown(+b: Bool, +c: S.Value, +x: S.Value, +y: S.Value, same: {c == S.bit(b) : S.Value}) -> {S.choose(c,x,y) == Bool.pick(S.Value,b,x,y) : S.Value}:
  %Equal.sym(S.Value,c,S.bit(b),same) : {S.choose(_,x,y) == Bool.pick(S.Value,b,x,y) : S.Value}
  decided(b,x,y)

def nonzero(+k: Nat) -> {S.binary(S.Ne{},S.Exact{},S.word(1n+k),S.word(0n)) == S.bit(True{}) : S.Value}:
  {==}

def smaller(+k: Nat, +low: {Z.high(31n,1n+k) == False{} : Bool}) ->
  {S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},S.word(1n+k),S.word(1n))) == S.word(k) : S.Value}:
  V.offset(k,S.Exact{},low)

def previous(+k: Nat, +r: S.Value, +low: {Z.high(31n,1n+k) == False{} : Bool}) ->
  {M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},S.word(1n+k),S.word(1n))),r) == M.finished(S.word(k),r) : S.Value}:
  returned(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},S.word(1n+k),S.word(1n))),S.word(k),r,smaller(k,low))

def reused(+k: Nat, +a: S.Value, +r: S.Value, +made: S.Value, +some: {S.binary(S.Ne{},S.Exact{},a,S.word(0n)) == S.bit(True{}) : S.Value}, +same: {M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r) == M.finished(S.word(k),r) : S.Value}) ->
  {M.known(a,r,made) == M.finished(S.word(k),r) : S.Value}:
  %Equal.sym(S.Value,M.known(a,r,made),S.choose(S.binary(S.Ne{},S.Exact{},a,S.word(0n)),M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r),made),entry(a,r,made)) : {_ == M.finished(S.word(k),r) : S.Value}
  %Equal.sym(S.Value,S.choose(S.binary(S.Ne{},S.Exact{},a,S.word(0n)),M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r),made),M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r),shown(True{},S.binary(S.Ne{},S.Exact{},a,S.word(0n)),M.finished(S.widen32(S.calculate_at(31n,S.Minus{},False{},S.Exact{},a,S.word(1n))),r),made,some)) : {_ == M.finished(S.word(k),r) : S.Value}
  same

def unknown(+r: S.Value, +made: S.Value) -> {M.known(S.word(0n),r,made) == made : S.Value}:
  {==}

def named(+k: Nat, +r: S.Value, +fresh: Nat, +new: S.Value) -> {M.finished(S.word(k),r) == X.answer(1n+k,fresh,r,new) : S.Value}:
  {==}

def again(+k: Nat, +r: S.Value, +low: {Z.high(31n,1n+k) == False{} : Bool}, +made: S.Value) ->
  {M.known(S.word(1n+k),r,made) == M.finished(S.word(k),r) : S.Value}:
  reused(k,S.word(1n+k),r,made,nonzero(k),previous(k,r,low))

def continued(+k: Nat, +r: S.Value, +fresh: Nat, +new: S.Value, +low: {Z.high(31n,1n+k) == False{} : Bool}, +made: S.Value) ->
  {M.known(S.word(1n+k),r,made) == X.answer(1n+k,fresh,r,new) : S.Value}:
  %named(k,r,fresh,new) : {M.known(S.word(1n+k),r,made) == _ : S.Value}
  again(k,r,low,made)

# A known entry names its row, and zero stands for no entry.
def known(e: Nat, +r: S.Value, +fresh: Nat, +new: S.Value, +low: {Z.high(31n,e) == False{} : Bool}, +made: S.Value, +same: {made == M.finished(S.word(fresh),new) : S.Value}) ->
  {M.known(S.word(e),r,made) == X.answer(e,fresh,r,new) : S.Value}:
  match e:
    case 0n:
      %Equal.sym(S.Value,M.known(S.word(0n),r,made),made,unknown(r,made)) : {_ == M.finished(S.word(fresh),new) : S.Value}
      same
    case 1n+ +k: continued(k,r,fresh,new,low,made)
