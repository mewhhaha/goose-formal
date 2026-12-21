import Base
import ./Bits.bend as B
import ./FlagField.bend as Flag
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./MemoRows.bend as M
import ./RegionCache.bend as E
import ./RegionCode.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeLoad.bend as H
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./SizeTotal.bend as U
import ./Wasm.bend as W

# Split the optimized suffix at its three stores. Both the hot and
# stale-tag path reach the width store with the original i64 in local 3.
def code() -> W.Code:
  A.after(5n,C.main())

def prepare() -> W.Code:
  A.take(7n,code(),W.End{})

def tail() -> W.Code:
  A.after(7n,code())

def write(width: Bool) -> W.Code:
  match width:
    case True{}: A.take(45n,tail(),W.End{})
    case False{}: A.after(45n,tail())

def start(+ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,v: W.Slot,m: Nat) -> W.Flow:
  H.load(A.after(3n,prepare()),W.SetAt{7n,p,ls},ys,v,m)

def trial(+bound: Cmp,miss: Bool,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>) -> L.View:
  +inside = Cmp.is_lt(bound)
  +hit = L.live(ls,R.state(ys))
  +clear = L.live(ls,R.state(zs))
  +reset = Bool.pick(L.View,inside,Bool.pick(L.View,inside,clear,L.SizeStop{}),L.SizeStop{})
  Bool.pick(L.View,Cmp.is_ge(bound),L.SizeStop{},
    Bool.pick(L.View,inside,Bool.pick(L.View,Bool.not(miss),hit,reset),L.SizeStop{}))

def check(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {L.look(start(ls,ys,R.owner(a,xs),W.Long{i},m)) ==
    trial(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),ls,ys,M.reset(ys,i,B.low(32n,i))) : L.View}:
  {==}

def valid(+bound: Cmp,+miss: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          ok: {Cmp.is_lt(bound) == True{} : Bool}) ->
  {trial(bound,miss,ls,ys,zs) == L.live(ls,R.state(Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys))) : L.View}:
  match bound miss:
    case LT{} True{}: {==}
    case LT{} False{}: {==}
    case EQ{} b: U.impossible({L.SizeStop{} == L.live(ls,R.state(Bool.pick(List<&2,List<&2,Nat>>,b,zs,ys))) : L.View},ok)
    case GT{} b: U.impossible({L.SizeStop{} == L.live(ls,R.state(Bool.pick(List<&2,List<&2,Nat>>,b,zs,ys))) : L.View},ok)

def clean(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {L.look(W.exec(prepare(),R.start(ls,ys),m)) == L.live(ls,R.state(E.prepared(ys,i))) : L.View}:
  +p = R.owner(a,xs)
  +test = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  +bound = Nat.cmp(i,S.rows(R.initial(a)))
  +zs = M.reset(ys,i,B.low(32n,i))
  +out = L.live(ls,R.state(E.prepared(ys,i)))
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) : {L.look(H.load(A.after(1n,prepare()),ls,ys,_,m)) == out : L.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {L.look(start(ls,ys,p,_,m)) == out : L.View}
  Equal.trans(L.View,L.look(start(ls,ys,p,W.Long{i},m)),trial(bound,test,ls,ys,zs),out,
    check(a,xs,ys,i,ls,m),valid(bound,test,ls,ys,zs,inside))

# The width and flag stores share the same checked address calculation.
def frame(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{4n,H.table(h),W.SetAt{7n,h,ls}}

def probe(width: Bool,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  H.load(A.after(18n,write(width)),frame(p,ls),ys,v,m)

def address(width: Bool,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  +s : W.Stack = W.Push{H.base(H.table(H.header(p))),W.EmptyStack{}}
  W.exec(A.after(26n,write(width)),W.push(v,frame(p,ls),s,R.state(ys)),m)

def enter(+width: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat) ->
  {F.path(H.load(A.after(1n,write(width)),ls,ys,R.owner(a,xs),m)) ==
   F.path(probe(width,R.owner(a,xs),ls,ys,W.get(ls,1n),m)) : W.Flow}:
  match width:
    case True{}: {==}
    case False{}: {==}

def mid(+width: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(probe(width,R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},
     F.path(address(width,R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  match width:
    case True{}: {==}
    case False{}: {==}

def begin(+width: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {W.exec(write(width),R.start(ls,ys),m) == H.load(A.after(1n,write(width)),ls,ys,W.get(ls,0n),m) : W.Flow}:
  match width:
    case True{}: {==}
    case False{}: {==}

def reached(+bound: Cmp,+f: W.Flow,ok: {Cmp.is_lt(bound) == True{} : Bool}) ->
  {Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},f) == f : W.Flow}:
  match bound:
    case LT{}: {==}
    case EQ{}: U.impossible({W.Trap{} == f : W.Flow},ok)
    case GT{}: U.impossible({W.Trap{} == f : W.Flow},ok)

def position(+width: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(write(width),R.start(ls,ys),m)) == F.path(address(width,R.owner(a,xs),ls,ys,W.Long{i},m)) : W.Flow}:
  +p = R.owner(a,xs)
  +bound = Nat.cmp(i,S.rows(R.initial(a)))
  +c = write(width)
  +target = F.path(address(width,p,ls,ys,W.Long{i},m))
  +first = H.load(A.after(1n,c),ls,ys,W.get(ls,0n),m)
  +next = F.path(address(width,p,ls,ys,W.get(ls,1n),m))
  %Equal.sym(W.Flow,W.exec(c,R.start(ls,ys),m),first,begin(width,ls,ys,m)) : {F.path(_) == target : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) : {F.path(H.load(A.after(1n,c),ls,ys,_,m)) == target : W.Flow}
  %Equal.sym(W.Flow,F.path(H.load(A.after(1n,c),ls,ys,p,m)),F.path(probe(width,p,ls,ys,W.get(ls,1n),m)),
    enter(width,a,xs,ys,ls,m)) : {_ == target : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {F.path(probe(width,p,ls,ys,_,m)) == target : W.Flow}
  %Equal.sym(W.Flow,F.path(probe(width,p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},next),
    mid(width,a,xs,ys,i,ls,m)) : {_ == target : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},F.path(address(width,p,ls,ys,_,m))) == target : W.Flow}
  reached(bound,target,inside)

def pointer(t: W.Slot,i: Nat,off: Nat) -> W.Slot:
  match t:
    case W.Rows{_,stride,cols,_}: W.Existing{i,W.RowData{stride,cols},off}
    case _: W.Unknown{}

def width_load(+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,i: Nat,v: W.Slot,m: Nat) -> W.Flow:
  locals : W.Locals = W.SetAt{7n,pointer(H.table(H.header(p)),i,176n),frame(p,ls)}
  H.load(A.after(38n,write(True{})),locals,ys,v,m)

def width_at(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(address(True{},R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),
     F.path(width_load(R.owner(a,xs),ls,ys,i,W.get(ls,3n),m)),W.Trap{}) : W.Flow}:
  {==}

def written(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat) ->
  {L.look(width_load(R.owner(a,xs),ls,ys,i,W.Long{w},m)) ==
   L.live(ls,R.state(S.replaced(ys,i,27n,B.low(32n,w)))) : L.View}:
  {==}

def return_value(+p: W.Slot,ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+i: Nat,v: W.Slot,m: Nat) -> K.Read:
  address = pointer(H.table(H.header(p)),i,164n)
  value : W.Slot = W.Pattern{Flag.raise_bit(20n,11n,M.bits(ys,i))}
  locals : W.Locals = W.SetAt{8n,value,W.SetAt{7n,address,frame(p,ls)}}
  K.read(H.load(A.after(50n,write(False{})),locals,E.mark(ys,i),v,m))

def flagged(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(address(False{},R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(K.Read,Nat.is_lt(i,S.rows(R.initial(a))),return_value(R.owner(a,xs),ls,ys,i,W.get(ls,3n),m),K.Aborted{}) : K.Read}:
  {==}

def path(+f: W.Flow) -> {K.read(f) == K.read(F.path(f)) : K.Read}:
  match f:
    case W.Fork{True{},a,b}: path(a)
    case W.Fork{False{},a,b}: path(b)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def use(+f: W.Flow,+g: W.Flow,+v: K.Read,eq: {F.path(f) == F.path(g) : W.Flow},ok: {K.read(g) == v : K.Read}) ->
  {K.read(f) == v : K.Read}:
  %Equal.sym(K.Read,K.read(f),K.read(F.path(f)),path(f)) : {_ == v : K.Read}
  %Equal.sym(W.Flow,F.path(f),F.path(g),eq) : {K.read(_) == v : K.Read}
  %path(g) : {_ == v : K.Read}
  ok

def width(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          acc: {W.get(ls,3n) == W.Long{w} : W.Slot},+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {L.look(W.exec(write(True{}),R.start(ls,ys),m)) ==
   L.live(ls,R.state(S.replaced(ys,i,27n,B.low(32n,w)))) : L.View}:
  +p = R.owner(a,xs)
  +bound = Nat.is_lt(i,S.rows(R.initial(a)))
  +out = L.live(ls,R.state(S.replaced(ys,i,27n,B.low(32n,w))))
  +first = W.exec(write(True{}),R.start(ls,ys),m)
  +at = address(True{},p,ls,ys,W.Long{i},m)
  +next = width_load(p,ls,ys,i,W.get(ls,3n),m)
  +last = width_load(p,ls,ys,i,W.Long{w},m)
  L.use(first,last,out,Equal.trans(W.Flow,F.path(first),F.path(at),F.path(last),
    position(True{},a,xs,ys,i,ls,m,owner,key,inside),
    %Equal.sym(W.Flow,F.path(at),Bool.pick(W.Flow,bound,F.path(next),W.Trap{}),width_at(a,xs,ys,i,ls,m)) :
      {_ == F.path(last) : W.Flow}
    %Equal.sym(Bool,bound,True{},inside) : {Bool.pick(W.Flow,_,F.path(next),W.Trap{}) == F.path(last) : W.Flow}
    %acc : {F.path(next) == F.path(width_load(p,ls,ys,i,_,m)) : W.Flow}
    {==}),written(a,xs,ys,i,w,ls,m))

def flags(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,
          owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          acc: {W.get(ls,3n) == W.Long{w} : W.Slot},+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {K.read(W.exec(write(False{}),R.start(ls,ys),m)) == K.FoundSize{W.Long{w},R.state(E.mark(ys,i))} : K.Read}:
  +p = R.owner(a,xs)
  +at = address(False{},p,ls,ys,W.Long{i},m)
  +st = R.state(E.mark(ys,i))
  +out : K.Read = K.FoundSize{W.Long{w},st}
  +hit = return_value(p,ls,ys,i,W.get(ls,3n),m)
  +bound = Nat.is_lt(i,S.rows(R.initial(a)))
  use(W.exec(write(False{}),R.start(ls,ys),m),at,out,position(False{},a,xs,ys,i,ls,m,owner,key,inside),
    %Equal.sym(K.Read,K.read(at),Bool.pick(K.Read,bound,hit,K.Aborted{}),flagged(a,xs,ys,i,ls,m)) : {_ == out : K.Read}
    %Equal.sym(Bool,bound,True{},inside) : {Bool.pick(K.Read,_,hit,K.Aborted{}) == out : K.Read}
    %Equal.sym(W.Slot,W.get(ls,3n),W.Long{w},acc) : {return_value(p,ls,ys,i,_,m) == out : K.Read}
    {==})

# Each stage supplies an empty operand stack, a new table and the
# three live locals. No assumption about the scratch locals is needed.
def active(p: W.Slot,i: Nat,w: Nat,ys: List<&2,List<&2,Nat>>) -> L.View:
  L.LiveSize{p,W.Long{i},W.Long{w},R.state(ys)}

def live(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ls: W.Locals,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         acc: {W.get(ls,3n) == W.Long{w} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == active(R.owner(a,xs),i,w,ys) : L.View}:
  +st = R.state(ys)
  +v = L.live(ls,st)
  %owner : {v == L.LiveSize{_,W.Long{i},W.Long{w},st} : L.View}
  %key : {v == L.LiveSize{W.get(ls,0n),_,W.Long{w},st} : L.View}
  %acc : {v == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}

def finish(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+f: W.Flow,+m: Nat,
           ok: L.Holds(active(R.owner(a,xs),i,w,ys),f),inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {K.read(W.exec(write(False{}),f,m)) == K.FoundSize{W.Long{w},R.state(E.mark(ys,i))} : K.Read}:
  (same,owner,key,acc) = ok
  +ls = L.frame(f)
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
    {K.read(W.exec(write(False{}),_,m)) == K.FoundSize{W.Long{w},R.state(E.mark(ys,i))} : K.Read}
  flags(a,xs,ys,i,w,ls,m,owner,key,acc,inside)

def store(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+f: W.Flow,+m: Nat,
          ok: L.Holds(active(R.owner(a,xs),i,w,E.prepared(ys,i)),f),
          +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {K.read(W.exec(tail(),f,m)) == K.FoundSize{W.Long{w},R.state(E.changed(ys,i,w))} : K.Read}:
  (same,owner,key,acc) = ok
  +ls = L.frame(f)
  +owner : {W.get(ls,0n) == R.owner(a,xs) : W.Slot} = owner
  +key : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +acc : {W.get(ls,3n) == W.Long{w} : W.Slot} = acc
  +zs = E.prepared(ys,i)
  +us = E.stored(ys,i,w)
  +v = active(R.owner(a,xs),i,w,us)
  +r = R.start(ls,zs)
  +g = W.exec(write(True{}),r,m)
  +out : K.Read = K.FoundSize{W.Long{w},R.state(E.changed(ys,i,w))}
  %Equal.sym(W.Flow,f,r,same) : {K.read(W.exec(tail(),_,m)) == out : K.Read}
  %Equal.sym(W.Flow,W.exec(tail(),r,m),W.exec(write(False{}),g,m),
    J.compose(J.prefix(write(True{})),write(False{}),r,m)) : {K.read(_) == out : K.Read}
  use(W.exec(write(False{}),g,m),W.exec(write(False{}),F.path(g),m),out,F.through(write(False{}),g,m),
    finish(a,xs,us,i,w,F.path(g),m,L.evidence(g,v,Equal.trans(L.View,L.look(g),L.live(ls,R.state(us)),v,
      width(a,xs,zs,i,w,ls,m,owner,key,acc,inside),live(a,xs,us,i,w,ls,owner,key,acc))),inside))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            acc: {W.get(ls,3n) == W.Long{w} : W.Slot},+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {K.read(W.exec(A.after(5n,C.main()),R.start(ls,ys),m)) ==
   K.FoundSize{W.Long{w},R.state(E.changed(ys,i,w))} : K.Read}:
  +zs = E.prepared(ys,i)
  +v = active(R.owner(a,xs),i,w,zs)
  +r = R.start(ls,ys)
  +g = W.exec(prepare(),r,m)
  +out : K.Read = K.FoundSize{W.Long{w},R.state(E.changed(ys,i,w))}
  %Equal.sym(W.Flow,W.exec(code(),r,m),W.exec(tail(),g,m),J.compose(J.prefix(prepare()),tail(),r,m)) :
    {K.read(_) == out : K.Read}
  use(W.exec(tail(),g,m),W.exec(tail(),F.path(g),m),out,F.through(tail(),g,m),
    store(a,xs,ys,i,w,F.path(g),m,L.evidence(g,v,Equal.trans(L.View,L.look(g),L.live(ls,R.state(zs)),v,
      clean(a,xs,ys,i,ls,m,owner,key,inside),live(a,xs,zs,i,w,ls,owner,key,acc))),inside))
