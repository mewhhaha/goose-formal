import Base
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeFold.bend as X
import ./SpongeFollow.bend as J
import ./SpongeMix.bend as H
import ./SpongePrepare.bend as D
import ./SpongeRound.bend as N
import ./SpongeReply.bend as Reply
import ./SpongeRun.bend as R
import ./SpongeSeat.bend as E
import ./SpongeStage.bend as G
import ./SpongeStart.bend as Q
import ./SpongeStore.bend as V
import ./SpongeText.bend as T
import ./SpongeTrip.bend as K
import ./SpongeWhole.bend as Y
import ./Wasm.bend as W

# The test before the tail loop leaves the block when no bytes are left.
def head(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.front(6n,D.tail(),rest),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{0n,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w)},F.path(W.limited_in(rest,D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u))) : W.Flow}:
  +cond = Cmp.is_ge(Z.compare(pos,S.count(xs)))
  +off : W.Flow = W.Jump{0n,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w)}
  +on : W.Flow = D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)
  %Equal.sym(W.Flow,W.limited_in(rest,W.Fork{cond,off,on},m,l,u),W.Fork{cond,W.limited_in(rest,off,m,l,u),W.limited_in(rest,on,m,l,u)},F.split_limit(rest,cond,off,on,m,u,l)) :
    {F.path(_) == Bool.pick(W.Flow,cond,off,F.path(W.limited_in(rest,on,m,l,u))) : W.Flow}
  %Equal.sym(W.Flow,W.limited_in(rest,off,m,l,u),off,Y.skipped(rest,0n,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w),m,l,u)) :
    {F.path(W.Fork{cond,_,W.limited_in(rest,on,m,l,u)}) == Bool.pick(W.Flow,cond,off,F.path(W.limited_in(rest,on,m,l,u))) : W.Flow}
  X.join(Z.compare(pos,S.count(xs)),off,W.limited_in(rest,on,m,l,u))

def cut() -> {O.front(6n,D.tail(),O.back(6n,D.tail())) == D.tail() : W.Code}: {==}

def tested(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{0n,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w)},F.path(W.limited_in(O.back(6n,D.tail()),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u))) : W.Flow}:
  %cut() : {F.path(W.limited_in(_,D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{0n,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w)},F.path(W.limited_in(O.back(6n,D.tail()),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u))) : W.Flow}
  head(O.back(6n,D.tail()),a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u)

def chosen(+q: Reply.Reader, x: Cmp, +f: W.Flow, +ls: W.Locals, +st: W.State, +on: W.Flow, +m: Nat, +l: Nat, +u: Nat, +yes: S.Value, +no: S.Value,
           ok: {F.path(f) == Bool.pick(W.Flow,Cmp.is_ge(x),W.Jump{0n,ls,st},F.path(on)) : W.Flow},
           stop: {Y.seen(q,W.Jump{0n,ls,st},m,l,u) == no : S.Value}, go: {Y.seen(q,on,m,l,u) == yes : S.Value}) ->
  {Y.seen(q,f,m,l,u) == S.choose(S.bit(Cmp.is_lt(x)),yes,no) : S.Value}:
  match x:
    case LT{}: Equal.trans(S.Value,Y.seen(q,f,m,l,u),Y.seen(q,on,m,l,u),yes,Y.equal(q,f,on,m,l,u,ok),go)
    case EQ{}: Equal.trans(S.Value,Y.seen(q,f,m,l,u),Y.seen(q,W.Jump{0n,ls,st},m,l,u),no,Y.equal(q,f,W.Jump{0n,ls,st},m,l,u,ok),stop)
    case GT{}: Equal.trans(S.Value,Y.seen(q,f,m,l,u),Y.seen(q,W.Jump{0n,ls,st},m,l,u),no,Y.equal(q,f,W.Jump{0n,ls,st},m,l,u,ok),stop)

def readable(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> {X.reads(D.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)) == X.values(xs,ptr,r,h,0n,0n,pos) : List<&2,W.Slot>}: {==}

def packed(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {Y.seen(q,W.limited_in(O.back(6n,D.tail()),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u),m,l,u) == R.tail(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos,0n,0n) : S.Value}:
  +s : T.Sponge = D.lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)
  +e = D.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)
  +x = W.limited_in(O.back(6n,D.tail()),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)
  +y = W.limited_in(O.back(18n,D.tail()),D.ending(s,e),m,l,u)
  +out = R.tail(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos,0n,0n)
  Equal.trans(S.Value,Y.seen(q,x,m,l,u),Y.seen(q,y,m,l,u),out,Y.equal(q,x,y,m,l,u,D.chain0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u)),
    %Equal.sym(T.Sponge,s,T.Lanes{a,b,c,d,w},D.kept(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)) : {Y.seen(q,W.limited_in(O.back(18n,D.tail()),D.ending(_,e),m,l,u),m,l,u) == out : S.Value}
    Y.packing(q,a,b,c,d,w,xs,ptr,r,h,0n,0n,pos,e,readable(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u))

def ends(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {Y.seen(q,W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u),m,l,u) == R.finish(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos) : S.Value}:
  +s : T.Sponge = T.Lanes{a,b,c,d,w}
  chosen(q,Z.compare(pos,S.count(xs)),W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u),D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w),W.limited_in(O.back(6n,D.tail()),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u),m,l,u,
    R.tail(l,S.Modulo{m},xs,s,pos,0n,0n),S.Good{T.record(s)},tested(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u),Y.exits(q,D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),a,b,c,d,w,m,l,u),packed(q,a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u))

# The five stores, and the last block of the function.
def kept(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> {V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok) == D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls) : W.Locals}: {==}

def opened() -> {W.Block{D.tail(),Y.closing()} == O.back(148n,O.root()) : W.Code}: {==}

def fallen(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.back(148n,O.root()),V.ending(V.lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) ==
    F.path(W.limited_in(Y.closing(),W.leave(W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)),m,l,u)) : W.Flow}:
  +to = F.path(W.limited_in(Y.closing(),W.leave(W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)),m,l,u))
  %Equal.sym(T.Sponge,V.lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),T.Lanes{a,b,c,d,w},V.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)) :
    {F.path(W.limited_in(O.back(148n,O.root()),V.ending(_,V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) == to : W.Flow}
  %Equal.sym(W.Locals,V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),kept(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)) :
    {F.path(W.limited_in(O.back(148n,O.root()),V.ending(T.Lanes{a,b,c,d,w},_),m,l,u)) == to : W.Flow}
  %opened() : {F.path(W.limited_in(_,V.ending(T.Lanes{a,b,c,d,w},D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)),m,l,u)) == to : W.Flow}
  G.enter(D.tail(),Y.closing(),D.stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),O.editing(a,b,c,d,w),m,l,u)

def rest() -> W.Code: O.back(77n,O.root())

def result(+q: Reply.Reader, f: W.Flow, +m: Nat, +l: Nat, +u: Nat) -> S.Value: Reply.reply(q,W.limited_in(rest(),W.leave(f),m,l,u),m,l,u)

def filled(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {result(q,W.Jump{0n,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),O.editing(oa,ob,oc,od,ok)},m,l,u) ==
    R.finish(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos) : S.Value}:
  +x = W.limited_in(rest(),V.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)
  +y = W.limited_in(O.back(148n,O.root()),V.ending(V.lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)
  +z = W.limited_in(Y.closing(),W.leave(W.limited_in(D.tail(),D.at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)),m,l,u)
  Equal.trans(S.Value,Reply.reply(q,x,m,l,u),Reply.reply(q,z,m,l,u),R.finish(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos),
    Y.shown(q,x,z,m,l,u,Equal.trans(W.Flow,F.path(x),F.path(y),F.path(z),V.chain0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u),fallen(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u))),
    ends(q,a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u))

def broken(+q: Reply.Reader, +m: Nat, +l: Nat, +u: Nat) -> {result(q,W.Trap{},m,l,u) == S.Fault{} : S.Value}:
  match q:
    case Reply.Alone{}:
      %Equal.sym(W.Flow,W.limited_in(rest(),W.Trap{},m,l,u),W.Trap{},Y.stopped(rest(),m,l,u)) : {Reply.reply(Reply.Alone{},_,m,l,u) == S.Fault{} : S.Value}
      {==}
    case Reply.Caller{+after}:
      %Equal.sym(W.Flow,W.limited_in(rest(),W.Trap{},m,l,u),W.Trap{},Y.stopped(rest(),m,l,u)) : {Reply.reply(Reply.Caller{after},_,m,l,u) == S.Fault{} : S.Value}
      {==}

# After the block loop the machine computes what the law says.
def ended(+q: Reply.Reader, x: K.Done, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {result(q,K.flow(r,h,xs,ptr,lim,O.editing(oa,ob,oc,od,ok),x),m,l,u) == J.value(l,S.Modulo{m},xs,x) : S.Value}:
  match x:
    case K.Out{T.Lanes{+a,+b,+c,+d,+w},+pos,+ls}: filled(q,a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u)
    case K.Stuck{}: broken(q,m,l,u)

def flows(x: K.Done, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +st: W.State) ->
  {F.path(K.flow(r,h,xs,ptr,lim,st,x)) == K.flow(r,h,xs,ptr,lim,st,x) : W.Flow}:
  match x:
    case K.Out{T.Lanes{a,b,c,d,w},pos,ls}: {==}
    case K.Stuck{}: {==}

def limit(s: T.Sponge, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +pos: Nat, +ls: W.Locals, same: N.Next(r,h,xs,ptr,lim,s,pos,ls)) ->
  {W.get(ls,20n) == W.Long{lim} : W.Slot}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+w}:
      %Equal.sym(List<&2,W.Slot>,H.reads(ls),H.values(r,h,xs,ptr,lim,a,b,c,d,w,pos),same) : {Y.nth(2n,_) == W.Long{lim} : W.Slot}
      {==}

def block_code() -> {W.Block{W.Loop{O.ops(),W.End{}},rest()} == O.back(76n,O.root()) : W.Code}: {==}

# From the block loop to the end of the function.
def looped(+q: Reply.Reader, +s: T.Sponge, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +same: N.Next(r,h,xs,ptr,lim,s,0n,ls), +m: Nat, +l: Nat, +u: Nat) ->
  {Reply.reply(q,W.limited_in(O.back(76n,O.root()),W.Run{ls,W.EmptyStack{},O.editing(oa,ob,oc,od,ok)},m,l,u),m,l,u) ==
    R.blocks(l,l,S.Modulo{m},xs,lim,s,0n) : S.Value}:
  +st = O.editing(oa,ob,oc,od,ok)
  +run : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +first = W.limited_in(O.ops(),run,m,l,u)
  +goal = R.blocks(l,l,S.Modulo{m},xs,lim,s,0n)
  +turns = W.rounds(l,O.ops(),W.Jump{0n,ls,st},m)
  +done : K.Done = K.trips(l,r,h,xs,ptr,lim,s,0n,ls)
  +end = K.flow(r,h,xs,ptr,lim,st,done)
  %block_code() : {Reply.reply(q,W.limited_in(_,run,m,l,u),m,l,u) == goal : S.Value}
  %Equal.sym(W.Flow,W.limited_in(W.Block{W.Loop{O.ops(),W.End{}},rest()},run,m,l,u),W.limited_in(rest(),W.leave(W.bounded(O.ops(),ls,st,first,m,l)),m,l,u),Y.loops(O.ops(),rest(),ls,st,m,l,u)) :
    {Reply.reply(q,_,m,l,u) == goal : S.Value}
  %Equal.sym(W.Flow,W.bounded(O.ops(),ls,st,first,m,l),turns,Y.block_rounds(ls,st,first,lim,m,l,limit(s,r,h,xs,ptr,lim,0n,ls,same))) :
    {result(q,_,m,l,u) == goal : S.Value}
  %J.follow(l,l,0n,r,h,xs,ptr,lim,s,0n,ls,m,E.start(61n)) : {result(q,turns,m,l,u) == _ : S.Value}
  %ended(q,done,xs,ptr,r,h,lim,oa,ob,oc,od,ok,m,l,u) : {result(q,turns,m,l,u) == _ : S.Value}
  Y.shown(q,W.limited_in(rest(),W.leave(turns),m,l,u),W.limited_in(rest(),W.leave(end),m,l,u),m,l,u,
    G.within(rest(),turns,end,m,l,u,
      %Equal.sym(W.Flow,F.path(end),end,flows(done,xs,ptr,r,h,lim,st)) : {F.path(turns) == _ : W.Flow}
      K.looped(l,r,h,xs,ptr,lim,s,0n,ls,st,m,same)))

# The whole function, from its first instruction.
def begun(+q: Reply.Reader, +s: T.Sponge, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +ls: W.Locals, +same: N.Next(r,h,xs,ptr,lim,s,0n,ls), +m: Nat, +l: Nat, +u: Nat) ->
  {Reply.reply(q,W.limited_in(O.back(76n,O.root()),Q.ending(s,ls),m,l,u),m,l,u) ==
    R.blocks(l,l,S.Modulo{m},xs,lim,s,0n) : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+w}: looped(q,T.Lanes{a,b,c,d,w},r,h,xs,ptr,lim,ls,a,b,c,d,w,same,m,l,u)

def whole(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {Reply.reply(q,W.limited_in(O.back(0n,O.root()),Q.at0(a,b,c,d,k,xs,ptr,r),m,l,u),m,l,u) ==
    R.whole(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,k}) : S.Value}:
  +lim = S.difference(64n,S.count(xs),8n)
  +s = Q.lanes0(a,b,c,d,k,xs,ptr,r)
  +e = Q.end0(a,b,c,d,k,xs,ptr,r)
  +x = W.limited_in(O.back(0n,O.root()),Q.at0(a,b,c,d,k,xs,ptr,r),m,l,u)
  +y = W.limited_in(O.back(76n,O.root()),Q.ending(s,e),m,l,u)
  %Q.absorbed(a,b,c,d,k,xs,ptr,r) : {Reply.reply(q,x,m,l,u) == R.blocks(l,l,S.Modulo{m},xs,lim,_,0n) : S.Value}
  Equal.trans(S.Value,Reply.reply(q,x,m,l,u),Reply.reply(q,y,m,l,u),R.blocks(l,l,S.Modulo{m},xs,lim,s,0n),
    Y.shown(q,x,y,m,l,u,Q.chain0(a,b,c,d,k,xs,ptr,r,m,l,u)),
    begun(q,s,r,I.fields(a,b,c,d,k),xs,ptr,lim,e,Q.next0(a,b,c,d,k,xs,ptr,r),m,l,u))
