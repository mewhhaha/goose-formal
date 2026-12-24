import Base
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./CallPath.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeCode.bend as O
import ./SpongeFold.bend as X
import ./SpongeFollow.bend as J
import ./SpongeLast.bend as L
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
import ./Wasm.bend as W

# What a flow of the last block means for the whole function.
def closing() -> W.Code: O.back(149n,O.root())

def seen(+q: Reply.Reader, f: W.Flow, +m: Nat, +l: Nat, +u: Nat) -> S.Value:
  Reply.reply(q,W.limited_in(closing(),W.leave(f),m,l,u),m,l,u)

def shown(+q: Reply.Reader, +x: W.Flow, +y: W.Flow, +m: Nat, +l: Nat, +u: Nat, +ok: {F.path(x) == F.path(y) : W.Flow}) -> {Reply.reply(q,x,m,l,u) == Reply.reply(q,y,m,l,u) : S.Value}:
  Reply.shown(q,x,y,m,l,u,ok)

def equal(+q: Reply.Reader, +f: W.Flow, +g: W.Flow, +m: Nat, +l: Nat, +u: Nat, ok: {F.path(f) == F.path(g) : W.Flow}) -> {seen(q,f,m,l,u) == seen(q,g,m,l,u) : S.Value}:
  shown(q,W.limited_in(closing(),W.leave(f),m,l,u),W.limited_in(closing(),W.leave(g),m,l,u),m,l,u,G.within(closing(),f,g,m,l,u,ok))

def ended() -> {W.Step{W.Br{0n},W.End{}} == closing() : W.Code}: {==}

# The function returns the five words of the record.
def out(+q: Reply.Reader, +ls: W.Locals, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {seen(q,W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,w)},m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}:
  match q:
    case Reply.Alone{}:
      %ended() : {Reply.reply(Reply.Alone{},W.limited_in(_,W.leave(W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,w)}),m,l,u),m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}
      {==}
    case Reply.Caller{+after}:
      %ended() : {Reply.reply(Reply.Caller{after},W.limited_in(_,W.leave(W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,w)}),m,l,u),m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}
      {==}

def exits(+q: Reply.Reader, +ls: W.Locals, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {seen(q,W.Jump{0n,ls,O.editing(a,b,c,d,w)},m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}:
  match q:
    case Reply.Alone{}:
      %ended() : {Reply.reply(Reply.Alone{},W.limited_in(_,W.leave(W.Jump{0n,ls,O.editing(a,b,c,d,w)}),m,l,u),m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}
      {==}
    case Reply.Caller{+after}:
      %ended() : {Reply.reply(Reply.Caller{after},W.limited_in(_,W.leave(W.Jump{0n,ls,O.editing(a,b,c,d,w)}),m,l,u),m,l,u) == S.Good{T.record(T.Lanes{a,b,c,d,w})} : S.Value}
      {==}

def lost(+q: Reply.Reader, +m: Nat, +l: Nat, +u: Nat) -> {seen(q,W.Trap{},m,l,u) == S.Fault{} : S.Value}:
  match q:
    case Reply.Alone{}:
      %ended() : {Reply.reply(Reply.Alone{},W.limited_in(_,W.leave(W.Trap{}),m,l,u),m,l,u) == S.Fault{} : S.Value}
      {==}
    case Reply.Caller{+after}:
      %ended() : {Reply.reply(Reply.Caller{after},W.limited_in(_,W.leave(W.Trap{}),m,l,u),m,l,u) == S.Fault{} : S.Value}
      {==}

def spoken(+q: Reply.Reader, +s: T.Sponge, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) -> {seen(q,L.ending(s,ls),m,l,u) == S.Good{T.record(s)} : S.Value}:
  match s:
    case T.Lanes{+a,+b,+c,+d,+w}: out(q,ls,a,b,c,d,w,m,l,u)

def after() -> W.Code: O.back(19n,D.tail())

def finished() -> {W.End{} == O.back(22n,D.tail()) : W.Code}: {==}

# After the tail loop the last word is absorbed.
def absorbs(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {seen(q,W.limited_in(after(),W.leave(X.flow(a,b,c,d,w,xs,ptr,r,h,O.editing(a,b,c,d,w),X.Full{acc,shift,pos,ls})),m,l,u),m,l,u) ==
    S.Good{T.record(T.feed(T.Lanes{a,b,c,d,w},acc))} : S.Value}:
  +s = L.lanes0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)
  +e = L.end0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)
  +x = W.limited_in(after(),L.at0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),m,l,u)
  +y = W.limited_in(O.back(22n,D.tail()),L.ending(s,e),m,l,u)
  +one : {seen(q,x,m,l,u) == seen(q,y,m,l,u) : S.Value} = equal(q,x,y,m,l,u,L.chain0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,m,l,u))
  +two : {seen(q,y,m,l,u) == S.Good{T.record(s)} : S.Value} =
    %finished() : {seen(q,W.limited_in(_,L.ending(s,e),m,l,u),m,l,u) == S.Good{T.record(s)} : S.Value} spoken(q,s,e,m,l,u)
  %L.absorbed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls) : {seen(q,x,m,l,u) == S.Good{T.record(_)} : S.Value}
  Equal.trans(S.Value,seen(q,x,m,l,u),seen(q,y,m,l,u),S.Good{T.record(s)},one,two)

def stopped(code: W.Code, +m: Nat, +l: Nat, +u: Nat) -> {W.limited_in(code,W.Trap{},m,l,u) == W.Trap{} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{x,c,t}: {==}
    case W.If64{x,c,t}: {==}
    case W.IfVoid{x,c}: {==}
    case W.IfElse{x,c,t}: {==}
    case W.Call{i,n,f,t}: {==}

def skipped(code: W.Code, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +l: Nat, +u: Nat) -> {W.limited_in(code,W.Jump{d,ls,st},m,l,u) == W.Jump{d,ls,st} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{x,c,t}: {==}
    case W.If64{x,c,t}: {==}
    case W.IfVoid{x,c}: {==}
    case W.IfElse{x,c,t}: {==}
    case W.Call{i,n,f,t}: {==}

def closed(+q: Reply.Reader, x: X.Done, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +m: Nat, +l: Nat, +u: Nat) ->
  {seen(q,W.limited_in(after(),W.leave(X.flow(a,b,c,d,w,xs,ptr,r,h,O.editing(a,b,c,d,w),x)),m,l,u),m,l,u) == X.value(T.Lanes{a,b,c,d,w},x) : S.Value}:
  match x:
    case X.Full{+acc,+shift,+pos,+ls}: absorbs(q,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,m,l,u)
    case X.Short{}:
      %Equal.sym(W.Flow,W.limited_in(after(),W.Trap{},m,l,u),W.Trap{},stopped(after(),m,l,u)) : {seen(q,_,m,l,u) == S.Fault{} : S.Value}
      lost(q,m,l,u)

def flows(x: X.Done, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +st: W.State) -> {F.path(X.flow(a,b,c,d,w,xs,ptr,r,h,st,x)) == X.flow(a,b,c,d,w,xs,ptr,r,h,st,x) : W.Flow}:
  match x:
    case X.Full{acc,shift,pos,ls}: {==}
    case X.Short{}: {==}

# A block with a loop inside runs the trips of that loop.
def loops(+ops: W.Code, +tail: W.Code, +ls: W.Locals, +st: W.State, +m: Nat, +l: Nat, +u: Nat) ->
  {W.limited_in(W.Block{W.Loop{ops,W.End{}},tail},W.Run{ls,W.EmptyStack{},st},m,l,u) ==
    W.limited_in(tail,W.leave(W.bounded(ops,ls,st,W.limited_in(ops,W.Run{ls,W.EmptyStack{},st},m,l,u),m,l)),m,l,u) : W.Flow}:
  +inside = W.bounded(ops,ls,st,W.limited_in(ops,W.Run{ls,W.EmptyStack{},st},m,l,u),m,l)
  %F.end_limit(inside,m,u,l) : {W.limited_in(W.Block{W.Loop{ops,W.End{}},tail},W.Run{ls,W.EmptyStack{},st},m,l,u) == W.limited_in(tail,W.leave(_),m,l,u) : W.Flow}
  {==}

def nth(k: Nat, xs: List<&2,W.Slot>) -> W.Slot:
  match k xs:
    case 0n x <> rest: x
    case 1n+j x <> rest: nth(j,rest)
    case _ _: W.Unknown{}

def tail_bound(+rest: W.Code, +ls: W.Locals, +st: W.State, +first: W.Flow, +n: Nat, +m: Nat, +l: Nat, +eq: {W.get(ls,4n) == W.Long{n} : W.Slot}) ->
  {W.bounded(X.header(rest),ls,st,first,m,l) == W.rounds(l,X.header(rest),W.Jump{0n,ls,st},m) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{n},eq) : {W.signed_rounds(_,X.header(rest),ls,st,first,m,l) == W.rounds(l,X.header(rest),W.Jump{0n,ls,st},m) : W.Flow}
  {==}

def tail_rounds(+ls: W.Locals, +st: W.State, +first: W.Flow, +n: Nat, +m: Nat, +l: Nat, +eq: {W.get(ls,4n) == W.Long{n} : W.Slot}) ->
  {W.bounded(X.ops(),ls,st,first,m,l) == W.rounds(l,X.ops(),W.Jump{0n,ls,st},m) : W.Flow}:
  %X.headed() : {W.bounded(_,ls,st,first,m,l) == W.rounds(l,_,W.Jump{0n,ls,st},m) : W.Flow}
  tail_bound(O.back(3n,X.ops()),ls,st,first,n,m,l,eq)

def block_bound(+rest: W.Code, +ls: W.Locals, +st: W.State, +first: W.Flow, +n: Nat, +m: Nat, +l: Nat, +eq: {W.get(ls,20n) == W.Long{n} : W.Slot}) ->
  {W.bounded(H.header(rest),ls,st,first,m,l) == W.rounds(l,H.header(rest),W.Jump{0n,ls,st},m) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,20n),W.Long{n},eq) : {W.signed_rounds(_,H.header(rest),ls,st,first,m,l) == W.rounds(l,H.header(rest),W.Jump{0n,ls,st},m) : W.Flow}
  {==}

def blocked() -> {H.header(O.back(4n,O.ops())) == O.ops() : W.Code}: {==}

def block_rounds(+ls: W.Locals, +st: W.State, +first: W.Flow, +n: Nat, +m: Nat, +l: Nat, +eq: {W.get(ls,20n) == W.Long{n} : W.Slot}) ->
  {W.bounded(O.ops(),ls,st,first,m,l) == W.rounds(l,O.ops(),W.Jump{0n,ls,st},m) : W.Flow}:
  %blocked() : {W.bounded(_,ls,st,first,m,l) == W.rounds(l,_,W.Jump{0n,ls,st},m) : W.Flow}
  block_bound(O.back(4n,O.ops()),ls,st,first,n,m,l,eq)

def tail_code() -> {W.Block{W.Loop{X.ops(),W.End{}},after()} == O.back(18n,D.tail()) : W.Code}: {==}

def tail_length(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +same: {X.reads(ls) == X.values(xs,ptr,r,h,acc,shift,pos) : List<&2,W.Slot>}) ->
  {W.get(ls,4n) == W.Long{S.count(xs)} : W.Slot}:
  %Equal.sym(List<&2,W.Slot>,X.reads(ls),X.values(xs,ptr,r,h,acc,shift,pos),same) : {nth(4n,_) == W.Long{S.count(xs)} : W.Slot}
  {==}

# The tail loop from its first test to the end of the function.
def packing(+q: Reply.Reader, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +same: {X.reads(ls) == X.values(xs,ptr,r,h,acc,shift,pos) : List<&2,W.Slot>}, +m: Nat, +l: Nat, +u: Nat) ->
  {seen(q,W.limited_in(O.back(18n,D.tail()),W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,w)},m,l,u),m,l,u) ==
    R.tail(l,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos,acc,shift) : S.Value}:
  +st = O.editing(a,b,c,d,w)
  +s : T.Sponge = T.Lanes{a,b,c,d,w}
  +run : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +first = W.limited_in(X.ops(),run,m,l,u)
  +goal = R.tail(l,S.Modulo{m},xs,s,pos,acc,shift)
  +turns = W.rounds(l,X.ops(),W.Jump{0n,ls,st},m)
  +done = X.trips(l,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)
  +end = X.flow(a,b,c,d,w,xs,ptr,r,h,st,done)
  %tail_code() : {seen(q,W.limited_in(_,run,m,l,u),m,l,u) == goal : S.Value}
  %Equal.sym(W.Flow,W.limited_in(W.Block{W.Loop{X.ops(),W.End{}},after()},run,m,l,u),W.limited_in(after(),W.leave(W.bounded(X.ops(),ls,st,first,m,l)),m,l,u),loops(X.ops(),after(),ls,st,m,l,u)) :
    {seen(q,_,m,l,u) == goal : S.Value}
  %Equal.sym(W.Flow,W.bounded(X.ops(),ls,st,first,m,l),turns,tail_rounds(ls,st,first,S.count(xs),m,l,tail_length(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,same))) :
    {seen(q,W.limited_in(after(),W.leave(_),m,l,u),m,l,u) == goal : S.Value}
  %X.follow(l,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,m) : {seen(q,W.limited_in(after(),W.leave(turns),m,l,u),m,l,u) == _ : S.Value}
  %closed(q,done,a,b,c,d,w,xs,ptr,r,h,m,l,u) : {seen(q,W.limited_in(after(),W.leave(turns),m,l,u),m,l,u) == _ : S.Value}
  equal(q,W.limited_in(after(),W.leave(turns),m,l,u),W.limited_in(after(),W.leave(end),m,l,u),m,l,u,
    G.within(after(),turns,end,m,l,u,
      %Equal.sym(W.Flow,F.path(end),end,flows(done,a,b,c,d,w,xs,ptr,r,h,st)) : {F.path(turns) == _ : W.Flow}
      X.looped(l,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st,m,same)))
