import Base
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Signed.bend as Z
import ./SpongeBytes.bend as Y
import ./SpongeCode.bend as O
import ./SpongeLast.bend as L
import ./SpongePath.bend as P
import ./SpongePrepare.bend as D
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./SpongeTrip.bend as K
import ./Wasm.bend as W

# The loop that packs the bytes after the last full block into one word.
def ops() -> W.Code: Edge.body(A.body(O.back(18n,D.tail())))

def start(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State) -> W.Flow: W.Run{L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),W.EmptyStack{},st}

def packed(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{S.sum(64n,pos,1n)},W.SetAt{3n,W.Long{S.sum(64n,shift,8n)},W.SetAt{2n,W.Long{R.place(B.low(6n,shift),acc,W.byte(xs,pos))},L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)}}}

def join(c: Cmp, +yes: W.Flow, +no: W.Flow) ->
  {F.path(W.Fork{Cmp.is_ge(c),yes,no}) == Bool.pick(W.Flow,Cmp.is_ge(c),F.path(yes),F.path(no)) : W.Flow}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def rest() -> W.Code: O.back(4n,ops())

def cut() -> {O.front(4n,ops(),rest()) == ops() : W.Code}: {==}

def head(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(O.front(4n,ops(),rest),start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},F.path(P.step(rest,start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m))) : W.Flow}:
  +cond = Cmp.is_ge(Z.compare(pos,S.count(xs)))
  +off : W.Flow = W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st}
  +on : W.Flow = start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st)
  %Equal.sym(W.Flow,P.step(rest,W.Fork{cond,off,on},m),W.Fork{cond,P.step(rest,off,m),P.step(rest,on,m)},P.split(rest,cond,off,on,m)) :
    {F.path(_) == Bool.pick(W.Flow,cond,off,F.path(P.step(rest,on,m))) : W.Flow}
  %Equal.sym(W.Flow,P.step(rest,off,m),off,K.skipped(rest,1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st,m)) :
    {F.path(W.Fork{cond,_,P.step(rest,on,m)}) == Bool.pick(W.Flow,cond,off,F.path(P.step(rest,on,m))) : W.Flow}
  join(Z.compare(pos,S.count(xs)),off,P.step(rest,on,m))

def load(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(rest(),start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m)) == K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st}) : W.Flow}:
  Y.guard(Nat.cmp(pos,S.count(xs)),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})

def trip(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(ops(),start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})) : W.Flow}:
  %cut() : {F.path(P.step(_,start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})) : W.Flow}
  %load(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st,m) : {F.path(P.step(O.front(4n,ops(),rest()),start(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st),m)) ==
    Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},_) : W.Flow}
  head(rest(),a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st,m)

# The locals that a trip reads.
def reads(+ls: W.Locals) -> List<&2,W.Slot>:
  [W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.get(ls,3n),W.get(ls,4n),W.get(ls,7n),W.get(ls,24n)]

def values(+xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat) -> List<&2,W.Slot>:
  [W.Mutable{r,0n,h},W.Packed{ptr,S.count(xs),xs},W.Long{acc},W.Long{shift},W.Long{S.count(xs)},W.Long{pos},W.Pointer{ptr,xs}]

def board(slots: List<&2,W.Slot>, +ls: W.Locals) -> W.Locals:
  match slots:
    case +s0 <> +s1 <> +s2 <> +s3 <> +s4 <> +s7 <> +s24 <> Nil{}:
      W.SetAt{24n,s24,W.SetAt{23n,W.get(ls,23n),W.SetAt{22n,W.get(ls,22n),W.SetAt{21n,W.get(ls,21n),W.SetAt{20n,W.get(ls,20n),W.SetAt{19n,W.get(ls,19n),W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.get(ls,15n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,s7,W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,s4,W.SetAt{3n,s3,W.SetAt{2n,s2,W.SetAt{1n,s1,W.SetAt{0n,s0,ls}}}}}}}}}}}}}}}}}}}}}}}}}
    case _: ls

def highest() -> {W.folding(O.back(3n,ops()),W.counted_prefix(7n,5n)) == 25n : Nat}: {==}

def header(+rest: W.Code) -> W.Code: W.Step{W.Get{7n},W.Step{W.Get{4n},W.Step{W.GeS64{},rest}}}

def headed() -> {header(O.back(3n,ops())) == ops() : W.Code}: {==}

def renewed(+rest: W.Code, +ls: W.Locals) ->
  {W.prefix(W.folding(rest,W.counted_prefix(7n,5n)),ls) == W.resume_locals(header(rest),ls) : W.Locals}: {==}

def lined(+ls: W.Locals) -> {board(reads(ls),ls) == W.prefix(25n,ls) : W.Locals}: {==}

def refreshed(+ls: W.Locals) -> {board(reads(ls),ls) == W.resume_locals(ops(),ls) : W.Locals}:
  %headed() : {board(reads(ls),ls) == W.resume_locals(_,ls) : W.Locals}
  %renewed(O.back(3n,ops()),ls) : {board(reads(ls),ls) == _ : W.Locals}
  %Equal.sym(Nat,W.folding(O.back(3n,ops()),W.counted_prefix(7n,5n)),25n,highest()) : {board(reads(ls),ls) == W.prefix(_,ls) : W.Locals}
  lined(ls)

def filled(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals) -> {board(values(xs,ptr,r,h,acc,shift,pos),ls) == L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls) : W.Locals}: {==}

def resume(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +same: {reads(ls) == values(xs,ptr,r,h,acc,shift,pos) : List<&2,W.Slot>}) ->
  {W.resume_locals(ops(),ls) == L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls) : W.Locals}:
  %refreshed(ls) : {_ == L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls) : W.Locals}
  %Equal.sym(List<&2,W.Slot>,reads(ls),values(xs,ptr,r,h,acc,shift,pos),same) : {board(_,ls) == L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls) : W.Locals}
  filled(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)

def left(+acc2: Nat, +shift2: Nat, +pos2: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals) ->
  {reads(W.SetAt{7n,W.Long{pos2},W.SetAt{3n,W.Long{shift2},W.SetAt{2n,W.Long{acc2},L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)}}}) == values(xs,ptr,r,h,acc2,shift2,pos2) : List<&2,W.Slot>}:
  {==}

type Done is Data:
  Full{acc: Nat, shift: Nat, pos: Nat, ls: W.Locals}
  Short{}

def flow(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, st: W.State, x: Done) -> W.Flow:
  match x:
    case Full{+acc,+shift,+pos,+ls}: W.Jump{0n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st}
    case Short{}: W.Trap{}

def trips(k: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals) -> Done:
  match k:
    case 0n: Short{}
    case 1n+n:
      Bool.pick(Done,Cmp.is_ge(Z.compare(pos,S.count(xs))),Full{acc,shift,pos,ls},
        Bool.pick(Done,R.held(xs,pos),trips(n,a,b,c,d,w,xs,ptr,r,h,R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)),Short{}))

def settle(out: Bool, held: Bool, +k: Nat, +body: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +next: W.Locals, +st: W.State, +m: Nat, +done: Done,
           +rest: {F.path(W.rounds(k,body,W.Jump{0n,next,st},m)) == flow(a,b,c,d,w,xs,ptr,r,h,st,done) : W.Flow}) ->
  {F.path(W.rounds(k,body,Bool.pick(W.Flow,out,W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(held,W.Jump{0n,next,st})),m)) ==
    flow(a,b,c,d,w,xs,ptr,r,h,st,Bool.pick(Done,out,Full{acc,shift,pos,ls},Bool.pick(Done,held,done,Short{}))) : W.Flow}:
  match out held:
    case True{} _: K.escaped(k,body,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st,m)
    case False{} False{}: K.trapped(k,body,m)
    case False{} True{}: rest

def once(k: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +same: {reads(ls) == values(xs,ptr,r,h,acc,shift,pos) : List<&2,W.Slot>}) ->
  {F.path(W.rounds(1n+k,ops(),W.Jump{0n,ls,st},m)) ==
    F.path(W.rounds(k,ops(),Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})),m)) : W.Flow}:
  +k = k
  +ops = ops()
  +goal : W.Flow = F.path(W.rounds(k,ops,Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})),m))
  %Equal.sym(W.Flow,W.scheduled(k,ops,W.resume_locals(ops,ls),st,m),P.step(ops,W.Run{W.resume_locals(ops,ls),W.EmptyStack{},st},m),K.turn(k,ops,W.resume_locals(ops,ls),st,m)) :
    {F.path(W.rounds(k,ops,_,m)) == goal : W.Flow}
  %Equal.sym(W.Locals,W.resume_locals(ops,ls),L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),resume(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,same)) :
    {F.path(W.rounds(k,ops,P.step(ops,W.Run{_,W.EmptyStack{},st},m),m)) == goal : W.Flow}
  %trip(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st,m) : {F.path(W.rounds(k,ops,P.step(ops,W.Run{L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),W.EmptyStack{},st},m),m)) == F.path(W.rounds(k,ops,_,m)) : W.Flow}
  P.rounds(k,ops,P.step(ops,W.Run{L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),W.EmptyStack{},st},m),m)

def looped(k: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +same: {reads(ls) == values(xs,ptr,r,h,acc,shift,pos) : List<&2,W.Slot>}) ->
  {F.path(W.rounds(k,ops(),W.Jump{0n,ls,st},m)) == flow(a,b,c,d,w,xs,ptr,r,h,st,trips(k,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +next = packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)
      Equal.trans(W.Flow,F.path(W.rounds(1n+n,ops(),W.Jump{0n,ls,st},m)),
        F.path(W.rounds(n,ops(),Bool.pick(W.Flow,Cmp.is_ge(Z.compare(pos,S.count(xs))),W.Jump{1n,L.locals0(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st},K.gate(R.held(xs,pos),W.Jump{0n,packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls),st})),m)),
        flow(a,b,c,d,w,xs,ptr,r,h,st,trips(1n+n,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)),
        once(n,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,st,m,same),
        settle(Cmp.is_ge(Z.compare(pos,S.count(xs))),R.held(xs,pos),n,ops(),a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls,next,st,m,trips(n,a,b,c,d,w,xs,ptr,r,h,R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),next),
          looped(n,a,b,c,d,w,xs,ptr,r,h,R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),next,st,m,left(R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls))))

def value(+s: T.Sponge, x: Done) -> S.Value:
  match x:
    case Full{+acc,shift,pos,ls}: S.Good{T.record(T.feed(s,acc))}
    case Short{}: S.Fault{}

def turned(c: Cmp, held: Bool, +s: T.Sponge, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +done: Done, +out: S.Value,
           eq: {value(s,done) == out : S.Value}) ->
  {value(s,Bool.pick(Done,Cmp.is_ge(c),Full{acc,shift,pos,ls},Bool.pick(Done,held,done,Short{}))) ==
    S.choose(S.bit(Cmp.is_lt(c)),S.choose(S.bit(held),out,S.Fault{}),S.Good{T.record(T.feed(s,acc))}) : S.Value}:
  match c held:
    case LT{} True{}: eq
    case LT{} False{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

# The loop on the machine computes the numbers of the law.
def follow(k: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +acc: Nat, +shift: Nat, +pos: Nat, +ls: W.Locals, +m: Nat) ->
  {value(T.Lanes{a,b,c,d,w},trips(k,a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)) == R.tail(k,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},pos,acc,shift) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +next = packed(a,b,c,d,w,xs,ptr,r,h,acc,shift,pos,ls)
      turned(Z.compare(pos,S.count(xs)),R.held(xs,pos),T.Lanes{a,b,c,d,w},acc,shift,pos,ls,trips(n,a,b,c,d,w,xs,ptr,r,h,R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),next),
        R.tail(n,S.Modulo{m},xs,T.Lanes{a,b,c,d,w},S.sum(64n,pos,1n),R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n)),follow(n,a,b,c,d,w,xs,ptr,r,h,R.place(B.low(6n,shift),acc,W.byte(xs,pos)),S.sum(64n,shift,8n),S.sum(64n,pos,1n),next,m))
