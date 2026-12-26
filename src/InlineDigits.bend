import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Decimal.bend as N
import ./DecimalSite.bend as D
import ./DecimalCapacity.bend as K
import ./DecimalWrite.bend as Text
import ./Division.bend as V
import ./Grid.bend as G
import ./Signed.bend as Z
import ./Threshold.bend as T
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./SelectedFlow.bend as Flow
import ./Semantics.bend as S
import ./Sequence.bend as Seq
import ./Wasm.bend as W

# The signed formatter stores a digit before testing the quotient.
# The same loop appears at multiple sites with different local numbers.
def divide(+j: Nat) -> W.Code:
  W.Step{W.Const64{10n},W.Step{W.DivU64{},W.Step{W.Tee{j},
    W.Step{W.Eqz64{},W.Step{W.Eqz32{},W.Step{W.BrIf{0n},W.End{}}}}}}}

def store(+j: Nat) -> W.Code:
  W.Step{W.Const64{10n},W.Step{W.RemU64{},W.Step{W.Wrap64{},
    W.Step{W.Small32{48n},W.Step{W.Add32{},W.Step{W.StoreByte{},
    W.Step{W.Get{j},divide(j)}}}}}}}

def decrement(+i: Nat,+j: Nat) -> W.Code:
  W.Step{W.True32{},W.Step{W.Sub32{},W.Step{W.Tee{i},W.Step{W.Get{j},store(j)}}}}

def body(+i: Nat,+j: Nat) -> W.Code:
  W.Step{W.Get{i},decrement(i,j)}

# The area is scratch storage, independent of the output already committed.
type Buffer is Data:
  Output{sp: W.Slot, before: List<&2,Nat>, after: List<&2,Nat>, len: Nat, pos: Nat, free: Nat}

def state(buf: Buffer,top: Nat,mem: W.Locals) -> W.State:
  match buf:
    case Output{sp,xs,ys,n,pos,free}: W.Writing{sp,xs,ys,n,pos,free,W.Area{top,mem,W.Unknown{}}}

def ascii(r: Nat) -> Nat:
  B.low(8n,B.low(32n,Nat.add(48n,r)))

# Direct i64 inputs use Wide. Loads and arithmetic can instead leave
# a Long. A division preserves the form selected on entry.
def slot(wide: Bool,+x: Nat) -> W.Slot:
  Bool.pick(W.Slot,wide,W.Wide{x},W.Long{x})

def updated(+wide: Bool,+j: Nat,+ls: W.Locals,+out: W.State,+q: Nat) -> W.Flow:
  +ns : W.Locals = W.SetAt{j,slot(wide,q),ls}
  W.Fork{Bool.not(Nat.is_eq(q,0n)),W.Jump{0n,ns,out},W.Run{ns,W.EmptyStack{},out}}

def stored(+j: Nat,+ls: W.Locals,+out: W.State,+at: Nat,+top: Nat,w: W.Slot,m: Nat) -> W.Flow:
  W.Fork{False{},W.Trap{},W.Fork{Nat.is_le(Nat.add(at,1n),top),
    W.machine(~W.nested,divide(j),W.push(w,ls,W.EmptyStack{},out),m,0n,0n,0n),W.Trap{}}}

def start(+i: Nat,+j: Nat,+ls: W.Locals,+st: W.State,w: W.Slot,m: Nat) -> W.Flow:
  W.machine(~W.nested,decrement(i,j),W.push(w,ls,W.EmptyStack{},st),m,0n,0n,0n)

def write(+j: Nat,+ls: W.Locals,+st: W.State,+at: Nat,w: W.Slot,m: Nat) -> W.Flow:
  W.machine(~W.nested,store(j),W.push(w,ls,W.Push{W.Frame{at},W.EmptyStack{}},st),m,0n,0n,0n)

def finish(+wide: Bool,+j: Nat,+ls: W.Locals,+out: W.State,+at: Nat,+top: Nat,x: Nat) -> W.Flow:
  W.Fork{False{},W.Trap{},W.Fork{Nat.is_le(Nat.add(at,1n),top),
    W.Fork{False{},W.Trap{},updated(wide,j,ls,out,Nat.div(x,10n))},W.Trap{}}}

def emit(+buf: Buffer,+top: Nat,+mem: W.Locals,+at: Nat,x: Nat) -> W.State:
  state(buf,top,W.SetAt{at,W.Small{ascii(Nat.mod(x,10n))},mem})

def remainder(+wide: Bool,+j: Nat,+ls: W.Locals,buf: Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+x: Nat,+m: Nat) ->
  {write(j,ls,state(buf,top,mem),at,slot(wide,x),m) ==
   stored(j,ls,emit(buf,top,mem,at,x),at,top,W.get(ls,j),m) : W.Flow}:
  match wide buf:
    case True{} Output{_,_,_,_,_,_}: {==}
    case False{} Output{_,_,_,_,_,_}: {==}

def quotient(wide: Bool,+j: Nat,+ls: W.Locals,+out: W.State,+at: Nat,+top: Nat,+x: Nat,+m: Nat) ->
  {stored(j,ls,out,at,top,slot(wide,x),m) == finish(wide,j,ls,out,at,top,x) : W.Flow}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def one(+wide: Bool,+j: Nat,+ls: W.Locals,+buf: Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+x: Nat,+m: Nat,
        +num: {W.get(ls,j) == slot(wide,x) : W.Slot}) ->
  {write(j,ls,state(buf,top,mem),at,W.get(ls,j),m) ==
   finish(wide,j,ls,emit(buf,top,mem,at,x),at,top,x) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,j),slot(wide,x),num) :
    {write(j,ls,state(buf,top,mem),at,_,m) == finish(wide,j,ls,emit(buf,top,mem,at,x),at,top,x) : W.Flow}
  Equal.trans(W.Flow,write(j,ls,state(buf,top,mem),at,slot(wide,x),m),
    stored(j,ls,emit(buf,top,mem,at,x),at,top,W.get(ls,j),m),
    finish(wide,j,ls,emit(buf,top,mem,at,x),at,top,x),remainder(wide,j,ls,buf,top,mem,at,x,m),
    %Equal.sym(W.Slot,W.get(ls,j),slot(wide,x),num) :
      {stored(j,ls,emit(buf,top,mem,at,x),at,top,_,m) == finish(wide,j,ls,emit(buf,top,mem,at,x),at,top,x) : W.Flow}
    quotient(wide,j,ls,emit(buf,top,mem,at,x),at,top,x,m))

def skip(+i: Nat,+j: Nat,+ls: W.Locals,+v: W.Slot,apart: {Nat.is_eq(j,i) == False{} : Bool}) ->
  {W.get(W.SetAt{i,v,ls},j) == W.get(ls,j) : W.Slot}:
  %Equal.sym(Bool,Nat.is_eq(j,i),False{},apart) :
    {Bool.pick(W.Slot,_,v,W.get(ls,j)) == W.get(ls,j) : W.Slot}
  {==}

# The position is updated before the magnitude is read twice.
def step(+wide: Bool,+i: Nat,+j: Nat,+ls: W.Locals,+buf: Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+x: Nat,+m: Nat,
         apart: {Nat.is_eq(j,i) == False{} : Bool},
         pos: {W.get(ls,i) == W.Frame{1n+at} : W.Slot}, num: {W.get(ls,j) == slot(wide,x) : W.Slot}) ->
  {W.iteration(body(i,j),ls,state(buf,top,mem),m) ==
   finish(wide,j,W.SetAt{i,W.Frame{at},ls},emit(buf,top,mem,at,x),at,top,x) : W.Flow}:
  +ns : W.Locals = W.SetAt{i,W.Frame{at},ls}
  %Equal.sym(W.Slot,W.get(ls,i),W.Frame{1n+at},pos) :
    {start(i,j,ls,state(buf,top,mem),_,m) == finish(wide,j,ns,emit(buf,top,mem,at,x),at,top,x) : W.Flow}
  one(wide,j,ns,buf,top,mem,at,x,m,Equal.trans(W.Slot,W.get(ns,j),W.get(ls,j),slot(wide,x),
    skip(i,j,ls,W.Frame{at},apart),num))

# Take the branch that the machine's test selects. In particular a trap
# on the selected branch is retained.
def path(f: W.Flow) -> W.Flow:
  Flow.path(f)

def loop(+n: Nat,+i: Nat,+j: Nat,ls: W.Locals,st: W.State,m: Nat) -> W.Flow:
  path(W.rounds(2n+n,body(i,j),W.Jump{0n,ls,st},m))

def again(+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+out: W.State,+q: Nat,m: Nat) -> W.Flow:
  path(W.rounds(1n+n,body(i,j),
    W.Fork{Bool.not(Nat.is_eq(q,0n)),W.Jump{0n,ls,out},W.Run{ls,W.EmptyStack{},out}},m))

def safe(+at: Nat,+top: Nat,room: G.Le(1n+at,top)) ->
  {Nat.is_le(Nat.add(at,1n),top) == True{} : Bool}:
  +eq = Equal.trans(Nat,Nat.add(at,1n),1n+Nat.add(at,0n),1n+at,A.right_succ(at,0n),
    %A.right_zero(at) : {1n+Nat.add(at,0n) == 1n+_ : Nat} {==})
  %Equal.sym(Nat,Nat.add(at,1n),1n+at,eq) : {Nat.is_le(_,top) == True{} : Bool}
  T.le(1n+at,top,room)

def digit(+r: Nat,small: Z.Below(r,10n)) -> {ascii(r) == Nat.add(48n,r) : Nat}:
  N.narrow(Nat.add(48n,r),C.twice(Nat.add(48n,r),Z.weight(8n),N.small(Nat.add(48n,r),N.ascii(r,small))))

def next(+wide: Bool,+i: Nat,+j: Nat,+ls: W.Locals,at: Nat,q: Nat) -> W.Locals:
  W.SetAt{j,slot(wide,q),W.SetAt{i,W.Frame{at},W.prefix(12n,ls)}}

def selected(+wide: Bool,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+out: W.State,+at: Nat,+top: Nat,+x: Nat,+m: Nat,
             room: G.Le(1n+at,top)) ->
  {path(W.rounds(1n+n,body(i,j),finish(wide,j,ls,out,at,top,x),m)) ==
   again(n,i,j,W.SetAt{j,slot(wide,Nat.div(x,10n)),ls},out,Nat.div(x,10n),m) : W.Flow}:
  %Equal.sym(Bool,Nat.is_le(Nat.add(at,1n),top),True{},safe(at,top,room)) :
    {path(W.rounds(1n+n,body(i,j),W.Fork{False{},W.Trap{},W.Fork{_,
      W.Fork{False{},W.Trap{},updated(wide,j,ls,out,Nat.div(x,10n))},W.Trap{}}},m)) ==
     again(n,i,j,W.SetAt{j,slot(wide,Nat.div(x,10n)),ls},out,Nat.div(x,10n),m) : W.Flow}
  {==}

# Reading either loop local after resumption sees the same value, even
# for a local outside the twelve-element prefix.
def read(+ls: W.Locals,+i: Nat,+v: W.Slot,p: {W.get(ls,i) == v : W.Slot}) ->
  {W.get(W.prefix(12n,ls),i) == v : W.Slot}:
  Equal.trans(W.Slot,W.get(W.prefix(12n,ls),i),W.get(ls,i),v,Edge.prefix_preserves(12n,ls,i),p)

def turn(+wide: Bool,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+buf: Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+x: Nat,+m: Nat,
         apart: {Nat.is_eq(j,i) == False{} : Bool},
         pos: {W.get(ls,i) == W.Frame{1n+at} : W.Slot}, num: {W.get(ls,j) == slot(wide,x) : W.Slot},
         room: G.Le(1n+at,top),small: Z.Below(Nat.mod(x,10n),10n)) ->
  {loop(n,i,j,ls,state(buf,top,mem),m) ==
   again(n,i,j,next(wide,i,j,ls,at,Nat.div(x,10n)),
     state(buf,top,W.SetAt{at,W.Small{Nat.add(48n,Nat.mod(x,10n))},mem}),Nat.div(x,10n),m) : W.Flow}:
  +ns = W.prefix(12n,ls)
  +out = emit(buf,top,mem,at,x)
  +st = state(buf,top,mem)
  +q = Nat.div(x,10n)
  +first : W.Locals = W.SetAt{i,W.Frame{at},ns}
  %digit(Nat.mod(x,10n),small) :
    {loop(n,i,j,ls,st,m) == again(n,i,j,next(wide,i,j,ls,at,q),state(buf,top,W.SetAt{at,W.Small{_},mem}),q,m) : W.Flow}
  %Equal.sym(W.Flow,W.iteration(body(i,j),ns,st,m),finish(wide,j,first,out,at,top,x),
      step(wide,i,j,ns,buf,top,mem,at,x,m,apart,read(ls,i,W.Frame{1n+at},pos),read(ls,j,slot(wide,x),num))) :
    {path(W.rounds(1n+n,body(i,j),_,m)) == again(n,i,j,next(wide,i,j,ls,at,q),out,q,m) : W.Flow}
  selected(wide,n,i,j,first,out,at,top,x,m,room)

def same(+i: Nat,+v: W.Slot,+ls: W.Locals) -> {W.get(W.SetAt{i,v,ls},i) == v : W.Slot}:
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},Seq.reflexive(i)) : {Bool.pick(W.Slot,_,v,W.get(ls,i)) == v : W.Slot}
  {==}

def shared(n: Nat,+ls: W.Locals) -> {W.shared(W.prefix(n,ls)) == W.shared(ls) : W.Locals}:
  match n:
    case 0n: {==}
    case 1n+k: shared(k,ls)

def reverse(i: Nat,j: Nat,diff: {Nat.is_eq(j,i) == False{} : Bool}) ->
  {Nat.is_eq(i,j) == False{} : Bool}:
  match i j:
    case 0n 0n: diff
    case 1n+_ 0n: {==}
    case 0n 1n+_: {==}
    case 1n+a 1n+b: reverse(a,b,diff)

def kept(+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals) -> Type:
  {W.shared(ls) == W.shared(base) : W.Locals} &
  (@+k: Nat -> {Nat.is_eq(k,i) == False{} : Bool} -> {Nat.is_eq(k,j) == False{} : Bool} ->
    {W.get(ls,k) == W.get(base,k) : W.Slot})

def preserve(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,+at: Nat,+q: Nat,prior: kept(i,j,base,ls)) ->
  kept(i,j,base,next(wide,i,j,ls,at,q)):
  (first,rest) = prior
  +ns : W.Locals = W.SetAt{i,W.Frame{at},W.prefix(12n,ls)}
  (Equal.trans(W.Locals,W.shared(W.prefix(12n,ls)),W.shared(ls),W.shared(base),shared(12n,ls),first),
   +k => +left => +right =>
     Equal.trans(W.Slot,W.get(next(wide,i,j,ls,at,q),k),W.get(ns,k),W.get(base,k),
       skip(j,k,ns,slot(wide,q),right),
       Equal.trans(W.Slot,W.get(ns,k),W.get(W.prefix(12n,ls),k),W.get(base,k),
         skip(i,k,W.prefix(12n,ls),W.Frame{at},left),read(ls,k,W.get(base,k),rest(k,left,right)))))

# A local trace is reusable data. For example, the caller needs to
# read the sign and later the end of the span, from the same history.
type History is Data:
  Start{}
  Turn{at: Nat, q: Nat, prior: History}
  Minus{at: Nat, prior: History}

def replay(+wide: Bool,+i: Nat,+j: Nat,base: W.Locals,h: History) -> W.Locals:
  match h:
    case Start{}: base
    case Minus{at,rest}: W.SetAt{i,W.Frame{at},replay(wide,i,j,base,rest)}
    case Turn{at,q,rest}: next(wide,i,j,replay(wide,i,j,base,rest),at,q)

def tracked(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals) -> Data:
  +Sigma<History,h => {ls == replay(wide,i,j,base,h) : W.Locals}>

def recorded(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,+at: Nat,+q: Nat,prior: tracked(wide,i,j,base,ls)) ->
  tracked(wide,i,j,base,next(wide,i,j,ls,at,q)):
  (+h,eq) = prior
  (Turn{at,q,h},%eq : {next(wide,i,j,ls,at,q) == next(wide,i,j,_,at,q) : W.Locals} {==})

def marked(+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,+at: Nat,prior: kept(i,j,base,ls)) ->
  kept(i,j,base,W.SetAt{i,W.Frame{at},ls}):
  (shared,other) = prior
  (shared,+k => +left => right =>
    Equal.trans(W.Slot,W.get(W.SetAt{i,W.Frame{at},ls},k),W.get(ls,k),W.get(base,k),
      skip(i,k,ls,W.Frame{at},left),other(k,left,right)))

def prefixed(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,+at: Nat,prior: tracked(wide,i,j,base,ls)) ->
  tracked(wide,i,j,base,W.SetAt{i,W.Frame{at},ls}):
  (+h,eq) = prior
  (Minus{at,h},%eq : {W.SetAt{i,W.Frame{at},ls} == W.SetAt{i,W.Frame{at},_} : W.Locals} {==})

def history(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,h: History) -> kept(i,j,base,replay(wide,i,j,base,h)):
  match h:
    case Start{}: ({==},+k => left => right => {==})
    case Minus{+at,+rest}:
      marked(i,j,base,replay(wide,i,j,base,rest),at,history(wide,i,j,base,rest))
    case Turn{+at,+q,+rest}:
      preserve(wide,i,j,base,replay(wide,i,j,base,rest),at,q,history(wide,i,j,base,rest))

def visible(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,t: tracked(wide,i,j,base,ls)) -> kept(i,j,base,ls):
  (+h,eq) = t
  %Equal.sym(W.Locals,ls,replay(wide,i,j,base,h),eq) : kept(i,j,base,_)
  history(wide,i,j,base,h)

def position(+wide: Bool,+i: Nat,+j: Nat,+ls: W.Locals,+at: Nat,+q: Nat,diff: {Nat.is_eq(j,i) == False{} : Bool}) ->
  {W.get(next(wide,i,j,ls,at,q),i) == W.Frame{at} : W.Slot}:
  +ns : W.Locals = W.SetAt{i,W.Frame{at},W.prefix(12n,ls)}
  Equal.trans(W.Slot,W.get(next(wide,i,j,ls,at,q),i),W.get(ns,i),W.Frame{at},
    skip(j,i,ns,slot(wide,q),reverse(i,j,diff)),same(i,W.Frame{at},W.prefix(12n,ls)))

def number(+wide: Bool,+i: Nat,+j: Nat,+ls: W.Locals,+at: Nat,+q: Nat) ->
  {W.get(next(wide,i,j,ls,at,q),j) == slot(wide,q) : W.Slot}:
  same(j,slot(wide,q),W.SetAt{i,W.Frame{at},W.prefix(12n,ls)})

# The chosen path always reaches a normal exit. The output ends at end,
# and the position, the quotient and every other local are accounted for.
def Written(+wide: Bool,+i: Nat,+j: Nat,+base: W.Locals,+buf: Buffer,+top: Nat,+end: Nat,+mem: W.Locals,+bytes: List<&2,Nat>,f: W.Flow) -> Type:
  (&at:Nat -> (&ls:W.Locals ->
    {f == W.Run{ls,W.EmptyStack{},state(buf,top,D.digits(bytes,at,mem))} : W.Flow} &
    {Nat.add(S.count(bytes),at) == end : Nat} &
    {W.get(ls,i) == W.Frame{at} : W.Slot} & {W.get(ls,j) == slot(wide,0n) : W.Slot} &
    tracked(wide,i,j,base,ls)))

def continue_at(+wide: Bool,+n: Nat,+x: Nat,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,
                +buf: Buffer,+top: Nat,+end: Nat,+at: Nat,+mem: W.Locals,+zs: List<&2,Nat>,+m: Nat) -> Type:
  @bound: Z.Below(x,K.power(n,10n)) ->
  @prior: tracked(wide,i,j,base,ls) ->
  @pos: {W.get(ls,i) == W.Frame{at} : W.Slot} ->
  @num: {W.get(ls,j) == slot(wide,x) : W.Slot} ->
  @span: {Nat.add(S.count(zs),at) == end : Nat} ->
  @room: G.Le(at,top) ->
  Written(wide,i,j,base,buf,top,end,mem,S.decimal(n,x,zs),again(n,i,j,ls,state(buf,top,D.digits(zs,at,mem)),x,m))

# One new byte extends the front of the current suffix. Dividing by ten
# consumes one decimal place from the bound on the magnitude.
def place(+wide: Bool,+n: Nat,+x: Nat,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,
            +buf: Buffer,+top: Nat,+end: Nat,+at: Nat,+mem: W.Locals,+zs: List<&2,Nat>,+m: Nat,
            +apart: {Nat.is_eq(j,i) == False{} : Bool},
            ranges: Z.Below(Nat.div(x,10n),K.power(n,10n)) & Z.Below(Nat.mod(x,10n),10n),
            prior: tracked(wide,i,j,base,ls),pos: {W.get(ls,i) == W.Frame{1n+at} : W.Slot},
            num: {W.get(ls,j) == slot(wide,x) : W.Slot},span: {Nat.add(S.count(zs),1n+at) == end : Nat},
            rooms: G.Le(1n+at,top) & G.Le(1n+at,top),
            ih: continue_at(wide,n,Nat.div(x,10n),i,j,base,next(wide,i,j,ls,at,Nat.div(x,10n)),
                 buf,top,end,at,mem,Nat.add(48n,Nat.mod(x,10n)) <> zs,m)) ->
  Written(wide,i,j,base,buf,top,end,mem,S.decimal(n,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs),
    loop(n,i,j,ls,state(buf,top,D.digits(zs,1n+at,mem)),m)):
  (less,small) = ranges
  (room,more) = rooms
  +old = D.digits(zs,1n+at,mem)
  +q = Nat.div(x,10n)
  +bytes : List<&2,Nat> = Nat.add(48n,Nat.mod(x,10n)) <> zs
  +st = state(buf,top,D.digits(bytes,at,mem))
  %Equal.sym(W.Flow,loop(n,i,j,ls,state(buf,top,old),m),again(n,i,j,next(wide,i,j,ls,at,q),st,q,m),
    turn(wide,n,i,j,ls,buf,top,old,at,x,m,apart,pos,num,room,small)) :
    Written(wide,i,j,base,buf,top,end,mem,S.decimal(n,q,bytes),_)
  ih(less,recorded(wide,i,j,base,ls,at,q,prior),position(wide,i,j,ls,at,q,apart),number(wide,i,j,ls,at,q),
    %A.right_succ(S.count(zs),at) : {_ == end : Nat} span,A.weaken(at,top,more))

def advance(+wide: Bool,+n: Nat,+x: Nat,+i: Nat,+j: Nat,+base: W.Locals,+ls: W.Locals,
            +buf: Buffer,+top: Nat,+end: Nat,+at: Nat,+mem: W.Locals,+zs: List<&2,Nat>,+m: Nat,
            +apart: {Nat.is_eq(j,i) == False{} : Bool},bound: Z.Below(x,K.power(1n+n,10n)),
            prior: tracked(wide,i,j,base,ls),pos: {W.get(ls,i) == W.Frame{1n+at} : W.Slot},
            num: {W.get(ls,j) == slot(wide,x) : W.Slot},span: {Nat.add(S.count(zs),1n+at) == end : Nat},
            room: G.Le(1n+at,top),
            ih: continue_at(wide,n,Nat.div(x,10n),i,j,base,next(wide,i,j,ls,at,Nat.div(x,10n)),
                 buf,top,end,at,mem,Nat.add(48n,Nat.mod(x,10n)) <> zs,m)) ->
  Written(wide,i,j,base,buf,top,end,mem,S.decimal(n,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs),
    loop(n,i,j,ls,state(buf,top,D.digits(zs,1n+at,mem)),m)):
  place(wide,n,x,i,j,base,ls,buf,top,end,at,mem,zs,m,apart,
    N.places(9n,K.power(n,10n),x,Nat.div(x,10n),Nat.mod(x,10n),bound,V.magnitude(x,9n)),
    prior,pos,num,span,C.twice(1n+at,1n+top,room),ih)

# Only a nonzero quotient jumps to the header. Each further turn
# consumes one unit of the actual Wasm backedge budget.
law traverse:
  for +wide: Bool
  for +n: Nat
  for +x: Nat
  for +i: Nat
  for +j: Nat
  for +base: W.Locals
  for +ls: W.Locals
  for +buf: Buffer
  for +top: Nat
  for +end: Nat
  for +extra: Nat
  for +mem: W.Locals
  for +zs: List<&2,Nat>
  for +m: Nat
  for +apart: {Nat.is_eq(j,i) == False{} : Bool}
  continue_at(wide,n,x,i,j,base,ls,buf,top,end,Nat.add(n,extra),mem,zs,m)

def traverse(wide,n,x,i,j,base,ls,buf,top,end,extra,mem,zs,m,apart):
  match n x:
    case +k 0n:
      bound => prior => pos => num => span => room =>
        %Equal.sym(List<&2,Nat>,S.decimal(k,0n,zs),zs,Text.nothing(k,zs)) :
          Written(wide,i,j,base,buf,top,end,mem,_,again(k,i,j,ls,state(buf,top,D.digits(zs,Nat.add(k,extra),mem)),0n,m))
        (Nat.add(k,extra),ls,{==},span,pos,num,prior)
    case 0n 1n++y:
      bound => prior => pos => num => span => room =>
        G.absurd(Written(wide,i,j,base,buf,top,end,mem,S.decimal(0n,1n+y,zs),
          again(0n,i,j,ls,state(buf,top,D.digits(zs,extra,mem)),1n+y,m)),G.never(y,bound))
    case 1n++k 1n++y:
      bound => prior => pos => num => span => room =>
        advance(wide,k,1n+y,i,j,base,ls,buf,top,end,Nat.add(k,extra),mem,zs,m,
          apart,bound,prior,pos,num,span,room,
          traverse(wide,k,Nat.div(1n+y,10n),i,j,base,next(wide,i,j,ls,Nat.add(k,extra),Nat.div(1n+y,10n)),
            buf,top,end,extra,mem,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,m,apart))

def first(x: Nat) ->
  {S.digits_of(20n,x) == S.decimal(19n,Nat.div(x,10n),[Nat.add(48n,Nat.mod(x,10n))]) : List<&2,Nat>}:
  match x:
    case 0n: {==}
    case 1n+y: {==}

def start_at(+wide: Bool,+n: Nat,+x: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+buf: Buffer,+top: Nat,+extra: Nat,+mem: W.Locals,+m: Nat,
             +apart: {Nat.is_eq(j,i) == False{} : Bool},bound: Z.Below(x,K.power(1n+n,10n)),
             pos: {W.get(ls,i) == W.Frame{Nat.add(1n+n,extra)} : W.Slot},
             num: {W.get(ls,j) == slot(wide,x) : W.Slot},room: G.Le(Nat.add(1n+n,extra),top)) ->
  Written(wide,i,j,ls,buf,top,Nat.add(1n+n,extra),mem,S.decimal(n,Nat.div(x,10n),[Nat.add(48n,Nat.mod(x,10n))]),
    loop(n,i,j,ls,state(buf,top,mem),m)):
  +end = Nat.add(1n+n,extra)
  +at = Nat.add(n,extra)
  +q = Nat.div(x,10n)
  advance(wide,n,x,i,j,ls,ls,buf,top,end,at,mem,[],m,apart,bound,
    (Start{},{==}),pos,num,{==},room,
    traverse(wide,n,q,i,j,ls,next(wide,i,j,ls,at,q),buf,top,end,extra,mem,[Nat.add(48n,Nat.mod(x,10n))],m,apart))

# The initial turn is unconditional, including when x is zero. A 64-bit
# magnitude fits in twenty places. The frame may start at any offset.
def written(+wide: Bool,+x: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+buf: Buffer,+top: Nat,+extra: Nat,+mem: W.Locals,+m: Nat,
            +apart: {Nat.is_eq(j,i) == False{} : Bool},fit: Z.Below(x,Z.weight(64n)),
            pos: {W.get(ls,i) == W.Frame{Nat.add(20n,extra)} : W.Slot},
            num: {W.get(ls,j) == slot(wide,x) : W.Slot},room: G.Le(Nat.add(20n,extra),top)) ->
  Written(wide,i,j,ls,buf,top,Nat.add(20n,extra),mem,S.digits_of(20n,x),loop(19n,i,j,ls,state(buf,top,mem),m)):
  %Equal.sym(List<&2,Nat>,S.digits_of(20n,x),S.decimal(19n,Nat.div(x,10n),[Nat.add(48n,Nat.mod(x,10n))]),first(x)) :
    Written(wide,i,j,ls,buf,top,Nat.add(20n,extra),mem,_,loop(19n,i,j,ls,state(buf,top,mem),m))
  start_at(wide,19n,x,i,j,ls,buf,top,extra,mem,m,apart,K.capacity(x,fit),pos,num,room)
