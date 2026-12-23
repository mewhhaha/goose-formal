import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Target.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./PrefixSearch.bend as P
import ./SlotAppend.bend as A
import ./RowSlot.bend as R
import ./GuardRow.bend as Q
import ./GuardRowSearch.bend as L
import ./GuardRowSource.bend as Src

# The write after the search, and the end of the function.
def tail(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{_,_},t}: t
    case W.Block{_,t}: tail(t)
    case W.Step{_,t}: tail(t)
    case W.Call{_,_,_,t}: tail(t)
    case _: W.End{}

def close(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,t}: t
    case W.Step{_,t}: close(t)
    case W.IfVoid{_,t}: close(t)
    case _: W.End{}

def run(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.dispatch(~W.extend_advance,~W.extend_loop,~W.extend_call,code,f,m,10n,10n,W.allowance(T.code()))

def after(f: W.Flow, +m: Nat) -> S.Value:
  W.observe_extension(run(close(T.code()),W.leave(run(tail(L.body(T.code())),W.leave(f),m)),m))

# The state before the first write. The new row is built 40 bytes above
# the stack pointer of the caller.
def framed(st: W.State) -> W.State:
  match st:
    case W.Writing{sp,a,b,u,v,cap,W.Area{_,ls,image}}: W.Writing{sp,a,b,u,v,cap,W.Area{40n,ls,image}}
    case other: other

def clean(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory) -> W.State:
  W.Linking{framed(W.row_writer(35n,L.columns(),xs)),L.cells(xs,n,mem),xs,W.Unknown{}}

def inputs(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) -> W.Locals:
  match mem:
    case L.At{ptr,data,header}: T.inputs(xs,n,k,f,r,a,s,i,ptr,data,header)

def frame(+n: Nat, +r: Bool, +i: Bool, ls: W.Locals) -> W.Locals:
  W.SetAt{16n,W.Long{n},W.SetAt{15n,W.Long{0n},W.SetAt{10n,W.Flag{i},W.SetAt{9n,W.Flag{r},W.SetAt{8n,W.Frame{0n},
    W.SetAt{8n,W.Frame{40n},W.SetAt{7n,W.Frame{0n},ls}}}}}}}

def step(f: W.Flow, +ls: W.Locals, +st: W.State, +m: Nat) -> S.Value:
  after(W.searched_flow(f,W.fixed_locals(L.ops(),ls),st),m)

def ended(+f: W.Flow, +m: Nat) -> {run(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Trap{}: {==}

def leaves(d: Nat, +ls: W.Locals, +st: W.State, +m: Nat) -> S.Value:
  after(W.Jump{d,W.fixed_locals(L.ops(),ls),st},m)

def left(b: Bool, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {after(Bool.pick(W.Flow,b,W.Jump{d,W.fixed_locals(L.ops(),ls),st},W.Trap{}),m) ==
   Bool.pick(S.Value,b,leaves(d,ls,st,m),S.Fault{}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def beyond(b: Bool, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {after(Bool.pick(W.Flow,b,W.Jump{2n+d,W.fixed_locals(L.ops(),ls),st},W.Trap{}),m) == S.Fault{} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The rest of the function sees only how the loop was left.
def settled(+f: W.Flow, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {step(f,ls,st,m) == L.out(f,leaves(0n,ls,st,m),leaves(1n,ls,st,m)) : S.Value}:
  match f:
    case W.Jump{0n,_,+end}: left(W.untouched(end),0n,ls,st,m)
    case W.Jump{1n,_,+end}: left(W.untouched(end),1n,ls,st,m)
    case W.Jump{2n+d,_,+end}: beyond(W.untouched(end),d,ls,st,m)
    case W.Fork{+b,+yes,+no}:
      %settled(yes,ls,st,m) : {step(W.Fork{b,yes,no},ls,st,m) == S.choose(S.bit(b),_,L.out(no,leaves(0n,ls,st,m),leaves(1n,ls,st,m))) : S.Value}
      %settled(no,ls,st,m) : {step(W.Fork{b,yes,no},ls,st,m) == S.choose(S.bit(b),step(yes,ls,st,m),_) : S.Value}
      {==}
    case W.Run{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def next(+n: Nat) -> S.Value:
  S.put(13n,S.word(S.sum(64n,n,1n)),S.blank())

# The compiled write tests the signed count against the length, and the
# unsigned index once more before it copies the row.
def write(reuse: Bool, +order: Cmp, +old: S.Value, +new: S.Value, +n: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(reuse)),S.put(0n,new,next(n)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),S.put(0n,old,next(n)),S.Fault{})))

def missed(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +m: Nat) ->
  {leaves(0n,frame(n,r,i,inputs(xs,n,mem,k,f,r,a,s,i)),clean(xs,n,mem),m) ==
   write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),R.revised(Q.cells(Src.guard(k,f,r,a,s,i)),S.table(xs),n,0n),
     S.table(R.appended(xs,Q.cells(Src.guard(k,f,r,a,s,i)))),n) : S.Value}:
  match mem r i:
    case L.At{ptr,data,header} True{} True{}: {==}
    case L.At{ptr,data,header} True{} False{}: {==}
    case L.At{ptr,data,header} False{} True{}: {==}
    case L.At{ptr,data,header} False{} False{}: {==}

def hit(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +m: Nat) ->
  {leaves(1n,frame(n,r,i,inputs(xs,n,mem,k,f,r,a,s,i)),clean(xs,n,mem),m) == Q.record(S.table(xs),n) : S.Value}:
  match mem:
    case L.At{ptr,data,header}: {==}

# The tests before the search, in the order of the compiled code.
def begun(low: Bool, below: Cmp, marker: Bool, room: Cmp, +stay: S.Value, +go: S.Value) -> S.Value:
  +rest = S.choose(S.bit(Cmp.is_lt(room)),go,stay)
  S.choose(S.bit(low),stay,S.choose(S.bit(Cmp.is_ge(below)),rest,S.choose(S.bit(Bool.not(marker)),stay,rest)))

def decided(low: Bool, below: Cmp, marker: Bool, room: Cmp, +stay: S.Value, +go: S.Value) ->
  {begun(low,below,marker,room,stay,go) ==
   S.choose(S.bit(Bool.or(Bool.or(low,Bool.and(Cmp.is_lt(below),Bool.not(marker))),Cmp.is_ge(room))),stay,go) : S.Value}:
  match low below marker room:
    case True{} _ _ _: {==}
    case False{} LT{} False{} _: {==}
    case False{} LT{} True{} LT{}: {==}
    case False{} LT{} True{} EQ{}: {==}
    case False{} LT{} True{} GT{}: {==}
    case False{} EQ{} _ LT{}: {==}
    case False{} EQ{} _ EQ{}: {==}
    case False{} EQ{} _ GT{}: {==}
    case False{} GT{} _ LT{}: {==}
    case False{} GT{} _ EQ{}: {==}
    case False{} GT{} _ GT{}: {==}

def open(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,k,f,r,a,s,i),m) ==
   begun(A.negative(S.bits64(k)),Z.compare(S.bits64(a),0n),S.negative_equal(1n,S.bits64(a)),Z.compare(n,32n),Q.record(S.table(xs),n),
     after(run(W.End{},W.searched_flow(I.run(S.rows(xs),L.ops(),L.ready(L.owner(xs,n,mem),n,S.bits64(k),S.bits64(f),S.bits64(a),S.bits64(s),0n,
       W.SetAt{0n,L.owner(xs,n,mem),frame(n,r,i,inputs(xs,n,mem,k,f,r,a,s,i))}),m),
       W.fixed_locals(L.ops(),frame(n,r,i,inputs(xs,n,mem,k,f,r,a,s,i))),clean(xs,n,mem)),m),m)) : S.Value}:
  match mem:
    case L.At{ptr,data,header}: {==}

def edited(+t: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  {S.put(0n,t,next(n)) == Q.edited(S.update(t,Q.record(S.table(xs),n),0n),S.Modulo{m}) : S.Value}:
  match t:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def saved(reuse: Bool, order: Cmp, +old: S.Value, +new: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  {write(reuse,order,old,new,n) ==
   Q.edited(S.update(Q.store(reuse,S.within(Cmp.is_lt(order),old),new),Q.record(S.table(xs),n),0n),S.Modulo{m}) : S.Value}:
  match reuse order:
    case False{} _: edited(new,xs,n,m)
    case True{} LT{}: edited(old,xs,n,m)
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def stored(+xs: List<&2,List<&2,Nat>>, +n: Nat, +v: Nat, +t: List<&2,Nat>, +m: Nat) ->
  {write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),R.revised(v <> t,S.table(xs),n,0n),S.table(R.appended(xs,v <> t)),n) ==
   Q.written(xs,n,v <> t,S.Modulo{m}) : S.Value}:
  +old = R.revised(v <> t,S.table(xs),n,0n)
  +new = S.table(R.appended(xs,v <> t))
  %Equal.sym(S.Value,old,S.within(Nat.is_lt(n,S.rows(xs)),old),R.checked(v,t,xs,n,0n)) :
    {write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),old,new,n) ==
     Q.edited(S.update(Q.store(A.spare(n,S.rows(xs)),_,new),Q.record(S.table(xs),n),0n),S.Modulo{m}) : S.Value}
  saved(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),old,new,xs,n,m)

def compiled(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,k,f,r,a,s,i),m) == Q.result(xs,n,Src.guard(k,f,r,a,s,i),S.Modulo{m}) : S.Value}:
  +kk = S.bits64(k)
  +ff = S.bits64(f)
  +aa = S.bits64(a)
  +ss = S.bits64(s)
  +g = Src.guard(k,f,r,a,s,i)
  +args = inputs(xs,n,mem,k,f,r,a,s,i)
  +ls = frame(n,r,i,args)
  +st = clean(xs,n,mem)
  +o = L.owner(xs,n,mem)
  +old = Q.record(S.table(xs),n)
  +flow = I.run(S.rows(xs),L.ops(),L.ready(o,n,kk,ff,aa,ss,0n,W.SetAt{0n,o,ls}),m)
  +miss = leaves(0n,ls,st,m)
  +hit_ = leaves(1n,ls,st,m)
  +seen = P.start(Q.rule(),xs,n,Q.key(g),S.Modulo{m})
  +now = W.run_extension(T.code(),args,m)
  +low = A.negative(kk)
  +below = Z.compare(aa,0n)
  +marker = S.negative_equal(1n,aa)
  +room = Z.compare(n,32n)
  %stored(xs,n,kk,[ff,Q.flag(r),aa,ss,Q.flag(i),0n],m) : {now == Q.guarded(Q.absent(g,n),seen,old,_) : S.Value}
  %missed(xs,n,mem,k,f,r,a,s,i,m) : {now == Q.guarded(Q.absent(g,n),seen,old,_) : S.Value}
  %hit(xs,n,mem,k,f,r,a,s,i,m) : {now == S.choose(S.bit(Q.absent(g,n)),old,S.choose(seen,_,miss)) : S.Value}
  %L.run(S.rows(xs),xs,n,mem,kk,ff,aa,ss,m,0n,W.SetAt{0n,o,ls},miss,hit_) : {now == S.choose(S.bit(Q.absent(g,n)),old,_) : S.Value}
  %settled(flow,ls,st,m) : {now == S.choose(S.bit(Q.absent(g,n)),old,_) : S.Value}
  %decided(low,below,marker,room,old,step(flow,ls,st,m)) : {now == _ : S.Value}
  %ended(W.searched_flow(flow,W.fixed_locals(L.ops(),ls),st),m) : {now == begun(low,below,marker,room,old,after(_,m)) : S.Value}
  open(xs,n,mem,k,f,r,a,s,i,m)

def execute(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,k,f,r,a,s,i),m) == G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Modulo{m}),Q.result(xs,n,Src.guard(k,f,r,a,s,i),S.Modulo{m}),
      Src.source(xs,n,k,f,r,a,s,i,S.Modulo{m})) : {W.run_extension(T.code(),inputs(xs,n,mem,k,f,r,a,s,i),m) == _ : S.Value}
  compiled(xs,n,mem,k,f,r,a,s,i,m)
