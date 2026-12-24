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
import ./LengthRow.bend as Q
import ./LengthRowSearch.bend as L
import ./LengthRowSource.bend as Src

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
  W.Linking{framed(W.row_writer(36n,L.columns(),xs)),L.cells(xs,n,mem),xs,W.Unknown{}}

def inputs(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) -> W.Locals:
  match mem:
    case L.At{ptr,data,header}: T.inputs(xs,n,a,f,i,b,g,j,o,s,ptr,data,header)

def frame(+n: Nat, +i: Bool, +j: Bool, +o: Bool, +s: Bool, ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Flag{False{}},W.SetAt{20n,W.Long{n},W.SetAt{19n,W.Long{0n},W.SetAt{14n,W.Flag{s},W.SetAt{13n,W.Flag{o},W.SetAt{12n,W.Flag{j},
    W.SetAt{11n,W.Flag{i},W.SetAt{10n,W.Frame{0n},W.SetAt{10n,W.Frame{40n},W.SetAt{9n,W.Frame{0n},ls}}}}}}}}}}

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
  S.put(17n,S.word(S.sum(64n,n,1n)),S.blank())

# The compiled write tests the signed count against the length, and the
# unsigned index once more before it copies the row.
def write(reuse: Bool, +order: Cmp, +old: S.Value, +new: S.Value, +n: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(reuse)),S.put(4n,new,next(n)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),S.put(4n,old,next(n)),S.Fault{})))

def begun_write(room: Cmp, stay: S.Value, go: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(room)),go,stay)

def missed(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +m: Nat) ->
  {leaves(0n,frame(n,i,j,o,s,inputs(xs,n,mem,a,f,i,b,g,j,o,s)),clean(xs,n,mem),m) ==
   begun_write(Z.compare(n,8n),Q.record(S.table(xs),n),write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),R.revised(Q.cells(Src.relation(a,f,i,b,g,j,o,s)),S.table(xs),n,0n),
     S.table(R.appended(xs,Q.cells(Src.relation(a,f,i,b,g,j,o,s)))),n)) : S.Value}:
  match mem i j o s:
    case L.At{ptr,data,header} True{} True{} True{} True{}: {==}
    case L.At{ptr,data,header} True{} True{} True{} False{}: {==}
    case L.At{ptr,data,header} True{} True{} False{} True{}: {==}
    case L.At{ptr,data,header} True{} True{} False{} False{}: {==}
    case L.At{ptr,data,header} True{} False{} True{} True{}: {==}
    case L.At{ptr,data,header} True{} False{} True{} False{}: {==}
    case L.At{ptr,data,header} True{} False{} False{} True{}: {==}
    case L.At{ptr,data,header} True{} False{} False{} False{}: {==}
    case L.At{ptr,data,header} False{} True{} True{} True{}: {==}
    case L.At{ptr,data,header} False{} True{} True{} False{}: {==}
    case L.At{ptr,data,header} False{} True{} False{} True{}: {==}
    case L.At{ptr,data,header} False{} True{} False{} False{}: {==}
    case L.At{ptr,data,header} False{} False{} True{} True{}: {==}
    case L.At{ptr,data,header} False{} False{} True{} False{}: {==}
    case L.At{ptr,data,header} False{} False{} False{} True{}: {==}
    case L.At{ptr,data,header} False{} False{} False{} False{}: {==}

def hit(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +m: Nat) ->
  {leaves(1n,frame(n,i,j,o,s,inputs(xs,n,mem,a,f,i,b,g,j,o,s)),clean(xs,n,mem),m) == Q.record(S.table(xs),n) : S.Value}:
  match mem:
    case L.At{ptr,data,header}: {==}

# The tests before the search, in the order of the compiled code.
def begun(low: Bool, other: Bool, pair: Bool, field: Bool, +stay: S.Value, +go: S.Value) -> S.Value:
  S.choose(S.bit(low),stay,S.choose(S.bit(other),stay,S.choose(S.bit(Bool.not(pair)),go,S.choose(S.bit(Bool.not(field)),go,stay))))

def decided(low: Bool, other: Bool, pair: Bool, field: Bool, +stay: S.Value, +go: S.Value) ->
  {begun(low,other,pair,field,stay,go) ==
   S.choose(S.bit(Bool.or(Bool.or(low,other),Bool.and(pair,field))),stay,go) : S.Value}:
  match low other pair field:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} False{} _: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}

def key(+a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool) -> L.Sought:
  L.Sought{S.bits64(a),S.bits64(f),S.bits64(b),S.bits64(g),o,s}

def open(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,a,f,i,b,g,j,o,s),m) ==
   begun(A.negative(S.bits64(a)),A.negative(S.bits64(b)),Nat.is_eq(S.bits64(a),S.bits64(b)),Nat.is_eq(S.bits64(f),S.bits64(g)),Q.record(S.table(xs),n),
     after(run(W.End{},W.searched_flow(I.run(S.rows(xs),L.ops(),L.ready(L.owner(xs,n,mem),n,key(a,f,b,g,o,s),0n,
       W.SetAt{0n,L.owner(xs,n,mem),frame(n,i,j,o,s,inputs(xs,n,mem,a,f,i,b,g,j,o,s))}),m),
       W.fixed_locals(L.ops(),frame(n,i,j,o,s,inputs(xs,n,mem,a,f,i,b,g,j,o,s))),clean(xs,n,mem)),m),m)) : S.Value}:
  match mem:
    case L.At{ptr,data,header}: {==}

def edited(+t: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  {S.put(4n,t,next(n)) == Q.edited(S.update(t,Q.record(S.table(xs),n),4n),S.Modulo{m}) : S.Value}:
  match t:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def saved(reuse: Bool, order: Cmp, +old: S.Value, +new: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  {write(reuse,order,old,new,n) ==
   Q.edited(S.update(Q.store(reuse,S.within(Cmp.is_lt(order),old),new),Q.record(S.table(xs),n),4n),S.Modulo{m}) : S.Value}:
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
     Q.edited(S.update(Q.store(A.spare(n,S.rows(xs)),_,new),Q.record(S.table(xs),n),4n),S.Modulo{m}) : S.Value}
  saved(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),old,new,xs,n,m)

def limited(room: Cmp, +stay: S.Value, +go: S.Value) ->
  {begun_write(room,stay,go) == S.choose(S.bit(Cmp.is_ge(room)),stay,go) : S.Value}:
  match room:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def compiled(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,a,f,i,b,g,j,o,s),m) == Q.result(xs,n,Src.relation(a,f,i,b,g,j,o,s),S.Modulo{m}) : S.Value}:
  +aa = S.bits64(a)
  +ff = S.bits64(f)
  +bb = S.bits64(b)
  +gg = S.bits64(g)
  +l = Src.relation(a,f,i,b,g,j,o,s)
  +k = key(a,f,b,g,o,s)
  +args = inputs(xs,n,mem,a,f,i,b,g,j,o,s)
  +ls = frame(n,i,j,o,s,args)
  +st = clean(xs,n,mem)
  +r = L.owner(xs,n,mem)
  +old = Q.record(S.table(xs),n)
  +flow = I.run(S.rows(xs),L.ops(),L.ready(r,n,k,0n,W.SetAt{0n,r,ls}),m)
  +miss = leaves(0n,ls,st,m)
  +hit_ = leaves(1n,ls,st,m)
  +seen = P.start(Q.rule(l),xs,n,[],S.Modulo{m})
  +now = W.run_extension(T.code(),args,m)
  +low = A.negative(aa)
  +other = A.negative(bb)
  +pair = Nat.is_eq(aa,bb)
  +field = Nat.is_eq(ff,gg)
  +go = write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),R.revised(Q.cells(l),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(l))),n)
  %stored(xs,n,aa,[ff,Q.flag(i),bb,gg,Q.flag(j),Q.flag(o),Q.flag(s)],m) : {now == Q.guarded(Q.void(l),seen,Q.full(n),old,_) : S.Value}
  %limited(Z.compare(n,8n),old,go) : {now == S.choose(S.bit(Q.void(l)),old,S.choose(seen,old,_)) : S.Value}
  %missed(xs,n,mem,a,f,i,b,g,j,o,s,m) : {now == S.choose(S.bit(Q.void(l)),old,S.choose(seen,old,_)) : S.Value}
  %hit(xs,n,mem,a,f,i,b,g,j,o,s,m) : {now == S.choose(S.bit(Q.void(l)),old,S.choose(seen,_,miss)) : S.Value}
  %L.run(S.rows(xs),xs,n,mem,k,m,0n,W.SetAt{0n,r,ls},miss,hit_) : {now == S.choose(S.bit(Q.void(l)),old,_) : S.Value}
  %settled(flow,ls,st,m) : {now == S.choose(S.bit(Q.void(l)),old,_) : S.Value}
  %decided(low,other,pair,field,old,step(flow,ls,st,m)) : {now == _ : S.Value}
  %ended(W.searched_flow(flow,W.fixed_locals(L.ops(),ls),st),m) : {now == begun(low,other,pair,field,old,after(_,m)) : S.Value}
  open(xs,n,mem,a,f,i,b,g,j,o,s,m)

def execute(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: L.Memory, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool, +m: Nat) ->
  {W.run_extension(T.code(),inputs(xs,n,mem,a,f,i,b,g,j,o,s),m) == G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Modulo{m}),Q.result(xs,n,Src.relation(a,f,i,b,g,j,o,s),S.Modulo{m}),
      Src.source(xs,n,a,f,i,b,g,j,o,s,S.Modulo{m})) : {W.run_extension(T.code(),inputs(xs,n,mem,a,f,i,b,g,j,o,s),m) == _ : S.Value}
  compiled(xs,n,mem,a,f,i,b,g,j,o,s,m)
