import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./DownSweep.bend as DS
import ./DownMachine.bend as DM
import ./Iteration.bend as I
import ./ListLinks.bend as L
import ./RowFlow.bend as Flow
import ./RowMemory.bend as Mem
import ./SlotAppend.bend as A
import ./SlotSource.bend as Src

# The caller around its search: the rest of the guard, the exit it
# shares with an early return, the write, and the end of the function.
def resumed(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: resumed(b)
    case W.Step{_,t}: resumed(t)
    case W.Call{_,_,W.Step{_,_},t}: t
    case W.Call{_,_,_,t}: resumed(t)
    case _: W.End{}

def outside(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Block{W.Block{_,t},_},_}: t
    case _: W.End{}

def writes(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Block{_,t},_}: t
    case _: W.End{}

def run(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.dispatch(~W.extend_advance,~W.extend_loop,~W.extend_call,code,f,m,10n,10n,W.allowance(T.code()))

def after(f: W.Flow, +m: Nat) -> S.Value:
  W.observe_extension(W.leave(run(writes(T.code()),W.leave(run(outside(T.code()),W.leave(run(resumed(T.code()),f,m)),m)),m)))

def cells(+xs: List<&2,List<&2,Nat>>, n: Nat, p: Nat, h: Nat) -> W.Slot:
  W.Entry{4n,1n,W.Header{h,W.Rows{p,8n,W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}},xs}},W.Entry{60n,14n,W.Long{n},W.Unknown{}}}

def clean(+xs: List<&2,List<&2,Nat>>, n: Nat, p: Nat, h: Nat) -> W.State:
  W.Linking{W.row_writer(8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs),cells(xs,n,p,h),xs,W.Unknown{}}

def reached(v: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) -> S.Value:
  after(W.return_bit(v,T.inputs(xs,n,key,r,p,h),clean(xs,n,p,h)),m)

# The Wasm write as a function of both comparisons and both tables.
def write(reuse: Bool, +order: Cmp, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  +next = S.put(14n,S.word(S.sum(64n,n,1n)),S.blank())
  S.choose(S.bit(Bool.not(reuse)),S.put(1n,S.table(zs),next),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),S.put(1n,S.within(Cmp.is_lt(order),S.table(ys)),next),S.Fault{})))

def stored(+reuse: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat) ->
  {write(reuse,order,ys,zs,n) ==
   A.edited(S.update(A.store(reuse,order,ys,zs),A.record(S.table(xs),n),1n),S.Modulo{m}) : S.Value}:
  match reuse order:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def missed(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {reached(S.bit(False{}),xs,n,key,r,p,h,m) ==
   write(A.spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),S.replaced(xs,n,0n,S.bits64(key)),A.appended(xs,S.bits64(key)),n) : S.Value}:
  +x = S.bits64(key)
  +next = S.put(14n,S.word(S.sum(64n,n,1n)),S.blank())
  +order = Nat.cmp(n,S.rows(xs))
  %L.edit(xs,n,0n,x) : {reached(S.bit(False{}),xs,n,key,r,p,h,m) ==
    S.choose(S.bit(Bool.not(A.spare(n,S.rows(xs)))),S.put(1n,S.table(A.appended(xs,x)),next),
      S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
        S.choose(S.bit(Cmp.is_lt(order)),S.put(1n,_,next),S.Fault{}))) : S.Value}
  {==}

def searched(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) -> S.Value:
  W.walk(T.callee1773(),W.SetAt{1n,W.Long{S.bits64(key)},W.SetAt{0n,W.Record{r,0n,W.frozen(cells(xs,n,p,h),xs)},W.shared(T.inputs(xs,n,key,r,p,h))}},m,xs)

def open(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {W.run_extension(T.code(),T.inputs(xs,n,key,r,p,h),m) ==
   S.choose(S.bit(A.negative(S.bits64(key))),A.record(S.table(xs),n),
     S.choose(S.bit(A.full(n)),A.record(S.table(xs),n),
       reached(searched(xs,n,key,r,p,h,m),xs,n,key,r,p,h,m))) : S.Value}:
  {==}

# The read-only search runs on the incoming record with its own budget.
def scanned(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {searched(xs,n,key,r,p,h,m) == DS.start(xs,n,S.bits64(key),S.Modulo{m}) : S.Value}:
  +ptrs : Mem.Pointers = Mem.At{r,p,h}
  +x = S.bits64(key)
  +i = DS.previous(n)
  +args : W.Locals = W.SetAt{1n,W.Long{x},W.SetAt{0n,DM.program(xs,n,ptrs),W.shared(T.inputs(xs,n,key,r,p,h))}}
  +ls : W.Locals = W.SetAt{5n,W.Long{i},W.SetAt{3n,W.Saved{},args}}
  +k = S.rows(xs)
  +flow = I.run(k,DM.ops(),DM.ready(DM.program(xs,n,ptrs),x,i,ls),m)
  %DM.walk(k,xs,n,x,i,ptrs,ls,m) : {searched(xs,n,key,r,p,h,m) == _ : S.Value}
  %I.ended_with(flow,m,1n+k) : {searched(xs,n,key,r,p,h,m) == DM.finish(1n+k,_,m) : S.Value}
  {==}

# A short-circuited guard skips the search. Otherwise a failed search
# fails the caller, and its answer selects the unchanged record.
def settled(+v: S.Value, +xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {reached(v,xs,n,key,r,p,h,m) == S.choose(v,A.record(S.table(xs),n),reached(S.bit(False{}),xs,n,key,r,p,h,m)) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def guard(+a: Bool, +b: Bool, +v: S.Value, +p: S.Policy, +stay: S.Value, +go: S.Value) ->
  {S.choose(S.bit(a),stay,S.choose(S.bit(b),stay,S.choose(v,stay,go))) == A.guarded(a,b,v,p,stay,go) : S.Value}:
  match a b v:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} S.Fault{}: {==}
    case False{} False{} S.Good{S.Bit{True{}}}: {==}
    case False{} False{} S.Good{S.Bit{False{}}}: {==}
    case False{} False{} S.Good{S.Word{_}}: {==}
    case False{} False{} S.Good{S.Limit{_,_}}: {==}
    case False{} False{} S.Good{S.Power{_}}: {==}
    case False{} False{} S.Good{S.Flags{_}}: {==}
    case False{} False{} S.Good{S.Int{_,_}}: {==}
    case False{} False{} S.Good{S.Float{_,_}}: {==}
    case False{} False{} S.Good{S.View{_,_,_}}: {==}
    case False{} False{} S.Good{S.Pair{_,_}}: {==}
    case False{} False{} S.Good{S.Buffer{_,_}}: {==}
    case False{} False{} S.Good{S.Table{_}}: {==}
    case False{} False{} S.Good{S.Row{_}}: {==}
    case False{} False{} S.Good{S.PendingRow{_}}: {==}
    case False{} False{} S.Good{S.EmptyRecord{}}: {==}
    case False{} False{} S.Good{S.Field{_,_,_}}: {==}

def execute(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {W.run_extension(T.code(),T.inputs(xs,n,key,r,p,h),m) == G.eval(C.tree(),C.inputs(xs,n,key),S.Modulo{m}) : S.Value}:
  +x = S.bits64(key)
  +mod : S.Policy = S.Modulo{m}
  +old = A.record(S.table(xs),n)
  +v = DS.start(xs,n,x,mod)
  +a = A.negative(x)
  +b = A.full(n)
  +lt = A.spare(n,S.rows(xs))
  +order = Nat.cmp(n,S.rows(xs))
  +ys = S.replaced(xs,n,0n,x)
  +zs = A.appended(xs,x)
  +go = write(lt,order,ys,zs,n)
  +out = W.run_extension(T.code(),T.inputs(xs,n,key,r,p,h),m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,key),mod),A.body(xs,n,x,v,mod),Src.raw(xs,n,key,mod)) : {out == _ : S.Value}
  %stored(lt,order,xs,ys,zs,n,m) : {out == A.guarded(a,b,v,mod,old,_) : S.Value}
  %guard(a,b,v,mod,old,go) : {out == _ : S.Value}
  %missed(xs,n,key,r,p,h,m) : {out == S.choose(S.bit(a),old,S.choose(S.bit(b),old,S.choose(v,old,_))) : S.Value}
  %settled(v,xs,n,key,r,p,h,m) : {out == S.choose(S.bit(a),old,S.choose(S.bit(b),old,_)) : S.Value}
  %scanned(xs,n,key,r,p,h,m) : {out == S.choose(S.bit(a),old,S.choose(S.bit(b),old,reached(_,xs,n,key,r,p,h,m))) : S.Value}
  open(xs,n,key,r,p,h,m)
