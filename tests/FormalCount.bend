import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as T
import ./Iteration.bend as I
import ./FormalSymbol.bend as F

# Abstract the low payload for evaluation under an arbitrary identifier.
def digits(y: Nat) -> List<&2,Nat>:
  [y,123n,66n,127n,127n,127n,127n,127n,127n,1n]

def threshold(y: Nat) -> Nat:
  B.value(B.expand(digits(y),64n))

def header(+y: Nat) -> W.Code:
  A.take(1n,F.guard(),W.Step{W.Magnitude64{digits(y)},
    A.take(2n,A.after(2n,F.guard()),W.Step{W.Magnitude64{digits(y)},A.take(3n,A.after(5n,F.guard()),W.End{})})})

def split() -> {A.take(8n,F.guard(),W.End{}) == header(64n) : W.Code}:
  {==}

def branch(+e: Nat,+y: Nat,ls: W.Locals,+st: W.State) -> W.Flow:
  +start : W.Locals = W.SetAt{3n,W.Long{e},ls}
  W.Fork{Cmp.is_gt(Z.compare(e,threshold(y))),W.Jump{0n,start,st},
    W.Run{W.SetAt{5n,W.Long{S.difference(64n,threshold(y),e)},start},W.EmptyStack{},st}}

def prefix(+e: Nat,+y: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat,b: Nat) ->
  {W.limited_in(header(y),W.Run{W.SetAt{3n,W.Long{e},ls},W.EmptyStack{},st},m,k,b) ==
   branch(e,y,ls,st) : W.Flow}:
  {==}

def count(+e: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+k: Nat,+b: Nat) ->
  {W.limited_in(A.take(8n,F.guard(),W.End{}),W.Run{W.SetAt{3n,W.Long{e},ls},W.EmptyStack{},st},m,k,b) ==
   branch(e,64n,ls,st) : W.Flow}:
  %Equal.sym(W.Code,A.take(8n,F.guard(),W.End{}),header(64n),split()) :
    {W.limited_in(_,W.Run{W.SetAt{3n,W.Long{e},ls},W.EmptyStack{},st},m,k,b) == branch(e,64n,ls,st) : W.Flow}
  prefix(e,64n,ls,st,m,k,b)

# Include the local-identifier fallback on the actual fall-through path.
# Only the compiled branch depth can skip it.
def epilogue(f: W.Flow,+m: Nat,+k: Nat) -> S.Value:
  tail = W.limited(A.after(2n,A.block(2n,T.code())),W.leave(f),m,k)
  W.observe(W.limited(A.after(3n,T.code()),W.leave(tail),m,k))

def after_count(+xs: List<&2,List<&2,Nat>>,fn: Nat,n: Nat) -> S.Value:
  +fuel : Nat = 1n+S.rows(xs)
  start : W.Locals = W.SetAt{5n,W.Long{n},W.SetAt{9n,W.Saved{},F.inputs(xs,0n,1n,2n,0n,fn,0n)}}
  result = W.limited(A.after(8n,F.guard()),W.Run{start,W.EmptyStack{},W.Plain{W.Saved{}}},0n,fuel)
  epilogue(result,0n,fuel)

def row(first: Nat,next: Nat,symbol: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,first,0n,next,0n,0n,0n,0n,symbol]

def path() -> List<&2,List<&2,Nat>>:
  [row(5n,5n,43n),row(5n,0n,62n),row(5n,4n,21n),row(2n,5n,91n),row(5n,1n,38n)]

def zero() -> {after_count(path(),3n,0n) == S.word(21n) : S.Value}:
  {==}

def one() -> {after_count(path(),3n,1n) == S.word(38n) : S.Value}:
  {==}

def several() -> {after_count(path(),3n,3n) == S.word(43n) : S.Value}:
  {==}

def invalid_fn() -> {after_count(path(),5n,0n) == S.Fault{} : S.Value}:
  {==}

def invalid_first() -> {after_count(path(),0n,0n) == S.Fault{} : S.Value}:
  {==}

def invalid_next() -> {after_count(path(),3n,4n) == S.Fault{} : S.Value}:
  {==}

def past_invalid() -> {after_count(path(),3n,5n) == S.Fault{} : S.Value}:
  {==}

# The same invalid next field is irrelevant at zero and fatal at one.
def unused() -> {after_count([row(0n,1n,7n)],0n,0n) == S.word(7n) : S.Value}:
  {==}

def reached() -> {after_count([row(0n,1n,7n)],0n,1n) == S.Fault{} : S.Value}:
  {==}

def repeat() -> {after_count([row(0n,0n,7n)],0n,1n) == S.word(7n) : S.Value}:
  {==}

def exhausted() -> {after_count([row(0n,0n,7n)],0n,2n) == S.Fault{} : S.Value}:
  {==}

def body() -> W.Code:
  A.block(0n,A.block(51n,F.guard()))

def final() -> W.Code:
  A.after(52n,F.guard())

def read(xs: List<&2,List<&2,Nat>>,j: Nat,col: Nat) -> Nat:
  S.link(True{},S.cell(S.row_at(xs,j),col))

def table(xs: List<&2,List<&2,Nat>>,d: Nat) -> W.Slot:
  W.Rows{d,64n,W.Column{24n,4n,W.Dword{},W.Column{32n,6n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}},xs}

def owner(xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat) -> W.Slot:
  W.Record{p,0n,W.Cell{16n,W.Header{h,table(xs,d)},W.Unknown{}}}

# At loop entry local 5 is the fixed count, 6 is the widened cursor
# and 7 is the index. The final load can reuse 5 after the exit test.
def ready(xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat,n: Nat,i: Nat,j: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Long{i},W.SetAt{6n,W.Long{j},W.SetAt{5n,W.Long{n},
    W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),
      W.SetAt{0n,owner(xs,p,d,h),ls}}}}}}}}}

def advanced(+xs: List<&2,List<&2,Nat>>,+d: Nat,h: Nat,i: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{S.sum(64n,i,1n)},W.SetAt{6n,W.Long{read(xs,j,6n)},
    W.SetAt{8n,table(xs,d),W.SetAt{10n,W.Header{h,table(xs,d)},ls}}}}

def end_regs(+xs: List<&2,List<&2,Nat>>,+d: Nat,h: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{read(xs,j,11n)},W.SetAt{5n,table(xs,d),W.SetAt{10n,W.Header{h,table(xs,d)},ls}}}

def plain() -> W.State:
  W.Plain{W.Saved{}}

# The seven resolver calls, contiguous header and bounds test all remain
# visible in this statement about the unreduced machine state.
def checks(n: Nat,f: W.Flow) -> W.Flow:
  match n:
    case 0n: f
    case 1n+k: W.Fork{True{},checks(k,f),W.Trap{}}

def load(+j: Nat,+size: Nat,f: W.Flow) -> W.Flow:
  checks(5n,W.Fork{Nat.is_ge(j,size),W.Trap{},
     checks(1n,W.Fork{Nat.is_lt(j,size),checks(3n,f),W.Trap{}})})

def turn(+xs: List<&2,List<&2,Nat>>,d: Nat,h: Nat,n: Nat,+i: Nat,+j: Nat,+ls: W.Locals) -> W.Flow:
  W.Fork{Cmp.is_ge(Z.compare(i,n)),W.Jump{1n,ls,plain()},
    load(j,S.rows(xs),W.Jump{0n,advanced(xs,d,h,i,j,ls),plain()})}

def step(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,m: Nat) ->
  {W.iteration(body(),ready(xs,p,d,h,n,i,j,ls),plain(),m) ==
   turn(xs,d,h,n,i,j,ready(xs,p,d,h,n,i,j,ls)) : W.Flow}:
  {==}

def symbol(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,m: Nat,k: Nat) ->
  {W.limited(final(),W.Run{ready(xs,p,d,h,n,i,j,ls),W.EmptyStack{},plain()},m,k) ==
   load(j,S.rows(xs),W.Jump{1n,end_regs(xs,d,h,j,ready(xs,p,d,h,n,i,j,ls)),plain()}) : W.Flow}:
  {==}

def entry(xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat,n: Nat,f: Nat,s: Nat,e: Nat) -> W.Locals:
  W.SetAt{5n,W.Long{n},W.SetAt{9n,W.Saved{},F.inputs(xs,p,h,d,s,f,e)}}

def setup(+xs: List<&2,List<&2,Nat>>,+d: Nat,h: Nat,f: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{0n},W.SetAt{6n,W.Long{read(xs,f,4n)},
    W.SetAt{6n,table(xs,d),W.SetAt{10n,W.Header{h,table(xs,d)},ls}}}}

def first(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+f: Nat,+s: Nat,+e: Nat,m: Nat,k: Nat) ->
  {W.limited(A.take(43n,A.after(8n,F.guard()),W.End{}),
     W.Run{entry(xs,p,d,h,n,f,s,e),W.EmptyStack{},plain()},m,k) ==
   load(f,S.rows(xs),W.Run{setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e)),W.EmptyStack{},plain()}) : W.Flow}:
  {==}

def joined() ->
  {F.guard() == A.take(51n,F.guard(),W.Block{W.Loop{body(),W.End{}},final()}) : W.Code}:
  {==}

def resume(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals) ->
  {W.resume_locals(body(),advanced(xs,d,h,i,j,ready(xs,p,d,h,n,i,j,ls))) ==
   ready(xs,p,d,h,n,S.sum(64n,i,1n),read(xs,j,6n),advanced(xs,d,h,i,j,ready(xs,p,d,h,n,i,j,ls))) : W.Locals}:
  {==}

def resumed_first(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+f: Nat,+s: Nat,+e: Nat) ->
  {W.resume_locals(body(),setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e))) ==
   ready(xs,p,d,h,n,0n,read(xs,f,4n),setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e))) : W.Locals}:
  {==}

def restore(+ls: W.Locals,+v: Nat,+m: Nat,+k: Nat,saved: {W.get(ls,9n) == W.Saved{} : W.Slot}) ->
  {W.observe(W.limited(A.after(3n,T.code()),
      W.Run{W.SetAt{4n,W.Long{v},ls},W.EmptyStack{},plain()},m,k)) == S.word(v) : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,9n),W.Saved{},saved) :
    {W.observe(W.limited(A.after(4n,T.code()),
      W.push(_,W.SetAt{4n,W.Long{v},ls},W.EmptyStack{},plain()),m,k)) == S.word(v) : S.Value}
  {==}

def finish(f: W.Flow,+m: Nat,+k: Nat) -> S.Value:
  epilogue(W.limited(final(),W.leave(f),m,k),m,k)

def run(+k: Nat,r: Nat,xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat,n: Nat,i: Nat,j: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  finish(I.run(r,body(),ready(xs,p,d,h,n,i,j,ls),m),m,k)

def inside(+j: Nat,+size: Nat,result: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ge(j,size)),S.Fault{},S.choose(S.bit(Nat.is_lt(j,size)),result,S.Fault{}))

def outcome(+k: Nat,+xs: List<&2,List<&2,Nat>>,d: Nat,h: Nat,n: Nat,i: Nat,+j: Nat,ls: W.Locals,m: Nat,again: S.Value) -> S.Value:
  done = epilogue(W.Jump{1n,end_regs(xs,d,h,j,ls),plain()},m,k)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,n))),inside(j,S.rows(xs),done),inside(j,S.rows(xs),again))

def stop(+k: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {run(k,0n,xs,p,d,h,n,i,j,ls,m) ==
   outcome(k,xs,d,h,n,i,j,ready(xs,p,d,h,n,i,j,ls),m,S.Fault{}) : S.Value}:
  {==}

def again(+k: Nat,+r: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {run(k,1n+r,xs,p,d,h,n,i,j,ls,m) ==
   outcome(k,xs,d,h,n,i,j,ready(xs,p,d,h,n,i,j,ls),m,
    run(k,r,xs,p,d,h,n,S.sum(64n,i,1n),read(xs,j,6n),advanced(xs,d,h,i,j,ready(xs,p,d,h,n,i,j,ls)),m)) : S.Value}:
  {==}

# A final guard evaluation is charged even when there are no remaining hops.
def round(+xs: List<&2,List<&2,Nat>>,n: Nat,i: Nat,+j: Nat,again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,n))),
    inside(j,S.rows(xs),S.word(read(xs,j,11n))),inside(j,S.rows(xs),again))

def trace(r: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat) -> S.Value:
  match r:
    case 0n: S.Fault{}
    case 1n+k: round(xs,n,i,j,trace(k,xs,n,S.sum(64n,i,1n),read(xs,j,6n)))

def aligned(+k: Nat,+xs: List<&2,List<&2,Nat>>,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,
    +ls: W.Locals,+m: Nat,+v: S.Value,+w: S.Value,saved: {W.get(ls,9n) == W.Saved{} : W.Slot},same: {v == w : S.Value}) ->
  {outcome(k,xs,d,h,n,i,j,ls,m,v) == round(xs,n,i,j,w) : S.Value}:
  %same : {outcome(k,xs,d,h,n,i,j,ls,m,v) == round(xs,n,i,j,_) : S.Value}
  +tmp : W.Locals = W.SetAt{5n,table(xs,d),W.SetAt{10n,W.Header{h,table(xs,d)},ls}}
  %restore(tmp,read(xs,j,11n),m,k,saved) :
    {outcome(k,xs,d,h,n,i,j,ls,m,v) ==
     S.choose(S.bit(Cmp.is_ge(Z.compare(i,n))),inside(j,S.rows(xs),_),inside(j,S.rows(xs),v)) : S.Value}
  {==}

def simulate(+k: Nat,r: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+i: Nat,+j: Nat,
    +ls: W.Locals,+m: Nat,+saved: {W.get(ls,9n) == W.Saved{} : W.Slot}) ->
  {run(k,r,xs,p,d,h,n,i,j,ls,m) == trace(1n+r,xs,n,i,j) : S.Value}:
  match r:
    case 0n:
      +start = ready(xs,p,d,h,n,i,j,ls)
      %Equal.sym(S.Value,run(k,0n,xs,p,d,h,n,i,j,ls,m),
        outcome(k,xs,d,h,n,i,j,start,m,S.Fault{}),stop(k,xs,p,d,h,n,i,j,ls,m)) :
        {_ == trace(1n,xs,n,i,j) : S.Value}
      aligned(k,xs,d,h,n,i,j,start,m,S.Fault{},S.Fault{},saved,{==})
    case 1n+ +t:
      +start = ready(xs,p,d,h,n,i,j,ls)
      +tail = advanced(xs,d,h,i,j,start)
      +a = S.sum(64n,i,1n)
      +b = read(xs,j,6n)
      +more = run(k,t,xs,p,d,h,n,a,b,tail,m)
      %Equal.sym(S.Value,run(k,1n+t,xs,p,d,h,n,i,j,ls,m),
        outcome(k,xs,d,h,n,i,j,start,m,more),again(k,t,xs,p,d,h,n,i,j,ls,m)) :
        {_ == trace(2n+t,xs,n,i,j) : S.Value}
      aligned(k,xs,d,h,n,i,j,start,m,more,trace(1n+t,xs,n,a,b),saved,
        simulate(k,t,xs,p,d,h,n,a,b,tail,m,saved))

def formal(+k: Nat,xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat,n: Nat,f: Nat,s: Nat,e: Nat,+m: Nat) -> S.Value:
  epilogue(W.limited(A.after(8n,F.guard()),W.Run{entry(xs,p,d,h,n,f,s,e),W.EmptyStack{},plain()},m,k),m,k)

def enter(+k: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+f: Nat,+s: Nat,+e: Nat,+m: Nat) ->
  {formal(1n+k,xs,p,d,h,n,f,s,e,m) ==
   inside(f,S.rows(xs),run(1n+k,k,xs,p,d,h,n,0n,read(xs,f,4n),setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e)),m)) : S.Value}:
  +ls = setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e))
  +regs = ready(xs,p,d,h,n,0n,read(xs,f,4n),ls)
  %I.ended_with(I.run(k,body(),regs,m),m,1n+k) :
    {formal(1n+k,xs,p,d,h,n,f,s,e,m) == inside(f,S.rows(xs),finish(_,m,1n+k)) : S.Value}
  {==}

def execute(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+f: Nat,+s: Nat,+e: Nat,+m: Nat) ->
  {formal(1n+S.rows(xs),xs,p,d,h,n,f,s,e,m) ==
   inside(f,S.rows(xs),trace(1n+S.rows(xs),xs,n,0n,read(xs,f,4n))) : S.Value}:
  +ls = setup(xs,d,h,f,entry(xs,p,d,h,n,f,s,e))
  %simulate(1n+S.rows(xs),S.rows(xs),xs,p,d,h,n,0n,read(xs,f,4n),ls,m,{==}) :
    {formal(1n+S.rows(xs),xs,p,d,h,n,f,s,e,m) == inside(f,S.rows(xs),_) : S.Value}
  enter(S.rows(xs),xs,p,d,h,n,f,s,e,m)
