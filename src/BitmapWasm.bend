import Base
import ./CodeSplit.bend as A
import ./Backedge.bend as E
import ./BitmapWrap.bend as R
import ./Iteration.bend as I
import ./LinkFrame.bend as F
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  E.body(T.code())

def record(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,p: Nat,a: Nat,b: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,b),0n)

# Both inline headers are addressed through the record. Their payload
# pointers remain independent inputs to the linked resolver and loads.
def head(r: W.Slot,summary: Bool) -> W.Slot:
  match r:
    case W.Record{p,_,W.Cell{+a,x,W.Cell{+b,y,z}}}:
      W.Record{p,Bool.pick(Nat,summary,b,a),W.Cell{a,x,W.Cell{b,y,z}}}
    case _: W.Unknown{}

def saved(first: Bool,+g: Nat,+r: W.Slot,ls: W.Locals) -> W.Locals:
  +h = head(r,True{})
  +rest : W.Locals = W.SetAt{8n,h,W.SetAt{8n,h,W.SetAt{3n,W.Long{g},ls}}}
  +data = F.next(r)
  Bool.pick(W.Locals,first,W.SetAt{7n,W.Long{g},W.SetAt{6n,data,rest}},W.SetAt{5n,data,rest})

def ready(first: Bool,+r: W.Slot,g: Nat,+v: Nat,+ls: W.Locals) -> W.Locals:
  +old : W.Locals = W.SetAt{4n,W.Long{v},saved(first,g,r,ls)}
  W.SetAt{4n,W.Long{v},W.SetAt{2n,W.get(ls,2n),W.SetAt{0n,r,old}}}

def finish(+limit: Nat,f: W.Flow,+m: Nat) -> S.Value:
  end = W.limited(W.Step{W.Unreachable{},W.End{}},W.leave(f),m,limit)
  W.observe(W.limited(W.Step{W.Get{2n},W.End{}},W.leave(end),m,limit))

def run(+limit: Nat,n: Nat,first: Bool,r: W.Slot,g: Nat,v: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  finish(limit,I.run(n,ops(),ready(first,r,g,v,ls),m),m)

def test(signed: Cmp,order: Cmp,checks: Nat,v: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(Cmp.is_ge(signed))),Q.load(checks,order,v),R.miss())

def step(+xs: List<&2,List<&2,Nat>>,+size: Nat,+g: Nat,+v: Nat,more: S.Value) -> S.Value:
  +i = R.found(g,v)
  +j = R.next(g)
  S.choose(S.bit(Nat.is_eq(v,0n)),test(Z.compare(j,size),Nat.cmp(j,size),1n,more),
    Q.load(1n,Nat.cmp(i,S.rows(xs)),S.word(R.found(i,R.word(xs,i)))))

def state() -> W.State:
  W.Plain{W.Saved{}}

def block(c: W.Code,ls: W.Locals,m: Nat) -> W.Flow:
  W.iteration(c,ls,state(),m)

def tail(f: W.Flow,m: Nat) -> W.Flow:
  W.machine(~W.nested,A.after(1n,ops()),W.leave(f),m,0n,0n,0n)

def hit(ls: W.Locals,+m: Nat) -> W.Flow:
  tail(block(A.after(4n,A.body(ops())),ls,m),m)

def advance(ls: W.Locals,m: Nat) -> W.Flow:
  block(A.after(1n,ops()),ls,m)

# Split just after the zero test. The nonzero arm still has to
# execute its indirect read and branch out through the right labels.
def one(+r: W.Slot,+g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {block(ops(),ready(first,r,g,v,ls),m) ==
    W.Fork{Nat.is_eq(v,0n),advance(ready(first,r,g,v,ls),m),hit(ready(first,r,g,v,ls),m)} : W.Flow}:
  {==}

def observe(+limit: Nat,n: Nat,f: W.Flow,+m: Nat) -> S.Value:
  finish(limit,W.rounds(n,ops(),f,m),m)

def split(+limit: Nat,+n: Nat,+m: Nat,+b: Bool,+yes: W.Flow,+no: W.Flow) ->
  {observe(limit,n,W.Fork{b,yes,no},m) ==
    S.choose(S.bit(b),observe(limit,n,yes,m),observe(limit,n,no,m)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def selected(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  Q.load(1n,Nat.cmp(i,S.rows(xs)),S.word(R.found(i,R.word(xs,i))))

def laid(+i: Nat,ls: W.Locals,+m: Nat) -> W.Flow:
  tail(block(A.after(11n,A.body(ops())),W.SetAt{5n,W.Long{i},ls},m),m)

def prepare(+p: Nat,+cells: W.Slot,+g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {hit(ready(first,W.Record{p,0n,cells},g,v,ls),m) == laid(R.found(g,v),ready(first,W.Record{p,0n,cells},g,v,ls),m) : W.Flow}:
  match first:
    case False{}: {==}
    case True{}: {==}

# At this split the resolved index is in local 5. The previous
# values of locals 4 and 2 survive until the final branch.
def frame(r: W.Slot,v: Nat,value: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{v},W.SetAt{2n,value,W.SetAt{0n,r,ls}}}

def picked(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+a: Nat,+b: Nat,
           +i: Nat,+v: Nat,+value: W.Slot,+ls: W.Locals,+m: Nat) ->
  {observe(limit,n,laid(i,frame(record(xs,ys,p,a,b),v,value,ls),m),m) == selected(xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def increased(j: Nat,ls: W.Locals,m: Nat) -> W.Flow:
  block(A.after(5n,ops()),W.SetAt{3n,W.Long{j},ls},m)

def increase(+p: Nat,+cells: W.Slot,+g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {advance(ready(first,W.Record{p,0n,cells},g,v,ls),m) == increased(R.next(g),ready(first,W.Record{p,0n,cells},g,v,ls),m) : W.Flow}:
  match first:
    case False{}: {==}
    case True{}: {==}

def resumed(+limit: Nat,n: Nat,r: W.Slot,j: Nat,y: Nat,ls: W.Locals,m: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: run(limit,k,False{},r,j,y,ls,m)

def later(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+a: Nat,+b: Nat,
           +j: Nat,+v: Nat,+value: W.Slot,+ls: W.Locals,+m: Nat) ->
  {observe(limit,n,increased(j,frame(record(xs,ys,p,a,b),v,value,ls),m),m) ==
    test(Z.compare(j,S.rows(ys)),Nat.cmp(j,S.rows(ys)),1n,resumed(limit,n,record(xs,ys,p,a,b),j,R.word(ys,j),
      frame(record(xs,ys,p,a,b),v,value,ls),m)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def guard(+signed: Cmp,+order: Cmp,+checks: Nat,+v: S.Value) ->
  {test(signed,order,checks,v) ==
   S.choose(S.bit(Cmp.is_ge(signed)),R.miss(),S.within(Cmp.is_lt(order),v)) : S.Value}:
  match signed order checks:
    case LT{} LT{} 0n: {==}
    case LT{} LT{} 1n+k: {==}
    case LT{} EQ{} 0n: {==}
    case LT{} EQ{} 1n+k: {==}
    case LT{} GT{} 0n: {==}
    case LT{} GT{} 1n+k: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def reverse(+b: Bool,+no: S.Value,+yes: S.Value) ->
  {S.choose(S.bit(b),no,yes) == S.choose(S.bit(Bool.not(b)),yes,no) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def agree(+xs: List<&2,List<&2,Nat>>,+size: Nat,+g: Nat,+v: Nat,+more: S.Value) ->
  {step(xs,size,g,v,more) == R.step(xs,size,g,v,more) : S.Value}:
  +i = R.found(g,v)
  +j = R.next(g)
  +yes = S.word(R.found(i,R.word(xs,i)))
  +zero = S.bit(Nat.is_eq(v,0n))
  %Equal.sym(S.Value,test(Z.compare(j,size),Nat.cmp(j,size),1n,more),R.read(j,size,more),
     guard(Z.compare(j,size),Nat.cmp(j,size),1n,more)) :
    {S.choose(zero,_,Q.load(1n,Nat.cmp(i,S.rows(xs)),yes)) == R.step(xs,size,g,v,more) : S.Value}
  %Equal.sym(S.Value,Q.load(1n,Nat.cmp(i,S.rows(xs)),yes),R.hit(xs,i),F.terminal(Nat.cmp(i,S.rows(xs)),yes,yes,{==})) :
    {S.choose(zero,R.read(j,size,more),_) == R.step(xs,size,g,v,more) : S.Value}
  reverse(Nat.is_eq(v,0n),R.read(j,size,more),R.hit(xs,i))

def cells(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{_,_,fields}: fields
    case _: W.Unknown{}

def unfold(+limit: Nat,+n: Nat,+l: W.Locals,+m: Nat) ->
  {finish(limit,I.run(n,ops(),l,m),m) == observe(limit,n,block(ops(),l,m),m) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def turn(+limit: Nat,+n: Nat,+r: W.Slot,+g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {run(limit,n,first,r,g,v,ls,m) ==
    S.choose(S.bit(Nat.is_eq(v,0n)),observe(limit,n,advance(ready(first,r,g,v,ls),m),m),
      observe(limit,n,hit(ready(first,r,g,v,ls),m),m)) : S.Value}:
  +l = ready(first,r,g,v,ls)
  +lhs = run(limit,n,first,r,g,v,ls,m)
  %split(limit,n,m,Nat.is_eq(v,0n),advance(l,m),hit(l,m)) :
    {lhs == _ : S.Value}
  %one(r,g,v,ls,m,first) :
    {lhs == observe(limit,n,_,m) : S.Value}
  unfold(limit,n,l,m)

def next(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+a: Nat,+b: Nat,
           +g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {run(limit,n,first,record(xs,ys,p,a,b),g,v,ls,m) ==
   R.step(xs,S.rows(ys),g,v,resumed(limit,n,record(xs,ys,p,a,b),R.next(g),R.word(ys,R.next(g)),
     ready(first,record(xs,ys,p,a,b),g,v,ls),m)) : S.Value}:
  +r = record(xs,ys,p,a,b)
  +l = ready(first,r,g,v,ls)
  +rest : W.Locals = W.SetAt{4n,W.Long{v},saved(first,g,r,ls)}
  +lhs = run(limit,n,first,r,g,v,ls,m)
  +j = R.next(g)
  +i = R.found(g,v)
  +zero = S.bit(Nat.is_eq(v,0n))
  %agree(xs,S.rows(ys),g,v,resumed(limit,n,r,j,R.word(ys,j),l,m)) :
    {lhs == _ : S.Value}
  %later(limit,n,xs,ys,p,a,b,j,v,W.get(ls,2n),rest,m) :
    {lhs == S.choose(zero,_,selected(xs,i)) : S.Value}
  %picked(limit,n,xs,ys,p,a,b,i,v,W.get(ls,2n),rest,m) :
    {lhs == S.choose(zero,observe(limit,n,increased(j,l,m),m),_) : S.Value}
  %increase(p,cells(r),g,v,ls,m,first) :
    {lhs == S.choose(zero,observe(limit,n,_,m),observe(limit,n,laid(i,l,m),m)) : S.Value}
  %prepare(p,cells(r),g,v,ls,m,first) :
    {lhs == S.choose(zero,observe(limit,n,advance(l,m),m),observe(limit,n,_,m)) : S.Value}
  turn(limit,n,r,g,v,ls,m,first)

# Every jump back consumes one unit. Both machines fault at the same
# point if the last permitted iteration asks to load another group.
def simulate(+limit: Nat,n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+a: Nat,+b: Nat,
           +g: Nat,+v: Nat,+ls: W.Locals,+m: Nat,+first: Bool) ->
  {run(limit,n,first,record(xs,ys,p,a,b),g,v,ls,m) == R.walk(1n+n,xs,ys,g,v) : S.Value}:
  match n:
    case 0n: next(limit,0n,xs,ys,p,a,b,g,v,ls,m,first)
    case 1n+k:
      +k = k
      +r = record(xs,ys,p,a,b)
      +j = R.next(g)
      %simulate(limit,k,xs,ys,p,a,b,j,R.word(ys,j),ready(first,r,g,v,ls),m,False{}) :
        {run(limit,1n+k,first,r,g,v,ls,m) == R.step(xs,S.rows(ys),g,v,_) : S.Value}
      next(limit,1n+k,xs,ys,p,a,b,g,v,ls,m,first)
