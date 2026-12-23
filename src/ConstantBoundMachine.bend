import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Wasm.bend as W
import ./Backedge.bend as B
import ./Iteration.bend as I
import ./Query.bend as Q
import ./Target.bend as T
import ./ConstantBound.bend as A

type Memory is Data:
  At{record: Nat, data: Nat, header: Nat}

def rows(xs: List<&2,List<&2,Nat>>, p: Nat) -> W.Slot:
  W.Rows{p,35n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{17n,3n,W.Word{},W.Column{25n,4n,W.Word{},W.Unknown{}}}}},xs}

def owner(xs: List<&2,List<&2,Nat>>, limit: Nat, mem: Memory) -> W.Slot:
  match mem:
    case At{r,p,h}: W.Record{r,0n,W.Cell{0n,W.Header{h,rows(xs,p)},W.Cell{52n,W.Long{limit},W.Unknown{}}}}

def slot(best: Maybe<&2,Nat>) -> W.Slot:
  match best:
    case None{}: W.Limit{True{},0n}
    case Some{b}: W.Long{b}

def ops() -> W.Code:
  B.body(T.code())

# The locals at the start of a visit.
def ready(+r: W.Slot, limit: Nat, x: Nat, i: Nat, best: Maybe<&2,Nat>, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Saved{},W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.Long{limit},W.SetAt{4n,W.Long{i},
    W.SetAt{3n,slot(best),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}

def after(f: W.Flow, +m: Nat, +total: Nat) -> S.Value:
  kept = W.limited(W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}},W.leave(f),m,total)
  W.observe(W.limited(W.Step{W.Get{8n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}},W.leave(kept),m,total))

def loop(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +mem: Memory, +m: Nat, i: Nat, best: Maybe<&2,Nat>, +ls: W.Locals) -> S.Value:
  after(I.run(n,ops(),ready(owner(xs,limit,mem),limit,x,i,best,ls),m),m,1n+S.rows(xs))

# The scratch locals after a visit has read its row.
def seen(+r: W.Slot, +i: Nat, +ls: W.Locals) -> W.Locals:
  match r:
    case W.Record{_,_,W.Cell{_,W.Header{h,W.Rows{+p,+stride,+cols,+xs}},_}}:
      W.SetAt{9n,W.row_pointer(p,stride,cols,xs,i),W.SetAt{7n,W.Rows{p,stride,cols,xs},
        W.SetAt{9n,W.Header{h,W.Rows{p,stride,cols,xs}},W.SetAt{6n,W.Long{i},ls}}}}
    case _: ls

def missed(+r: W.Slot, +i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{D.next(i)},seen(r,i,ls)}

def kept(+r: W.Slot, +i: Nat, u: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{D.next(i)},W.SetAt{6n,W.Long{u},seen(r,i,ls)}}

def taken(+r: W.Slot, +i: Nat, +u: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{D.next(i)},W.SetAt{3n,W.Long{u},W.SetAt{6n,W.Long{u},seen(r,i,ls)}}}

# The tests of one visit in the order of the compiled code.
def gain(best: Maybe<&2,Nat>, +u: Nat, same: S.Value, +more: S.Value) -> S.Value:
  match best:
    case None{}: more
    case Some{+b}: S.choose(S.bit(Cmp.is_lt(Z.compare(b,0n))),more,S.choose(S.bit(Cmp.is_ge(Z.compare(u,b))),same,more))

def turn(past: Cmp, +order: Cmp, eq: Bool, field: Cmp, array: Bool, size: Cmp, quit: S.Value, +miss: S.Value, found: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(past)),quit,Q.load(1n,order,S.choose(S.bit(Bool.not(eq)),miss,S.choose(S.bit(Cmp.is_ge(field)),miss,
    S.choose(S.bit(Bool.not(array)),miss,S.choose(S.bit(Cmp.is_le(size)),miss,found))))))

def visit(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +best: Maybe<&2,Nat>, miss: S.Value, same: S.Value, more: S.Value) -> S.Value:
  +row = S.row_at(xs,i)
  turn(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),x),Z.compare(S.cell(row,1n),0n),
    S.negative_equal(1n,S.cell(row,3n)),Z.compare(S.cell(row,4n),0n),S.Good{A.answer(best)},miss,gain(best,A.bound(row),same,more))

def exhausted(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +mem: Memory, +m: Nat, +i: Nat, +best: Maybe<&2,Nat>, +ls: W.Locals) ->
  {loop(0n,xs,limit,x,mem,m,i,best,ls) == visit(xs,limit,x,i,best,S.Fault{},S.Fault{},S.Fault{}) : S.Value}:
  match mem best:
    case At{r,p,h} None{}: {==}
    case At{r,p,h} Some{b}: {==}

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +mem: Memory, +m: Nat, +i: Nat, +best: Maybe<&2,Nat>, +ls: W.Locals) ->
  {loop(1n+n,xs,limit,x,mem,m,i,best,ls) == visit(xs,limit,x,i,best,
    loop(n,xs,limit,x,mem,m,D.next(i),best,missed(owner(xs,limit,mem),i,ready(owner(xs,limit,mem),limit,x,i,best,ls))),
    loop(n,xs,limit,x,mem,m,D.next(i),best,kept(owner(xs,limit,mem),i,A.bound(S.row_at(xs,i)),ready(owner(xs,limit,mem),limit,x,i,best,ls))),
    loop(n,xs,limit,x,mem,m,D.next(i),Some{A.bound(S.row_at(xs,i))},taken(owner(xs,limit,mem),i,A.bound(S.row_at(xs,i)),ready(owner(xs,limit,mem),limit,x,i,best,ls)))) : S.Value}:
  match mem best:
    case At{r,p,h} None{}: {==}
    case At{r,p,h} Some{b}: {==}

def chosen(low: Cmp, less: Cmp, +u: Nat, +b: Nat, f: @+v:Maybe<&2,Nat> -> S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(low)),f(Some{u}),S.choose(S.bit(Cmp.is_ge(less)),f(Some{b}),f(Some{u}))) ==
   f(Bool.pick(Maybe<&2,Nat>,Bool.or(Cmp.is_lt(low),Cmp.is_lt(less)),Some{u},Some{b})) : S.Value}:
  match low less:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def gained(best: Maybe<&2,Nat>, +u: Nat, f: @+v:Maybe<&2,Nat> -> S.Value) ->
  {gain(best,u,f(best),f(Some{u})) == f(A.least(u,best)) : S.Value}:
  match best:
    case None{}: {==}
    case Some{+b}: chosen(Z.compare(b,0n),Z.compare(u,b),u,b,f)

def settled(past: Cmp, order: Cmp, eq: Bool, field: Cmp, array: Bool, size: Cmp, +best: Maybe<&2,Nat>, +new: Maybe<&2,Nat>, +found: S.Value,
            +quit: S.Value, f: @+v:Maybe<&2,Nat> -> S.Value, ok: {found == f(new) : S.Value}) ->
  {turn(past,order,eq,field,array,size,quit,f(best),found) ==
   S.choose(S.bit(Cmp.is_lt(past)),S.within(Cmp.is_lt(order),f(Bool.pick(Maybe<&2,Nat>,
     Bool.and(Bool.and(Bool.and(eq,Cmp.is_lt(field)),array),Cmp.is_gt(size)),new,best))),quit) : S.Value}:
  match past order eq field array size:
    case EQ{} _ _ _ _ _: {==}
    case GT{} _ _ _ _ _: {==}
    case LT{} EQ{} _ _ _ _: {==}
    case LT{} GT{} _ _ _ _: {==}
    case LT{} LT{} False{} _ _ _: {==}
    case LT{} LT{} True{} EQ{} _ _: {==}
    case LT{} LT{} True{} GT{} _ _: {==}
    case LT{} LT{} True{} LT{} False{} _: {==}
    case LT{} LT{} True{} LT{} True{} LT{}: {==}
    case LT{} LT{} True{} LT{} True{} EQ{}: {==}
    case LT{} LT{} True{} LT{} True{} GT{}: ok

def next(+k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +m: Nat, i: Nat, +best: Maybe<&2,Nat>) -> S.Value:
  A.fold(1n+k,S.Modulo{m},xs,limit,x,D.next(i),best)

# Any locals that keep the arguments and the pair of the loop give the
# same answer, so each branch of a visit can continue with its own.
def run(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +mem: Memory, +m: Nat, +i: Nat, +best: Maybe<&2,Nat>, +ls: W.Locals) ->
  {loop(n,xs,limit,x,mem,m,i,best,ls) == A.fold(1n+n,S.Modulo{m},xs,limit,x,i,best) : S.Value}:
  match n:
    case 0n:
      +row = S.row_at(xs,i)
      +u = A.bound(row)
      %settled(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),x),Z.compare(S.cell(row,1n),0n),
          S.negative_equal(1n,S.cell(row,3n)),Z.compare(S.cell(row,4n),0n),best,A.least(u,best),gain(best,u,S.Fault{},S.Fault{}),
          S.Good{A.answer(best)},+v => S.Fault{},gained(best,u,+v => S.Fault{})) :
        {loop(0n,xs,limit,x,mem,m,i,best,ls) == _ : S.Value}
      exhausted(xs,limit,x,mem,m,i,best,ls)
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +u = A.bound(row)
      +r = owner(xs,limit,mem)
      +now = ready(r,limit,x,i,best,ls)
      +j = D.next(i)
      %settled(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),x),Z.compare(S.cell(row,1n),0n),
          S.negative_equal(1n,S.cell(row,3n)),Z.compare(S.cell(row,4n),0n),best,A.least(u,best),gain(best,u,next(k,xs,limit,x,m,i,best),next(k,xs,limit,x,m,i,Some{u})),
          S.Good{A.answer(best)},+v => next(k,xs,limit,x,m,i,v),gained(best,u,+v => next(k,xs,limit,x,m,i,v))) :
        {loop(1n+k,xs,limit,x,mem,m,i,best,ls) == _ : S.Value}
      %run(k,xs,limit,x,mem,m,j,Some{u},taken(r,i,u,now)) :
        {loop(1n+k,xs,limit,x,mem,m,i,best,ls) == visit(xs,limit,x,i,best,next(k,xs,limit,x,m,i,best),next(k,xs,limit,x,m,i,best),_) : S.Value}
      %run(k,xs,limit,x,mem,m,j,best,kept(r,i,u,now)) :
        {loop(1n+k,xs,limit,x,mem,m,i,best,ls) == visit(xs,limit,x,i,best,next(k,xs,limit,x,m,i,best),_,loop(k,xs,limit,x,mem,m,j,Some{u},taken(r,i,u,now))) : S.Value}
      %run(k,xs,limit,x,mem,m,j,best,missed(r,i,now)) :
        {loop(1n+k,xs,limit,x,mem,m,i,best,ls) == visit(xs,limit,x,i,best,_,loop(k,xs,limit,x,mem,m,j,best,kept(r,i,u,now)),loop(k,xs,limit,x,mem,m,j,Some{u},taken(r,i,u,now))) : S.Value}
      advance(k,xs,limit,x,mem,m,i,best,ls)

def start(limit: Nat, args: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{limit},W.SetAt{4n,W.Long{0n},W.SetAt{3n,W.Limit{True{},0n},W.SetAt{8n,W.Saved{},args}}}}

def entry(low: Cmp, zero: Bool, +none: S.Value, go: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(low)),none,S.choose(S.bit(Bool.not(zero)),go,none))

def enter(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,r,p,h),m,xs) ==
   entry(Z.compare(S.bits64(key),0n),Nat.is_eq(limit,0n),S.boundary(True{},0n),
     loop(S.rows(xs),xs,limit,S.bits64(key),At{r,p,h},m,0n,None{},start(limit,T.inputs(xs,limit,key,r,p,h)))) : S.Value}:
  +args = T.inputs(xs,limit,key,r,p,h)
  +f = I.run(S.rows(xs),ops(),ready(owner(xs,limit,At{r,p,h}),limit,S.bits64(key),0n,None{},start(limit,args)),m)
  %I.ended_with(f,m,1n+S.rows(xs)) :
    {W.walk(T.code(),args,m,xs) == entry(Z.compare(S.bits64(key),0n),Nat.is_eq(limit,0n),S.boundary(True{},0n),after(_,m,1n+S.rows(xs))) : S.Value}
  {==}

def entered(low: Cmp, zero: Bool, +none: S.Value, +go: S.Value) ->
  {entry(low,zero,none,go) == S.choose(S.bit(Bool.or(Cmp.is_lt(low),zero)),none,go) : S.Value}:
  match low zero:
    case LT{} _: {==}
    case EQ{} True{}: {==}
    case EQ{} False{}: {==}
    case GT{} True{}: {==}
    case GT{} False{}: {==}

def compiled(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +r: Nat, +p: Nat, +h: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,r,p,h),m,xs) == A.result(S.Modulo{m},xs,limit,S.bits64(key)) : S.Value}:
  +x = S.bits64(key)
  +go = loop(S.rows(xs),xs,limit,x,At{r,p,h},m,0n,None{},start(limit,T.inputs(xs,limit,key,r,p,h)))
  %run(S.rows(xs),xs,limit,x,At{r,p,h},m,0n,None{},start(limit,T.inputs(xs,limit,key,r,p,h))) :
    {W.walk(T.code(),T.inputs(xs,limit,key,r,p,h),m,xs) == S.choose(S.bit(A.absent(x,limit)),S.boundary(True{},0n),_) : S.Value}
  %entered(Z.compare(x,0n),Nat.is_eq(limit,0n),S.boundary(True{},0n),go) :
    {W.walk(T.code(),T.inputs(xs,limit,key,r,p,h),m,xs) == _ : S.Value}
  enter(xs,limit,key,r,p,h,m)
