import Base
import ./PathUse.bend as U
import ./WalkFrame.bend as Frame
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./LinearDecision.bend as D
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  Frame.loop(T.code())

def caller(f: W.Flow,m: Nat,limit: Nat) -> S.Value:
  Frame.caller(T.code(),f,m,limit)

def post(i: Nat,ls: W.Locals,m: Nat,limit: Nat) -> S.Value:
  caller(W.Run{ls,W.Push{W.Long{i},W.EmptyStack{}},W.Plain{W.Saved{}}},m,limit)

def finish(f: W.Flow,ls: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  exit = W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit)
  caller(W.resume(exit,ls),m,limit)

def record(xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat) -> W.Slot:
  W.get(T.inputs(xs,Nil{},Nil{},0n,p,0n,d,h,0n,0n),0n)

def descriptor(arg: W.Slot) -> W.Slot:
  match arg:
    case W.Record{addr,offset,W.Cell{key,v,rest}}: v
    case _: W.Unknown{}

def payload(desc: W.Slot) -> W.Slot:
  match desc:
    case W.Header{ptr,v}: v
    case _: W.Unknown{}

def start(+xs: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat,h: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{a},W.SetAt{5n,W.Saved{},W.SetAt{0n,record(xs,p,d,h),
    W.SetAt{1n,W.Long{a},W.BaseLocals{}}}}}

# The loop refreshes the first nine locals. Keep the unobserved slots
# symbolic so the invariant holds for each successor state.
def ready(xs: List<&2,List<&2,Nat>>, p: Nat,d: Nat,h: Nat,i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record(xs,p,d,h),ls}}}}}}}}}

def next(+xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.link(True{},S.cell(S.row_at(xs,i),7n))

def cached(+v: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,payload(v),W.SetAt{6n,v,ls}}

def registers(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+i: Nat,ls: W.Locals) -> W.Locals:
  +v = descriptor(record(xs,0n,d,h))
  W.SetAt{3n,W.Long{next(xs,i)},cached(v,cached(v,cached(v,ready(xs,p,d,h,i,ls))))}

def run(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>,p: Nat,d: Nat,h: Nat,+m: Nat,
        i: Nat, ls: W.Locals,outer: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,p,d,h,i,ls),m),outer,m,limit)

def loaded(+order: Cmp,a: Bool,b: Bool,+stop: S.Value,again: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(a),
     Q.load(1n,order,S.choose(S.bit(Bool.not(b)),stop,Q.load(1n,order,again))),stop))

def one(+limit: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,outer: W.Locals,again: S.Value) -> S.Value:
  +row = S.row_at(xs,i)
  +stop = post(i,outer,m,limit)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),
    loaded(Nat.cmp(i,S.rows(xs)),S.follows(S.TagIs{2n,True{},18n},i,row),
      S.follows(D.test(),i,row),stop,again),stop)

def stop(+limit: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,0n,xs,p,d,h,m,i,ls,outer) == one(limit,xs,i,m,outer,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,1n+n,xs,p,d,h,m,i,ls,outer) ==
   one(limit,xs,i,m,outer,run(limit,n,xs,p,d,h,m,next(xs,i),registers(xs,p,d,h,i,ls),outer)) : S.Value}:
  {==}

def resume(v: S.Value,ls: W.Locals,m: Nat,limit: Nat) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: post(i,ls,m,limit)
    case _: S.Fault{}

def decide(order: Cmp,a: Bool,b: Bool,+i: Nat,+v: S.Value,+ls: W.Locals,+m: Nat,+limit: Nat) ->
  {loaded(order,a,b,post(i,ls,m,limit),resume(v,ls,m,limit)) ==
   resume(S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.and(a,b),v,S.word(i))),ls,m,limit) : S.Value}:
  match order a b:
    case LT{} True{} True{}: {==}
    case LT{} True{} False{}: {==}
    case LT{} False{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

def sign(c: Cmp,+order: Cmp,+a: Bool,+b: Bool,+i: Nat,+v: S.Value,+ls: W.Locals,+m: Nat,+limit: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(c)),loaded(order,a,b,post(i,ls,m,limit),resume(v,ls,m,limit)),post(i,ls,m,limit)) ==
   resume(Bool.pick(S.Value,Cmp.is_lt(c),S.word(i),
          S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.and(a,b),v,S.word(i)))),ls,m,limit) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: decide(order,a,b,i,v,ls,m,limit)
    case GT{}: decide(order,a,b,i,v,ls,m,limit)

def advance(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+m: Nat,+i: Nat,+outer: W.Locals,+v: S.Value,
            ih: {v == resume(D.follow(n,xs,next(xs,i)),outer,m,limit) : S.Value}) ->
  {one(limit,xs,i,m,outer,v) == resume(D.follow(1n+n,xs,i),outer,m,limit) : S.Value}:
  +row = S.row_at(xs,i)
  +later = D.follow(n,xs,next(xs,i))
  %Equal.sym(S.Value,v,resume(later,outer,m,limit),ih) :
    {one(limit,xs,i,m,outer,_) == resume(D.follow(1n+n,xs,i),outer,m,limit) : S.Value}
  sign(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),S.follows(S.TagIs{2n,True{},18n},i,row),
    S.follows(D.test(),i,row),i,later,outer,m,limit)

def simulate(+limit: Nat,n: Nat,+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,n,xs,p,d,h,m,i,ls,outer) == resume(D.follow(1n+n,xs,i),outer,m,limit) : S.Value}:
  match n:
    case 0n:
      %advance(limit,0n,xs,m,i,outer,S.Fault{},{==}) : {run(limit,0n,xs,p,d,h,m,i,ls,outer) == _ : S.Value}
      stop(limit,xs,p,d,h,m,i,ls,outer)
    case 1n+ +k:
      +j = next(xs,i)
      +fresh = registers(xs,p,d,h,i,ls)
      %advance(limit,1n+k,xs,m,i,outer,run(limit,k,xs,p,d,h,m,j,fresh,outer),
         simulate(limit,k,xs,p,d,h,m,j,fresh,outer)) :
        {run(limit,1n+k,xs,p,d,h,m,i,ls,outer) == _ : S.Value}
      step(limit,k,xs,p,d,h,m,i,ls,outer)

def outer(ls: W.Locals) -> W.Locals:
  W.SetAt{Bool.pick(Nat,L.storage(),4n,7n),W.Saved{},ls}

def enter(+k: Nat,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.run_with(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,1n+k) ==
   run(1n+k,k,xs,p,d,h,m,i,start(xs,i,p,d,h),outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v))) : S.Value}:
  +original = outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v))
  +ls = ready(xs,p,d,h,i,start(xs,i,p,d,h))
  %I.ended_with(I.run(k,ops(),ls,m),m,1n+k) :
    {W.run_with(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,1n+k) == finish(_,original,m,1n+k) : S.Value}
  {==}

def apply_walk(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,xs) ==
   resume(D.endpoint(xs,i),outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,1n+S.rows(xs)) : S.Value}:
  +n = S.rows(xs)
  +ls = outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v))
  %simulate(1n+n,n,xs,p,d,h,m,i,start(xs,i,p,d,h),ls) :
    {W.walk(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,xs) == _ : S.Value}
  enter(n,xs,ys,zs,i,p,q,d,h,u,v,m)

# At a successful return, continue at the saved caller pc with the
# cursor on the operand stack. These tests account for each explicit
# bounds check as well as each actual memory access.
def test(storage: Bool,+sign: Cmp,+bound: Cmp,+v: Nat,+zero: Bool) -> S.Value:
  match storage:
    case True{}:
      S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),Q.load(1n,bound,S.bit(Bool.not(Bool.not(zero)))))
    case False{}:
      S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,bound,
        S.choose(S.bit(Bool.not(Bool.not(zero))),S.boundary(True{},0n),S.word(v))),S.boundary(True{},0n))

def from_slot(+storage: Bool,negative: Bool,past: Bool,inside: Bool,found: S.Value) -> S.Value:
  +miss = D.other(storage,True{})
  S.choose(S.bit(negative),miss,S.choose(S.bit(Bool.not(past)),
    S.choose(S.bit(inside),found,S.Fault{}),miss))

def resolve(+storage: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+s: Nat) -> S.Value:
  +v = S.cell(S.row_at(zs,s),0n)
  +zero = Nat.is_eq(S.cell(S.row_at(ys,v),14n),0n)
  from_slot(storage,Cmp.is_lt(Z.compare(s,0n)),Cmp.is_ge(Z.compare(s,S.rows(zs))),
    Nat.is_lt(s,S.rows(zs)),test(storage,Z.compare(v,0n),Nat.cmp(v,S.rows(ys)),v,zero))

def classify(storage: Bool,c: Cmp,+bound: Cmp,active: Bool,a: Bool,b: Bool,found: S.Value) -> S.Value:
  match storage:
    case True{}:
      S.choose(S.bit(Cmp.is_ge(c)),Q.load(1n,bound,
        S.choose(S.bit(Bool.not(active)),S.choose(S.bit(a),S.bit(True{}),S.bit(b)),
          Q.load(0n,bound,found))),S.bit(False{}))
    case False{}:
      +miss = S.boundary(True{},0n)
      S.choose(S.bit(Cmp.is_lt(c)),miss,Q.load(1n,bound,
        S.choose(S.bit(Bool.not(Bool.not(active))),Q.load(1n,bound,found),miss)))

def returned(+storage: Bool,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  +row = S.row_at(xs,j)
  +kind = S.link(True{},S.cell(row,2n))
  classify(storage,Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(kind,17n),
    Nat.is_eq(kind,21n),Nat.is_eq(kind,22n),resolve(storage,ys,zs,S.link(True{},S.cell(row,11n))))

def observed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+j: Nat,+limit: Nat) ->
  {post(j,outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,limit) == returned(L.storage(),xs,ys,zs,j) : S.Value}:
  {==}

def checked(storage: Bool,c: Cmp,bound: Cmp,+v: Nat,zero: Bool) ->
  {test(storage,c,bound,v,zero) ==
   D.check(storage,Cmp.is_lt(c),Cmp.is_lt(bound),v,Bool.not(zero)) : S.Value}:
  match storage c bound zero:
    case True{} LT{} _ _: {==}
    case False{} LT{} _ _: {==}
    case True{} EQ{} LT{} _: {==}
    case True{} GT{} LT{} _: {==}
    case True{} EQ{} EQ{} _: {==}
    case True{} GT{} EQ{} _: {==}
    case True{} EQ{} GT{} _: {==}
    case True{} GT{} GT{} _: {==}
    case False{} EQ{} LT{} True{}: {==}
    case False{} EQ{} LT{} False{}: {==}
    case False{} GT{} LT{} True{}: {==}
    case False{} GT{} LT{} False{}: {==}
    case False{} EQ{} EQ{} _: {==}
    case False{} GT{} EQ{} _: {==}
    case False{} EQ{} GT{} _: {==}
    case False{} GT{} GT{} _: {==}

def selected(+storage: Bool,negative: Bool,past: Bool,inside: Bool,+a: S.Value,+b: S.Value,
             eq: {a == b : S.Value}) ->
  {from_slot(storage,negative,past,inside,a) == D.lookup(storage,negative,past,inside,b) : S.Value}:
  match negative past inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: eq

def named(+storage: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+s: Nat) ->
  {resolve(storage,ys,zs,s) == D.name(storage,ys,zs,s) : S.Value}:
  +v = S.cell(S.row_at(zs,s),0n)
  +zero = Nat.is_eq(S.cell(S.row_at(ys,v),14n),0n)
  +sign = Z.compare(v,0n)
  +order = Nat.cmp(v,S.rows(ys))
  selected(storage,Cmp.is_lt(Z.compare(s,0n)),Cmp.is_ge(Z.compare(s,S.rows(zs))),
    Nat.is_lt(s,S.rows(zs)),test(storage,sign,order,v,zero),D.entry(storage,ys,v),
    checked(storage,sign,order,v,zero))

def terminal_test(storage: Bool,sign: Cmp,inside: Cmp,active: Bool,a: Bool,b: Bool,
                  +x: S.Value,+y: S.Value,eq: {x == y : S.Value}) ->
  {classify(storage,sign,inside,active,a,b,x) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),D.other(storage,False{}),S.within(Cmp.is_lt(inside),
     Bool.pick(S.Value,active,y,D.other(storage,Bool.or(a,b))))) : S.Value}:
  match storage sign inside active a:
    case True{} LT{} _ _ _: {==}
    case False{} LT{} _ _ _: {==}
    case True{} EQ{} EQ{} _ _: {==}
    case True{} GT{} EQ{} _ _: {==}
    case True{} EQ{} GT{} _ _: {==}
    case True{} GT{} GT{} _ _: {==}
    case False{} EQ{} EQ{} _ _: {==}
    case False{} GT{} EQ{} _ _: {==}
    case False{} EQ{} GT{} _ _: {==}
    case False{} GT{} GT{} _ _: {==}
    case True{} EQ{} LT{} True{} _: eq
    case True{} GT{} LT{} True{} _: eq
    case True{} EQ{} LT{} False{} True{}: {==}
    case True{} GT{} LT{} False{} True{}: {==}
    case True{} EQ{} LT{} False{} False{}: {==}
    case True{} GT{} LT{} False{} False{}: {==}
    case False{} EQ{} LT{} True{} _: eq
    case False{} GT{} LT{} True{} _: eq
    case False{} EQ{} LT{} False{} _: {==}
    case False{} GT{} LT{} False{} _: {==}

def consistent(+storage: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat) ->
  {returned(storage,xs,ys,zs,j) == D.terminal(storage,xs,ys,zs,j) : S.Value}:
  +row = S.row_at(xs,j)
  +k = S.link(True{},S.cell(row,2n))
  +s = S.link(True{},S.cell(row,11n))
  terminal_test(storage,Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(k,17n),
    Nat.is_eq(k,21n),Nat.is_eq(k,22n),resolve(storage,ys,zs,s),D.name(storage,ys,zs,s),named(storage,ys,zs,s))

def terminal(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+j: Maybe<&2,Nat>,+limit: Nat) ->
  {resume(U.value(j),outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,limit) ==
   D.finish(L.storage(),xs,ys,zs,U.value(j)) : S.Value}:
  match j:
    case None{}: {==}
    case Some{+t}:
      Equal.trans(S.Value,post(t,outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,limit),
        returned(L.storage(),xs,ys,zs,t),D.terminal(L.storage(),xs,ys,zs,t),
        observed(xs,ys,zs,i,p,q,d,h,u,v,m,t,limit),consistent(L.storage(),xs,ys,zs,t))

def continue_at(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+w: S.Value,+limit: Nat,path: U.End(w)) ->
  {resume(w,outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,limit) ==
   D.finish(L.storage(),xs,ys,zs,w) : S.Value}:
  (j,eq) = path
  +j = j
  %Equal.sym(S.Value,w,U.value(j),eq) :
    {resume(_,outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v)),m,limit) == D.finish(L.storage(),xs,ys,zs,_) : S.Value}
  terminal(xs,ys,zs,i,p,q,d,h,u,v,m,j,limit)

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat,+p: Nat,+q: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,xs) == D.result(L.storage(),xs,ys,zs,i) : S.Value}:
  +limit : Nat = 1n+S.rows(xs)
  +a = outer(T.inputs(xs,ys,zs,i,p,q,d,h,u,v))
  %Equal.sym(S.Value,W.walk(T.code(),T.inputs(xs,ys,zs,i,p,q,d,h,u,v),m,xs),
     resume(D.endpoint(xs,i),a,m,limit),apply_walk(xs,ys,zs,i,p,q,d,h,u,v,m)) :
    {_ == D.result(L.storage(),xs,ys,zs,i) : S.Value}
  continue_at(xs,ys,zs,i,p,q,d,h,u,v,m,D.endpoint(xs,i),limit,U.end(limit,xs,7n,True{},D.gate(),i))
