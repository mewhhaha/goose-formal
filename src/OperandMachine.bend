import Base
import ./PathUse.bend as U
import ./OperandDecision.bend as D
import ./OperandRows.bend as O
import ./WalkFrame.bend as F
import ./Iteration.bend as I
import ./LAWS.bend as L
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  F.loop(T.code())

def record(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,0n,0n,p,d,h,u,v),0n)

def state(xs: List<&2,List<&2,Nat>>) -> W.State:
  W.initial(record(xs,Nil{},0n,0n,0n,0n,0n))

def post(xs: List<&2,List<&2,Nat>>,i: Nat,ls: W.Locals,m: Nat,limit: Nat) -> S.Value:
  F.caller(T.code(),W.Run{ls,W.Push{W.Long{i},W.EmptyStack{}},state(xs)},m,limit)

def finish(f: W.Flow,ls: W.Locals,m: Nat,limit: Nat) -> S.Value:
  F.finish(T.code(),f,ls,m,limit)

def descriptor(arg: W.Slot) -> W.Slot:
  match arg:
    case W.Record{addr,offset,W.Cell{key,first,W.Cell{second,v,rest}}}: v
    case _: W.Unknown{}

def payload(desc: W.Slot) -> W.Slot:
  match desc:
    case W.Header{ptr,v}: v
    case _: W.Unknown{}

def start(arg: W.Slot,+t: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{t},W.SetAt{5n,W.Saved{},W.SetAt{0n,arg,
    W.SetAt{1n,W.Long{t},W.BaseLocals{}}}}}

def ready(arg: W.Slot,i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}

def next(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),1n)

def cached(+v: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,payload(v),W.SetAt{6n,v,ls}}

def registers(ys: List<&2,List<&2,Nat>>,+arg: W.Slot,+i: Nat,ls: W.Locals) -> W.Locals:
  +v = descriptor(arg)
  W.SetAt{3n,W.Long{next(ys,i)},cached(v,cached(v,ready(arg,i,ls)))}

# Unlike a stand-alone read, the loop runs inside the caller's
# reservation. It must leave the entire unpublished batch untouched.
def rounds(+n: Nat,xs: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat) -> W.Flow:
  W.rounds(n,ops(),W.scheduled(n,ops(),ls,state(xs),m),m)

def run(limit: Nat,n: Nat,xs: List<&2,List<&2,Nat>>,arg: W.Slot,+m: Nat,
        i: Nat,ls: W.Locals,outer: W.Locals) -> S.Value:
  finish(rounds(n,xs,ready(arg,i,ls),m),outer,m,limit)

def loaded(+order: Cmp,a: Bool,stop: S.Value,again: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(Bool.not(a)),stop,Q.load(1n,order,again)))

def one(limit: Nat,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,m: Nat,
        outer: W.Locals,again: S.Value) -> S.Value:
  +row = S.row_at(ys,i)
  +stop = post(xs,i,outer,m,limit)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),
    loaded(Nat.cmp(i,S.rows(ys)),S.follows(D.gate(),i,row),stop,again),stop)

def stop(+limit: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,0n,xs,record(xs,ys,p,d,h,u,v),m,i,ls,outer) == one(limit,xs,ys,i,m,outer,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,1n+n,xs,record(xs,ys,p,d,h,u,v),m,i,ls,outer) ==
   one(limit,xs,ys,i,m,outer,run(limit,n,xs,record(xs,ys,p,d,h,u,v),m,next(ys,i),registers(ys,record(xs,ys,p,d,h,u,v),i,ls),outer)) : S.Value}:
  {==}

def resume(xs: List<&2,List<&2,Nat>>,v: S.Value,ls: W.Locals,m: Nat,limit: Nat) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: post(xs,i,ls,m,limit)
    case _: S.Fault{}

def decide(order: Cmp,a: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: S.Value,+ls: W.Locals,+m: Nat,+limit: Nat) ->
  {loaded(order,a,post(xs,i,ls,m,limit),resume(xs,v,ls,m,limit)) ==
   resume(xs,S.within(Cmp.is_lt(order),Bool.pick(S.Value,a,v,S.word(i))),ls,m,limit) : S.Value}:
  match order a:
    case LT{} True{}: {==}
    case LT{} False{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def sign(c: Cmp,+order: Cmp,+a: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: S.Value,+ls: W.Locals,+m: Nat,+limit: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(c)),loaded(order,a,post(xs,i,ls,m,limit),resume(xs,v,ls,m,limit)),post(xs,i,ls,m,limit)) ==
   resume(xs,Bool.pick(S.Value,Cmp.is_lt(c),S.word(i),
          S.within(Cmp.is_lt(order),Bool.pick(S.Value,a,v,S.word(i)))),ls,m,limit) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: decide(order,a,xs,i,v,ls,m,limit)
    case GT{}: decide(order,a,xs,i,v,ls,m,limit)

def advance(+limit: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+i: Nat,+outer: W.Locals,+v: S.Value,
            ih: {v == resume(xs,D.follow(n,ys,next(ys,i)),outer,m,limit) : S.Value}) ->
  {one(limit,xs,ys,i,m,outer,v) == resume(xs,D.follow(1n+n,ys,i),outer,m,limit) : S.Value}:
  +row = S.row_at(ys,i)
  +later = D.follow(n,ys,next(ys,i))
  %Equal.sym(S.Value,v,resume(xs,later,outer,m,limit),ih) :
    {one(limit,xs,ys,i,m,outer,_) == resume(xs,D.follow(1n+n,ys,i),outer,m,limit) : S.Value}
  sign(Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),S.follows(D.gate(),i,row),xs,i,later,outer,m,limit)

def simulate(+limit: Nat,n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+i: Nat,+ls: W.Locals,+outer: W.Locals) ->
  {run(limit,n,xs,record(xs,ys,p,d,h,u,v),m,i,ls,outer) == resume(xs,D.follow(1n+n,ys,i),outer,m,limit) : S.Value}:
  match n:
    case 0n:
      %advance(limit,0n,xs,ys,m,i,outer,S.Fault{},{==}) :
        {run(limit,0n,xs,record(xs,ys,p,d,h,u,v),m,i,ls,outer) == _ : S.Value}
      stop(limit,xs,ys,p,d,h,u,v,m,i,ls,outer)
    case 1n+ +k:
      +arg = record(xs,ys,p,d,h,u,v)
      +j = next(ys,i)
      +fresh = registers(ys,arg,i,ls)
      %advance(limit,1n+k,xs,ys,m,i,outer,run(limit,k,xs,arg,m,j,fresh,outer),
         simulate(limit,k,xs,ys,p,d,h,u,v,m,j,fresh,outer)) :
        {run(limit,1n+k,xs,arg,m,i,ls,outer) == _ : S.Value}
      step(limit,k,xs,ys,p,d,h,u,v,m,i,ls,outer)

def outer(+ls: W.Locals) -> W.Locals:
  +desc = descriptor(W.get(ls,0n))
  W.SetAt{6n,payload(desc),W.SetAt{8n,desc,ls}}

def enter(+k: Nat,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.run_with(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,1n+k) ==
   run(1n+k,k,xs,record(xs,ys,p,d,h,u,v),m,t,start(record(xs,ys,p,d,h,u,v),t),
     outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v))) : S.Value}:
  +original = outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v))
  +arg = record(xs,ys,p,d,h,u,v)
  +ls = ready(arg,t,start(arg,t))
  %I.ended_in(rounds(k,xs,ls,m),m,1n+k,W.allowance(T.code())) :
    {W.run_with(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,1n+k) == finish(_,original,m,1n+k) : S.Value}
  {==}

def apply_walk(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,ys) ==
   resume(xs,D.endpoint(ys,t),outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,1n+S.rows(ys)) : S.Value}:
  +n = S.rows(ys)
  +ls = outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v))
  %simulate(1n+n,n,xs,ys,p,d,h,u,v,m,t,start(record(xs,ys,p,d,h,u,v),t),ls) :
    {W.walk(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,ys) == _ : S.Value}
  enter(n,xs,ys,a,t,b,p,d,h,u,v,m)

def named(xs: List<&2,List<&2,Nat>>,a: Nat) -> S.Value:
  S.Good{O.identifier(xs,a)}

def special(array: Bool,+xs: List<&2,List<&2,Nat>>,a: Nat,+b: Nat) -> S.Value:
  match array:
    case True{}: S.Good{O.marked(34n,xs,a,b)}
    case False{}: Q.load(1n,Nat.cmp(b,S.rows(xs)),S.Good{O.member(xs,a,D.token(xs,b))})

def branch(array: Bool,+kind: Nat,short: S.Value,+full: S.Value) -> S.Value:
  match array:
    case True{}:
      S.choose(S.bit(Nat.is_eq(kind,5n)),full,S.choose(S.bit(Nat.is_eq(kind,6n)),full,short))
    case False{}:
      S.choose(S.bit(Bool.not(Bool.not(Nat.is_eq(kind,8n)))),full,short)

def returned(+array: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,b: Nat,+j: Nat) -> S.Value:
  +kind = S.cell(S.row_at(ys,j),0n)
  Q.load(1n,Nat.cmp(j,S.rows(ys)),branch(array,kind,named(xs,a),special(array,xs,a,b)))

# Check both branches of the actual continuation, including the saved
# result ID, the published table, and every load guard on the way.
def observed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+j: Nat,+limit: Nat) ->
  {post(xs,j,outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,limit) == returned(L.array(),xs,ys,a,b,j) : S.Value}:
  {==}

def checked(order: Cmp,+v: S.Value) ->
  {Q.load(1n,order,v) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def array_case(x: Bool,y: Bool,+short: S.Value,+full: S.Value) ->
  {S.choose(S.bit(x),full,S.choose(S.bit(y),full,short)) ==
   Bool.pick(S.Value,Bool.and(Bool.not(x),Bool.not(y)),short,full) : S.Value}:
  match x y:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def field_case(x: Bool,+short: S.Value,+full: S.Value) ->
  {S.choose(S.bit(Bool.not(Bool.not(x))),full,short) == Bool.pick(S.Value,Bool.not(x),short,full) : S.Value}:
  match x:
    case True{}: {==}
    case False{}: {==}

def taken(+array: Bool,+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat) ->
  {special(array,xs,a,b) == D.special(array,xs,a,b) : S.Value}:
  match array:
    case True{}: {==}
    case False{}: checked(Nat.cmp(b,S.rows(xs)),S.Good{O.member(xs,a,D.token(xs,b))})

def dispatch(+array: Bool,+kind: Nat,+short: S.Value,+full: S.Value) ->
  {branch(array,kind,short,full) == Bool.pick(S.Value,D.plain(array,kind),short,full) : S.Value}:
  match array:
    case True{}: array_case(Nat.is_eq(kind,5n),Nat.is_eq(kind,6n),short,full)
    case False{}: field_case(Nat.is_eq(kind,8n),short,full)

def agree(+array: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+j: Nat) ->
  {returned(array,xs,ys,a,b,j) == D.terminal(array,xs,ys,a,b,j) : S.Value}:
  +kind = S.cell(S.row_at(ys,j),0n)
  +short = named(xs,a)
  +full = special(array,xs,a,b)
  +inside = Nat.is_lt(j,S.rows(ys))
  %taken(array,xs,a,b) :
    {returned(array,xs,ys,a,b,j) == S.within(inside,Bool.pick(S.Value,D.plain(array,kind),short,_)) : S.Value}
  %dispatch(array,kind,short,full) :
    {returned(array,xs,ys,a,b,j) == S.within(inside,_) : S.Value}
  checked(Nat.cmp(j,S.rows(ys)),branch(array,kind,short,full))

def terminal(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+k: Maybe<&2,Nat>,+limit: Nat) ->
  {resume(xs,U.value(k),outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,limit) ==
   D.finish(L.array(),xs,ys,a,b,U.value(k)) : S.Value}:
  match k:
    case None{}: {==}
    case Some{+j}:
      Equal.trans(S.Value,post(xs,j,outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,limit),
        returned(L.array(),xs,ys,a,b,j),D.terminal(L.array(),xs,ys,a,b,j),
        observed(xs,ys,a,t,b,p,d,h,u,v,m,j,limit),agree(L.array(),xs,ys,a,b,j))

def continue_at(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat,+w: S.Value,+limit: Nat,path: U.End(w)) ->
  {resume(xs,w,outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,limit) ==
   D.finish(L.array(),xs,ys,a,b,w) : S.Value}:
  (j,eq) = path
  +j = j
  %Equal.sym(S.Value,w,U.value(j),eq) :
    {resume(xs,_,outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v)),m,limit) == D.finish(L.array(),xs,ys,a,b,_) : S.Value}
  terminal(xs,ys,a,t,b,p,d,h,u,v,m,j,limit)

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat,+p: Nat,+d: Nat,+h: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,ys) == D.result(L.array(),xs,ys,a,t,b) : S.Value}:
  +limit : Nat = 1n+S.rows(ys)
  +ls = outer(T.inputs(xs,ys,a,t,b,p,d,h,u,v))
  %Equal.sym(S.Value,W.walk(T.code(),T.inputs(xs,ys,a,t,b,p,d,h,u,v),m,ys),
     resume(xs,D.endpoint(ys,t),ls,m,limit),apply_walk(xs,ys,a,t,b,p,d,h,u,v,m)) :
    {_ == D.result(L.array(),xs,ys,a,t,b) : S.Value}
  continue_at(xs,ys,a,t,b,p,d,h,u,v,m,D.endpoint(ys,t),limit,U.end(limit,ys,1n,False{},D.gate(),t))
