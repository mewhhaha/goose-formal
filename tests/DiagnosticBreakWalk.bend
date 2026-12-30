import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticAvailable.bend as H
import ./DiagnosticRetry.bend as R
import ./DiagnosticBreak.bend as X
import ./DiagnosticBreakStep.bend as Y
import ./DiagnosticBreakGuard.bend as G
import ./Target.bend as T

type Route is Data:
  Scanned{}
  Skipped{why: G.Skip,next: Route}

def trips(route: Route) -> Nat:
  match route:
    case Scanned{}: 0n
    case Skipped{_,tail}: 1n+trips(tail)

def valid(+b: X.Body,+j: Nat) -> Type:
  {Nat.is_ge(j,S.rows(X.rows(b))) == False{} : Bool} & {Nat.is_lt(j,S.rows(X.rows(b))) == True{} : Bool}

# Require a positive signed cursor, both table bounds and the guard
# selecting the actual continue edge at every visit. The next visit
# uses the decremented index. The last signed test exits at zero.
def scan(route: Route,+ns: H.Nodes,+i: Nat,+b: X.Body,+test: Bool,+k: Nat) -> Type:
  match route:
    case Scanned{}: {k == 0n : Nat}
    case Skipped{h,tail}:
      {Y.finished(k) == False{} : Bool} & valid(b,Y.before(k)) &
      G.reason(h,ns,i,b,Y.before(k),test) & scan(tail,ns,i,b,test,Y.before(k))

def fixed(p: W.Slot,+b: X.Body,ns: H.Nodes,+i: Nat,test: Bool,q: Nat,+ls: W.Locals) -> Data:
  +Sigma<R.value(ls,0n,p), _ =>
    +Sigma<R.value(ls,2n,X.record(b)), _ =>
      +Sigma<R.value(ls,3n,W.Long{i}), _ =>
        +Sigma<G.fields(ns,i,test,ls), _ =>
          {W.read_view(ls,70n,16n,5n,45n) == X.text(q) : W.Slot}>>>>

def ready(p: W.Slot,b: X.Body,ns: H.Nodes,i: Nat,test: Bool,q: Nat,k: Nat,+ls: W.Locals) -> Data:
  +Sigma<fixed(p,b,ns,i,test,q,ls), _ => R.value(ls,19n,W.Long{k})>

def trail(route: Route,+b: X.Body,+k: Nat,ls: W.Locals) -> W.Locals:
  match route:
    case Scanned{}: ls
    case Skipped{_,tail}: trail(tail,b,Y.before(k),Y.saved(b,Y.before(k),ls))

def last(route: Route,+b: X.Body,+k: Nat,data: W.Slot) -> W.Slot:
  match route:
    case Scanned{}: data
    case Skipped{_,tail}: last(tail,b,Y.before(k),Y.snapshot(b,Y.before(k)))

def kept(+route: Route,+p: W.Slot,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+q: Nat,+k: Nat,+ls: W.Locals,
         ok: fixed(p,b,ns,i,test,q,ls)) ->
  fixed(p,b,ns,i,test,q,trail(route,b,k,ls)):
  match route:
    case Scanned{}: ok
    case Skipped{_,tail}: kept(tail,p,b,ns,i,test,q,Y.before(k),Y.saved(b,Y.before(k),ls),ok)

def fetch() -> W.Code:
  J.emit(J.prefix(T.break_take()),J.emit(J.prefix(T.break_copy()),G.choose()))

def body() -> W.Code:
  J.emit(J.prefix(T.break_decrement()),J.emit(J.prefix(T.break_frame_at()),fetch()))

def parts() -> {J.emit(J.prefix(T.break_test()),body()) == T.break_turn() : W.Code}:
  {==}

def checked(+b: X.Body,+j: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,2n,X.record(b)),ok: valid(b,j)) ->
  {X.run(T.break_take(),X.live(Y.first(j,ls),data),m) == X.live(Y.saved(b,j,ls),data) : W.Flow}:
  (no,yes) = ok
  +start = X.live(Y.first(j,ls),data)
  +out = X.live(Y.saved(b,j,ls),data)
  %yes : {X.run(T.break_take(),start,m) == Bool.pick(W.Flow,_,out,W.Trap{}) : W.Flow}
  %no : {X.run(T.break_take(),start,m) ==
         Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(j,S.rows(X.rows(b))),out,W.Trap{})) : W.Flow}
  Y.taken(b,j,ls,data,m,v)

def read(+h: G.Skip,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+j: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,
         field: R.value(ls,2n,X.record(b)),fields: G.fields(ns,i,test,ls),ok: valid(b,j),
         skip: G.reason(h,ns,i,b,j,test)) ->
  {X.run(fetch(),X.live(Y.first(j,ls),data),m) == W.Jump{0n,Y.saved(b,j,ls),X.state(Y.snapshot(b,j))} : W.Flow}:
  +after = Y.saved(b,j,ls)
  +image = Y.snapshot(b,j)
  +out : W.Flow = W.Jump{0n,after,X.state(image)}
  X.sequence(J.prefix(T.break_take()),J.emit(J.prefix(T.break_copy()),G.choose()),
    X.live(Y.first(j,ls),data),X.live(after,data),out,m,checked(b,j,ls,data,m,field,ok),
    X.sequence(J.prefix(T.break_copy()),G.choose(),X.live(after,data),X.live(after,image),out,m,
      Y.copied(b,j,ls,data,m),G.skipped(h,ns,i,b,j,test,after,m,fields,skip)))

def turn(+h: G.Skip,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+k: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,
         field: R.value(ls,2n,X.record(b)),fields: G.fields(ns,i,test,ls),+pos: R.value(ls,19n,W.Long{k}),
         more: {Y.finished(k) == False{} : Bool},ok: valid(b,Y.before(k)),skip: G.reason(h,ns,i,b,Y.before(k),test)) ->
  {X.run(T.break_turn(),X.live(ls,data),m) == W.Jump{0n,Y.saved(b,Y.before(k),ls),X.state(Y.snapshot(b,Y.before(k)))} : W.Flow}:
  (+frame,mode,node,alias) = fields
  +j = Y.before(k)
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{0n,Y.saved(b,j,ls),X.state(Y.snapshot(b,j))}
  +mid = X.live(W.SetAt{19n,W.Long{j},ls},data)
  %parts() : {X.run(_,start,m) == out : W.Flow}
  X.sequence(J.prefix(T.break_test()),body(),start,start,out,m,
    %more : {X.run(T.break_test(),start,m) == Bool.pick(W.Flow,_,W.Jump{1n,ls,X.state(data)},start) : W.Flow}
    Y.tested(k,ls,data,m,pos),
    X.sequence(J.prefix(T.break_decrement()),J.emit(J.prefix(T.break_frame_at()),fetch()),start,mid,out,m,
      Y.step(k,ls,data,m,pos),
      X.sequence(J.prefix(T.break_frame_at()),fetch(),mid,X.live(Y.first(j,ls),data),out,m,
        Y.destination(j,ls,data,m,frame),read(h,b,ns,i,test,j,ls,data,m,field,(frame,mode,node,alias),ok,skip))))

def stop(+k: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,pos: R.value(ls,19n,W.Long{k}),zero: {k == 0n : Nat}) ->
  {X.run(T.break_turn(),X.live(ls,data),m) == W.Jump{1n,ls,X.state(data)} : W.Flow}:
  +start = X.live(ls,data)
  +out : W.Flow = W.Jump{1n,ls,X.state(data)}
  %parts() : {X.run(_,start,m) == out : W.Flow}
  X.sequence(J.prefix(T.break_test()),body(),start,out,out,m,
    %zero : {X.run(T.break_test(),start,m) == Bool.pick(W.Flow,Y.finished(_),out,start) : W.Flow}
    Y.tested(k,ls,data,m,pos),{==})

def walk(+route: Route,+p: W.Slot,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+q: Nat,
         +k: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,
         stable: ready(p,b,ns,i,test,q,k,ls),ok: scan(route,ns,i,b,test,k)) ->
  {X.run(X.turns(trips(route)),X.live(ls,data),m) ==
   W.Jump{0n,trail(route,b,k,ls),X.state(last(route,b,k,data))} : W.Flow}:
  match route:
    case Scanned{}:
      (_,pos) = stable
      +s = X.state(data)
      X.block(T.break_turn(),W.Loop{W.End{},W.restarts(0n,T.break_turn())},ls,s,
        W.Jump{1n,ls,s},W.Jump{0n,ls,s},m,stop(k,ls,data,m,pos,ok),{==},{==})
    case Skipped{h,tail}:
      ((ptr,+field,index,+fields,view),pos) = stable
      (more,bounds,skip,rest) = ok
      +j = Y.before(k)
      +next = Y.saved(b,j,ls)
      +image = Y.snapshot(b,j)
      +out : W.Flow = W.Jump{0n,trail(tail,b,j,next),X.state(last(tail,b,j,image))}
      X.block(T.break_turn(),W.Loop{W.End{},X.turns(trips(tail))},ls,X.state(data),W.Jump{0n,next,X.state(image)},out,m,
        turn(h,b,ns,i,test,k,ls,data,m,field,fields,pos,more,bounds,skip),{==},
        walk(tail,p,b,ns,i,test,q,j,next,image,m,((ptr,field,index,fields,view),{==}),rest))

# After the final exit test, the call uses the original node number
# and program pointer. None of the copied exit rows are arguments.
def copied(+c: N.Context,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+q: Nat,
           +ls: W.Locals,+data: W.Slot,+m: Nat,stable: fixed(A.program(c,ns),b,ns,i,test,q,ls)) ->
  {X.run(T.break_failure(),X.live(ls,data),m) == X.live(X.arguments(A.program(c,ns),b,i,q,ls),data) : W.Flow}:
  match b:
    case X.At{a,h,d,xs,f,r}:
      (ptr,field,index,_,view) = stable
      +p = A.program(c,ns)
      +b : X.Body = X.At{a,h,d,xs,f,r}
      +s = X.state(data)
      +out = X.live(X.arguments(p,b,i,q,ls),data)
      +first : W.Locals = W.SetAt{6n,p,ls}
      +second : W.Locals = W.SetAt{7n,X.record(b),first}
      %R.back(ls,0n,p,ptr) :
        {X.run(C.after(1n,T.break_failure()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,2n,X.record(b),field) :
        {X.run(C.after(3n,T.break_failure()),W.push(_,first,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,3n,W.Long{i},index) :
        {X.run(C.after(5n,T.break_failure()),W.push(_,second,W.EmptyStack{},s),m) == out : W.Flow}
      %Equal.sym(W.Slot,W.read_view(ls,70n,16n,5n,45n),X.text(q),view) :
        {X.run(C.after(7n,T.break_failure()),W.Run{W.SetAt{19n,W.Long{i},second},W.Push{_,W.EmptyStack{}},s},m) == out : W.Flow}
      {==}

def out(+p: W.Slot,b: X.Body,+i: Nat,+q: Nat,ls: W.Locals,data: W.Slot) -> W.Flow:
  W.Run{X.arguments(p,b,i,q,ls),X.operands(p,i,q),X.state(data)}

def forwarded(+c: N.Context,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+q: Nat,
              +ls: W.Locals,+data: W.Slot,+m: Nat,stable: fixed(A.program(c,ns),b,ns,i,test,q,ls)) ->
  {X.run(X.failure(W.End{}),X.live(ls,data),m) == out(A.program(c,ns),b,i,q,ls,data) : W.Flow}:
  +p = A.program(c,ns)
  +next = X.arguments(p,b,i,q,ls)
  +end = out(p,b,i,q,ls,data)
  +s = X.state(data)
  +send : W.Code = W.Block{T.break_parallel(),T.break_send()}
  X.sequence(J.prefix(T.break_failure()),W.Block{send,W.End{}},X.live(ls,data),X.live(next,data),end,m,
    copied(c,b,ns,i,test,q,ls,data,m,stable),
    X.block(send,W.End{},next,s,end,end,m,
      X.block(T.break_parallel(),T.break_send(),next,s,W.Jump{0n,next,s},end,m,
        X.serial(p,b,i,q,ls,data,m),{==},X.sent(c,ns,b,i,q,ls,data,m)),{==},{==}))

def after(route: Route,p: W.Slot,u: W.Slot,+b: X.Body,ns: H.Nodes,+i: Nat,+test: Bool,q: Nat) -> W.Locals:
  trail(route,b,S.rows(X.rows(b)),X.ready(b,X.loaded(ns,i,test,X.inputs(p,u,b,i,test,q))))

def image(route: Route,+b: X.Body) -> W.Slot:
  last(route,b,S.rows(X.rows(b)),W.Unknown{})

def delivered(+route: Route,+c: N.Context,+u: W.Slot,+b: X.Body,+ns: H.Nodes,+i: Nat,+test: Bool,+q: Nat,+m: Nat,
              exists: X.valid(ns,i),ok: scan(route,ns,i,b,test,S.rows(X.rows(b)))) ->
  {X.run(X.code(X.turns(trips(route)),W.End{},W.End{}),A.begin(X.inputs(A.program(c,ns),u,b,i,test,q)),m) ==
   out(A.program(c,ns),b,i,q,after(route,A.program(c,ns),u,b,ns,i,test,q),image(route,b)) : W.Flow}:
  +p = A.program(c,ns)
  +ls = X.inputs(p,u,b,i,test,q)
  +read = X.loaded(ns,i,test,ls)
  +start = X.ready(b,read)
  +limit = S.rows(X.rows(b))
  +ls2 = trail(route,b,limit,start)
  +data = image(route,b)
  +end = out(p,b,i,q,ls2,data)
  +turns = X.turns(trips(route))
  +rest = X.rest(turns,W.End{})
  +body = J.emit(J.prefix(T.break_node()),rest)
  +s = X.state(W.Unknown{})
  +jump : W.Flow = W.Jump{0n,ls2,X.state(data)}
  +same : fixed(p,b,ns,i,test,q,start) = ({==},{==},{==},({==},{==},{==},{==}),{==})
  X.sequence(J.prefix(T.break_frame()),W.Block{body,W.End{}},A.begin(ls),X.live(X.framed(ls),W.Unknown{}),end,m,
    X.frame(ls,m),
    X.block(body,W.End{},X.framed(ls),s,end,end,m,
      X.sequence(J.prefix(T.break_node()),rest,X.live(X.framed(ls),W.Unknown{}),X.live(read,W.Unknown{}),end,m,
        X.read(c,ns,u,b,i,test,q,m,exists),
        X.sequence(J.prefix(T.break_init()),W.Block{turns,X.failure(W.End{})},X.live(read,W.Unknown{}),X.live(start,W.Unknown{}),end,m,
          X.prepared(ns,u,b,i,test,q,p,m),
          X.block(turns,X.failure(W.End{}),start,s,jump,end,m,
            walk(route,p,b,ns,i,test,q,limit,start,W.Unknown{},m,(same,{==}),ok),{==},
            forwarded(c,b,ns,i,test,q,ls2,data,m,kept(route,p,b,ns,i,test,q,limit,start,same))))),{==},{==}))
