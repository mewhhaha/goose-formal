import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DiagnosticFailure.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticBranch.bend as X
import ./DiagnosticRetry.bend as R
import ./Target.bend as T

def before(i: Nat) -> Nat:
  S.difference(64n,i,1n)

def row(b: X.Body,j: Nat) -> Nat:
  S.cell(S.row_at(X.rows(b),j),0n)

def inside(b: X.Body,j: Nat) -> Bool:
  Nat.is_lt(j,S.rows(X.rows(b)))

def outside(b: X.Body,j: Nat) -> Bool:
  Nat.is_ge(j,S.rows(X.rows(b)))

def finished(i: Nat) -> Bool:
  Cmp.is_le(Z.compare(i,0n))

def different(b: X.Body,label: Nat,j: Nat) -> Bool:
  Bool.not(Nat.is_eq(row(b,j),label))

# Each backedge follows a successful unsigned check and a real read
# at the decremented index. The final signed test must exit at zero.
def scan(n: Nat,+b: X.Body,+label: Nat,+i: Nat) -> Type:
  match n:
    case 0n: {i == 0n : Nat}
    case 1n+k:
      {finished(i) == False{} : Bool} & {outside(b,before(i)) == False{} : Bool} &
      {inside(b,before(i)) == True{} : Bool} & {different(b,label,before(i)) == True{} : Bool} &
      scan(k,b,label,before(i))

def table(b: X.Body) -> W.Slot:
  match b:
    case X.At{_,_,d,xs,_,_,_}: W.Rows{d,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}

def fixed(p: W.Slot,b: X.Body,label: Nat,q: Nat,+ls: W.Locals) -> Data:
  +Sigma<R.value(ls,0n,p), _ =>
    +Sigma<R.value(ls,1n,X.record(b)), _ =>
      +Sigma<R.value(ls,2n,W.Long{label}), _ =>
        {W.read_view(ls,82n,1n,5n,44n) == X.text(q) : W.Slot}>>>

def ready(p: W.Slot,b: X.Body,label: Nat,q: Nat,i: Nat,+ls: W.Locals) -> Data:
  +Sigma<fixed(p,b,label,q,ls), _ => R.value(ls,18n,W.Long{i})>

def saved(+b: X.Body,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{19n,table(b),W.SetAt{8n,X.labels(b),W.SetAt{18n,W.Long{j},ls}}}

def trail(n: Nat,+b: X.Body,+i: Nat,ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+k: trail(k,b,before(i),saved(b,before(i),ls))

def moved(+p: W.Slot,+b: X.Body,+label: Nat,+q: Nat,+i: Nat,+ls: W.Locals,ok: fixed(p,b,label,q,ls)) ->
  ready(p,b,label,q,before(i),saved(b,before(i),ls)):
  (ok,{==})

def kept(+n: Nat,+p: W.Slot,+b: X.Body,+label: Nat,+q: Nat,+i: Nat,+ls: W.Locals,ok: fixed(p,b,label,q,ls)) ->
  fixed(p,b,label,q,trail(n,b,i,ls)):
  match n:
    case 0n: ok
    case 1n+k: kept(k,p,b,label,q,before(i),saved(b,before(i),ls),ok)

def tested(+i: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,18n,W.Long{i})) ->
  {A.run(T.branch_test(),X.live(ls),m) ==
   Bool.pick(W.Flow,finished(i),W.Jump{1n,ls,X.state()},X.live(ls)) : W.Flow}:
  %R.back(ls,18n,W.Long{i},v) :
    {A.run(C.after(1n,T.branch_test()),W.push(_,ls,W.EmptyStack{},X.state()),m) ==
     Bool.pick(W.Flow,finished(i),W.Jump{1n,ls,X.state()},X.live(ls)) : W.Flow}
  {==}

def step(+i: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,18n,W.Long{i})) ->
  {A.run(T.branch_decrement(),X.live(ls),m) == X.live(W.SetAt{18n,W.Long{before(i)},ls}) : W.Flow}:
  %R.back(ls,18n,W.Long{i},v) :
    {A.run(C.after(1n,T.branch_decrement()),W.push(_,ls,W.EmptyStack{},X.state()),m) ==
     X.live(W.SetAt{18n,W.Long{before(i)},ls}) : W.Flow}
  {==}

def seen(+b: X.Body,+j: Nat,ls: W.Locals) -> W.Flow:
  W.Run{saved(b,j,ls),W.Push{W.Long{row(b,j)},W.EmptyStack{}},X.state()}

def fetched(+b: X.Body,+j: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,1n,X.record(b))) ->
  {A.run(T.branch_fetch(),X.live(W.SetAt{18n,W.Long{j},ls}),m) ==
   Bool.pick(W.Flow,outside(b,j),W.Trap{},Bool.pick(W.Flow,inside(b,j),seen(b,j,ls),W.Trap{})) : W.Flow}:
  match b:
    case X.At{a,h,p,xs,f,i,r}:
      +b : X.Body = X.At{a,h,p,xs,f,i,r}
      %R.back(ls,1n,X.record(b),v) :
        {A.run(C.after(1n,T.branch_fetch()),W.push(_,W.SetAt{18n,W.Long{j},ls},W.EmptyStack{},X.state()),m) ==
         Bool.pick(W.Flow,outside(b,j),W.Trap{},Bool.pick(W.Flow,inside(b,j),seen(b,j,ls),W.Trap{})) : W.Flow}
      {==}

def checked(+b: X.Body,+j: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,1n,X.record(b)),
            no: {outside(b,j) == False{} : Bool},yes: {inside(b,j) == True{} : Bool}) ->
  {A.run(T.branch_fetch(),X.live(W.SetAt{18n,W.Long{j},ls}),m) == seen(b,j,ls) : W.Flow}:
  +start = X.live(W.SetAt{18n,W.Long{j},ls})
  %yes : {A.run(T.branch_fetch(),start,m) == Bool.pick(W.Flow,_,seen(b,j,ls),W.Trap{}) : W.Flow}
  %no : {A.run(T.branch_fetch(),start,m) ==
          Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,inside(b,j),seen(b,j,ls),W.Trap{})) : W.Flow}
  fetched(b,j,ls,m,v)

def compared(+b: X.Body,+label: Nat,+j: Nat,+ls: W.Locals,+m: Nat,v: R.value(ls,2n,W.Long{label})) ->
  {A.run(T.branch_compare(),seen(b,j,ls),m) ==
   Bool.pick(W.Flow,different(b,label,j),W.Jump{0n,saved(b,j,ls),X.state()},X.live(saved(b,j,ls))) : W.Flow}:
  +next = saved(b,j,ls)
  %R.back(ls,2n,W.Long{label},v) :
    {A.run(C.after(1n,T.branch_compare()),W.push(_,next,W.Push{W.Long{row(b,j)},W.EmptyStack{}},X.state()),m) ==
     Bool.pick(W.Flow,different(b,label,j),W.Jump{0n,next,X.state()},X.live(next)) : W.Flow}
  {==}

def choose() -> W.Code:
  J.emit(J.prefix(T.branch_fetch()),J.emit(J.prefix(T.branch_compare()),T.branch_hit()))

def body(n: Nat) -> W.Code:
  J.emit(J.prefix(T.branch_decrement()),W.Block{choose(),W.Loop{W.End{},W.unroll(n,T.branch_turn())}})

def edge(+n: Nat) ->
  {J.emit(J.prefix(T.branch_test()),body(n)) == W.unroll(1n+n,T.branch_turn()) : W.Code}:
  {==}

def missed(+b: X.Body,+label: Nat,+j: Nat,+ls: W.Locals,+m: Nat,
           v: R.value(ls,1n,X.record(b)),t: R.value(ls,2n,W.Long{label}),
           no: {outside(b,j) == False{} : Bool},yes: {inside(b,j) == True{} : Bool},
           miss: {different(b,label,j) == True{} : Bool}) ->
  {A.run(choose(),X.live(W.SetAt{18n,W.Long{j},ls}),m) == W.Jump{0n,saved(b,j,ls),X.state()} : W.Flow}:
  +next = saved(b,j,ls)
  +out : W.Flow = W.Jump{0n,next,X.state()}
  +seen = seen(b,j,ls)
  E.sequence(J.prefix(T.branch_fetch()),J.emit(J.prefix(T.branch_compare()),T.branch_hit()),
    X.live(W.SetAt{18n,W.Long{j},ls}),seen,out,m,checked(b,j,ls,m,v,no,yes),
    E.sequence(J.prefix(T.branch_compare()),T.branch_hit(),seen,out,out,m,
      %miss : {A.run(T.branch_compare(),seen,m) == Bool.pick(W.Flow,_,out,X.live(next)) : W.Flow}
      compared(b,label,j,ls,m,t),{==}))

def walk(+n: Nat,+p: W.Slot,+b: X.Body,+label: Nat,+q: Nat,+i: Nat,+ls: W.Locals,+m: Nat,
         +stable: ready(p,b,label,q,i,ls),ok: scan(n,b,label,i)) ->
  {A.run(W.unroll(1n+n,T.branch_turn()),X.live(ls),m) == W.Jump{1n,trail(n,b,i,ls),X.state()} : W.Flow}:
  match n:
    case 0n:
      (_,pos) = stable
      +s = X.state()
      +hit : W.Flow = W.Jump{1n,ls,s}
      %edge(0n) : {A.run(_,X.live(ls),m) == W.Jump{1n,trail(0n,b,i,ls),s} : W.Flow}
      E.sequence(J.prefix(T.branch_test()),body(0n),X.live(ls),hit,hit,m,
        %ok : {A.run(T.branch_test(),X.live(ls),m) == Bool.pick(W.Flow,finished(_),hit,X.live(ls)) : W.Flow}
        tested(i,ls,m,pos),{==})
    case 1n+k:
      ((ptr,+field,+value,view),+pos) = stable
      (more,no,yes,miss,rest) = ok
      +s = X.state()
      +hit : W.Flow = W.Jump{1n,ls,s}
      %edge(1n+k) : {A.run(_,X.live(ls),m) == W.Jump{1n,trail(1n+k,b,i,ls),s} : W.Flow}
      +j = before(i)
      +next = saved(b,j,ls)
      +out : W.Flow = W.Jump{1n,trail(k,b,j,next),s}
      +resume : W.Code = W.Loop{W.End{},W.unroll(1n+k,T.branch_turn())}
      E.sequence(J.prefix(T.branch_test()),body(1n+k),X.live(ls),X.live(ls),out,m,
        %more : {A.run(T.branch_test(),X.live(ls),m) == Bool.pick(W.Flow,_,hit,X.live(ls)) : W.Flow}
        tested(i,ls,m,pos),
        E.sequence(J.prefix(T.branch_decrement()),W.Block{choose(),resume},X.live(ls),X.live(W.SetAt{18n,W.Long{j},ls}),out,m,
          step(i,ls,m,pos),
          E.block(choose(),resume,W.SetAt{18n,W.Long{j},ls},s,W.Jump{0n,next,s},out,m,
            missed(b,label,j,ls,m,field,value,no,yes,miss),{==},
            walk(k,p,b,label,q,j,next,m,moved(p,b,label,q,i,ls,(ptr,field,value,view)),rest))))

# At the reporting block, the first two argument locals and the
# literal image are identical to the ones before the reverse scan.
def copied(+addr: Nat,+fields: W.Slot,+b: X.Body,+label: Nat,+q: Nat,+ls: W.Locals,+m: Nat,
           live: fixed(W.Record{addr,0n,fields},b,label,q,ls)) ->
  {A.run(T.branch_failure(),X.live(ls),m) == X.live(X.arguments(W.Record{addr,0n,fields},b,q,ls)) : W.Flow}:
  match b:
    case X.At{a,h,d,xs,f,i,r}:
      (ptr,+field,_,view) = live
      +b : X.Body = X.At{a,h,d,xs,f,i,r}
      +s = X.state()
      +p : W.Slot = W.Record{addr,0n,fields}
      +first : W.Locals = W.SetAt{5n,p,ls}
      +second : W.Locals = W.SetAt{6n,X.record(b),first}
      +out = X.live(X.arguments(p,b,q,ls))
      %R.back(ls,0n,p,ptr) :
        {A.run(C.after(1n,T.branch_failure()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,1n,X.record(b),field) :
        {A.run(C.after(3n,T.branch_failure()),W.push(_,first,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,1n,X.record(b),field) :
        {A.run(C.after(5n,T.branch_failure()),W.push(_,second,W.EmptyStack{},s),m) == out : W.Flow}
      %Equal.sym(W.Slot,W.read_view(ls,82n,1n,5n,44n),X.text(q),view) :
        {A.run(C.after(16n,T.branch_failure()),W.Run{W.SetAt{18n,W.Long{i},W.SetAt{6n,X.record(X.At{a,h,d,xs,f,i,r}),first}},
          W.Push{_,W.EmptyStack{}},s},m) == out : W.Flow}
      {==}

def out(+p: W.Slot,+b: X.Body,+q: Nat,ls: W.Locals) -> W.Flow:
  W.Run{X.arguments(p,b,q,ls),X.operands(p,b,q),X.state()}

def forwarded(+addr: Nat,+fields: W.Slot,+b: X.Body,+label: Nat,+q: Nat,+ls: W.Locals,+m: Nat,
              live: fixed(W.Record{addr,0n,fields},b,label,q,ls)) ->
  {A.run(X.failure(W.End{}),X.live(ls),m) == out(W.Record{addr,0n,fields},b,q,ls) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +next = X.arguments(p,b,q,ls)
  +end = out(p,b,q,ls)
  E.sequence(J.prefix(T.branch_failure()),W.Block{X.report(W.End{}),W.End{}},X.live(ls),X.live(next),end,m,
    copied(addr,fields,b,label,q,ls,m,live),
    E.block(X.report(W.End{}),W.End{},next,X.state(),end,end,m,
      E.block(T.branch_parallel(),T.branch_send(),next,X.state(),W.Jump{0n,next,X.state()},end,m,
        X.serial(p,b,q,ls,m),{==},X.sent(addr,fields,b,q,ls,m)),{==},{==}))

def after(n: Nat,p: W.Slot,+b: X.Body,label: Nat,+test: Bool,q: Nat) -> W.Locals:
  trail(n,b,S.rows(X.rows(b)),X.ready(b,test,X.inputs(p,b,label,test,q)))

def delivered(+n: Nat,+addr: Nat,+fields: W.Slot,+b: X.Body,+label: Nat,+test: Bool,+q: Nat,+m: Nat,
              ok: scan(n,b,label,S.rows(X.rows(b)))) ->
  {A.run(X.code(X.turns(n),W.End{},W.End{}),A.begin(X.inputs(W.Record{addr,0n,fields},b,label,test,q)),m) ==
   out(W.Record{addr,0n,fields},b,q,after(n,W.Record{addr,0n,fields},b,label,test,q)) : W.Flow}:
  +p : W.Slot = W.Record{addr,0n,fields}
  +ls = X.inputs(p,b,label,test,q)
  +start = X.ready(b,test,ls)
  +limit = S.rows(X.rows(b))
  +last = trail(n,b,limit,start)
  +end = out(p,b,q,last)
  +scan = X.walk(X.turns(n),W.End{})
  +body = J.emit(J.prefix(T.branch_init()),scan)
  +s = X.state()
  +jump : W.Flow = W.Jump{1n,last,s}
  +left : W.Flow = W.Jump{0n,last,s}
  +same : fixed(p,b,label,q,start) = ({==},{==},{==},{==})
  +steps : W.Code = W.unroll(1n+n,T.branch_turn())
  E.sequence(J.prefix(T.branch_frame()),W.Block{body,W.End{}},A.begin(ls),X.live(X.framed(ls)),end,m,
    X.frame(ls,m),
    E.block(body,W.End{},X.framed(ls),s,end,end,m,
      E.sequence(J.prefix(T.branch_init()),scan,X.live(X.framed(ls)),X.live(start),end,m,
        X.initialized(p,b,label,test,q,m),
        E.block(X.turns(n),X.failure(W.End{}),start,s,left,end,m,
          E.block(steps,W.End{},start,s,jump,left,m,
            walk(n,p,b,label,q,limit,start,m,(same,{==}),ok),{==},{==}),{==},
          forwarded(addr,fields,b,label,q,last,m,kept(n,p,b,label,q,limit,start,same)))),{==},{==}))
