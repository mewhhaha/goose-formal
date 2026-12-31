import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./DiagnosticSites.bend as N
import ./DiagnosticBridge.bend as B
import ./DiagnosticPositive.bend as Y
import ./DiagnosticNamespaceLink.bend as M
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as E
import ./DiagnosticPending.bend as P
import ./SelectedFlow.bend as F
import ./Target.bend as T

# Use the interpreter that saves and restores channels. The two full
# exits use the scratch allowance calculated from the original code.
def exec(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.dispatch(~W.text_step,~W.text_loop,~W.text_call,code,f,m,10n,10n,96n)

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  F.path(exec(code,f,m))

# The initial negative check exits the outer block. When the check
# succeeds, local 5 gets the parameter token or the function token.
def guard() -> W.Code:
  J.emit(J.prefix(T.signature_sign()),T.signature_skip())

def select() -> W.Code:
  J.emit(J.prefix(T.signature_select()),T.signature_take())

def position() -> W.Code:
  W.Block{select(),T.signature_default()}

def send(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.signature_send()),tail)

def decide(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.signature_jump()),send(tail))

def check(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.signature_kind()),decide(tail))

def body(tail: W.Code,other: W.Code) -> W.Code:
  W.Block{guard(),W.Block{position(),W.Block{check(tail),other}}}

def code(tail: W.Code,other: W.Code,close: W.Code) -> W.Code:
  inner = J.emit(J.prefix(T.signature_channel()),body(tail,other))
  J.emit(J.prefix(T.signature_frame()),W.Block{inner,close})

def prefix() -> W.Code:
  code(W.End{},W.End{},W.End{})

type Tokens is Data:
  Given{function: Nat,parameter: Nat,what: W.Slot}

def function(a: Tokens) -> Nat:
  match a:
    case Given{f,_,_}: f

def parameter(a: Tokens) -> Nat:
  match a:
    case Given{_,k,_}: k

def what(a: Tokens) -> W.Slot:
  match a:
    case Given{_,_,u}: u

def choose(+a: Tokens,fallback: Bool) -> Nat:
  Bool.pick(Nat,fallback,function(a),parameter(a))

def token(+a: Tokens) -> Nat:
  choose(a,H.negative(parameter(a)))

def context(c: N.Context,t: H.Table) -> N.Context:
  M.message(P.context(c,t),T.signature_text())

def program(c: N.Context,t: H.Table) -> W.Slot:
  B.program(Y.caller(context(c,t)))

def inputs(c: N.Context,t: H.Table,+a: Tokens,i: Nat,q: Nat) -> W.Locals:
  zero : W.Locals = W.ImageAt{70n,13n,4n,q,T.signature_text(),W.BaseLocals{}}
  W.SetAt{4n,W.Long{parameter(a)},W.SetAt{3n,what(a),W.SetAt{2n,W.Long{i},
    W.SetAt{1n,W.Long{function(a)},W.SetAt{0n,program(c,t),zero}}}}}

def before(st: W.State) -> W.State:
  W.work_state(W.ListBefore{},Nil{},0n,W.Unknown{},st)

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},before(W.Plain{W.Saved{}})}

def state() -> W.State:
  before(W.Copying{W.Saved{},96n,W.Unknown{}})

def live(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

def framed(ls: W.Locals) -> W.Locals:
  W.SetAt{23n,W.Frame{72n},W.SetAt{22n,W.Frame{48n},W.SetAt{21n,W.Frame{24n},
    W.SetAt{20n,W.Frame{0n},W.SetAt{19n,W.Listed{W.ListChannels{}},W.SetAt{19n,W.Frame{96n},
      W.SetAt{18n,W.Frame{0n},ls}}}}}}}

def ready(ls: W.Locals) -> W.Locals:
  W.SetAt{24n,W.Listed{W.ListChannels{}},framed(ls)}

def picked(ls: W.Locals,k: Nat) -> W.Locals:
  W.SetAt{5n,W.Long{k},ls}

def held(+t: H.Table,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,P.types(t),W.SetAt{25n,H.header(t,P.types(t)),ls}}

def stack(c: N.Context,t: H.Table,a: Tokens,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,39n,T.signature_text()},W.Push{W.Long{token(a)},W.Push{program(c,t),W.EmptyStack{}}}}

def final(+c: N.Context,+t: H.Table,+a: Tokens,i: Nat,q: Nat) -> W.Locals:
  held(t,picked(ready(inputs(c,t,a,i,q)),token(a)))

# The guard, token choice and type check each end a block. Keep
# only the selected branch when the interpreter enters the next one.
def ended(f: W.Flow, m: Nat) -> {exec(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def divided(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat) ->
  {exec(code,W.Fork{b,yes,no},m) == W.Fork{b,exec(code,yes,m),exec(code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      +both : W.Flow = W.Fork{b,exec(W.End{},yes,m),exec(W.End{},no,m)}
      %ended(yes,m) : {W.Fork{b,_,no} == both : W.Flow}
      %ended(no,m) : {W.Fork{b,exec(W.End{},yes,m),_} == both : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(exec(code,f,m)) == F.path(exec(code,F.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,exec(code,branch,m),W.Fork{True{},exec(code,yes,m),exec(code,no,m)},
        divided(code,True{},yes,no,m)) : {F.path(_) == F.path(exec(code,F.path(yes),m)) : W.Flow}
      through(code,yes,m)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,exec(code,branch,m),W.Fork{False{},exec(code,yes,m),exec(code,no,m)},
        divided(code,False{},yes,no,m)) : {F.path(_) == F.path(exec(code,F.path(no),m)) : W.Flow}
      through(code,no,m)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def after(+code: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, ok: {F.path(f) == g : W.Flow}) ->
  {F.path(exec(code,f,m)) == F.path(exec(code,g,m)) : W.Flow}:
  %ok : {F.path(exec(code,f,m)) == F.path(exec(code,_,m)) : W.Flow}
  through(code,f,m)

def step(code: W.Code,ls: W.Locals,m: Nat) -> W.Flow:
  F.path(W.leave(exec(code,live(ls),m)))

def sequence(+code: W.Code,+tail: W.Code,+ls: W.Locals,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {step(code,ls,m) == g : W.Flow},b: {run(tail,g,m) == out : W.Flow}) ->
  {run(W.Block{code,tail},live(ls),m) == out : W.Flow}:
  +first = W.leave(exec(code,live(ls),m))
  Equal.trans(W.Flow,run(tail,first,m),run(tail,g,m),out,after(tail,first,m,g,a),b)

def skip(ls: W.Locals) -> W.Flow:
  W.Jump{0n,ready(ls),state()}

def gate(+ls: W.Locals,b: Bool) -> W.Flow:
  Bool.pick(W.Flow,b,live(ready(ls)),skip(ls))

def signed(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat) ->
  {step(guard(),ready(inputs(c,t,a,i,q)),m) ==
   gate(inputs(c,t,a,i,q),H.present(i)) : W.Flow}:
  {==}

def choices(+ls: W.Locals,+a: Tokens,b: Bool) -> W.Flow:
  Bool.pick(W.Flow,b,live(picked(ready(ls),function(a))),live(picked(ready(ls),parameter(a))))

def selected(+ls: W.Locals,+a: Tokens,+b: Bool) ->
  {choices(ls,a,b) == live(picked(ready(ls),choose(a,b))) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def positioned(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat) ->
  {step(position(),ready(inputs(c,t,a,i,q)),m) ==
   live(picked(ready(inputs(c,t,a,i,q)),token(a))) : W.Flow}:
  selected(inputs(c,t,a,i,q),a,H.negative(parameter(a)))

def out(+c: N.Context,+t: H.Table,+a: Tokens,i: Nat,+q: Nat) -> W.Flow:
  W.Run{final(c,t,a,i,q),stack(c,t,a,q),state()}

def result(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,k: Bool,tail: W.Code,m: Nat) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(k),live(final(c,t,a,i,q)),F.path(W.leave(exec(tail,out(c,t,a,i,q),m))))

def inspected(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,+tail: W.Code) ->
  {step(check(tail),picked(ready(inputs(c,t,a,i,q)),token(a)),m) ==
   H.bounded(H.rows(t),i,result(c,t,a,i,q,Nat.is_eq(P.kind(t,i),1n),tail,m)) : W.Flow}:
  match t:
    case H.Table{h,d,xs}: {==}

def restored(+ls: W.Locals,+m: Nat) ->
  {run(T.signature_close(),live(ready(ls)),m) == start(ready(ls)) : W.Flow}:
  {==}

def outer(+ls: W.Locals,+m: Nat,+tail: W.Code,+other: W.Code,+close: W.Code,+g: W.Flow,+out: W.Flow,
          a: {run(body(tail,other),live(ready(ls)),m) == g : W.Flow},
          clean: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {run(close,W.leave(g),m) == out : W.Flow}) ->
  {run(code(tail,other,close),start(ls),m) == out : W.Flow}:
  +first = exec(body(tail,other),live(ready(ls)),m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),clean)
  Equal.trans(W.Flow,run(close,W.leave(first),m),run(close,W.leave(g),m),out,
    after(close,W.leave(first),m,W.leave(g),ok),b)

def leads(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,+b: Bool,
          eq: {H.present(i) == b : Bool}) ->
  {step(guard(),ready(inputs(c,t,a,i,q)),m) == gate(inputs(c,t,a,i,q),b) : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  %eq : {step(guard(),ready(ls),m) == gate(ls,_) : W.Flow}
  signed(c,t,a,i,q,m)

def early(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,+tail: W.Code,+other: W.Code,
          neg: {H.present(i) == False{} : Bool}) ->
  {run(code(tail,other,T.signature_close()),start(inputs(c,t,a,i,q)),m) ==
   start(ready(inputs(c,t,a,i,q))) : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  first = leads(c,t,a,i,q,m,False{},neg)
  outer(ls,m,tail,other,T.signature_close(),skip(ls),start(ready(ls)),
    sequence(guard(),W.Block{position(),W.Block{check(tail),other}},ready(ls),skip(ls),skip(ls),m,first,{==}),
    {==},restored(ls,m))

def proceed(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,+tail: W.Code,+other: W.Code,
            +g: W.Flow,+out: W.Flow,pos: {H.present(i) == True{} : Bool},
            proof: {step(check(tail),picked(ready(inputs(c,t,a,i,q)),token(a)),m) == g : W.Flow},
            done: {run(other,g,m) == out : W.Flow}) ->
  {run(body(tail,other),live(ready(inputs(c,t,a,i,q))),m) == out : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  +dest = picked(ready(ls),token(a))
  first = leads(c,t,a,i,q,m,True{},pos)
  +next : W.Code = W.Block{check(tail),other}
  sequence(guard(),W.Block{position(),next},ready(ls),live(ready(ls)),out,m,first,
    sequence(position(),next,ready(ls),live(dest),out,m,positioned(c,t,a,i,q,m),
      sequence(check(tail),other,dest,g,out,m,proof,done)))

def sends(+t: H.Table,+i: Nat) -> Type:
  {H.present(i) == True{} : Bool} &
  ({H.inside(H.rows(t),i) == True{} : Bool} & {Nat.is_eq(P.kind(t,i),1n) == True{} : Bool})

def wanted(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,
           valid: {H.inside(H.rows(t),i) == True{} : Bool},
           yes: {Nat.is_eq(P.kind(t,i),1n) == True{} : Bool}) ->
  {step(check(W.End{}),picked(ready(inputs(c,t,a,i,q)),token(a)),m) == out(c,t,a,i,q) : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  +hit = Nat.is_eq(P.kind(t,i),1n)
  +r = result(c,t,a,i,q,hit,W.End{},m)
  +end = out(c,t,a,i,q)
  %Equal.sym(W.Flow,step(check(W.End{}),picked(ready(ls),token(a)),m),H.bounded(H.rows(t),i,r),
    inspected(c,t,a,i,q,m,W.End{})) : {_ == end : W.Flow}
  %Equal.sym(W.Flow,H.bounded(H.rows(t),i,r),r,H.safe(H.rows(t),i,r,valid)) : {_ == end : W.Flow}
  %Equal.sym(Bool,hit,True{},yes) : {result(c,t,a,i,q,_,W.End{},m) == end : W.Flow}
  {==}

def chosen(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,go: sends(t,i)) ->
  {run(prefix(),start(inputs(c,t,a,i,q)),m) == out(c,t,a,i,q) : W.Flow}:
  (pos,pair) = go
  (valid,yes) = pair
  +ls = inputs(c,t,a,i,q)
  +end = out(c,t,a,i,q)
  outer(ls,m,W.End{},W.End{},W.End{},end,end,
    proceed(c,t,a,i,q,m,W.End{},W.End{},end,end,pos,wanted(c,t,a,i,q,m,valid,yes),{==}),
    {==},{==})

def stopped(+code: W.Code,+m: Nat) -> {run(code,W.Trap{},m) == W.Trap{} : W.Flow}:
  match code:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def denied(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,+tail: W.Code,+other: W.Code,+close: W.Code,
           pos: {H.present(i) == True{} : Bool},bad: {H.inside(H.rows(t),i) == False{} : Bool}) ->
  {run(code(tail,other,close),start(inputs(c,t,a,i,q)),m) == W.Trap{} : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  +dest = picked(ready(ls),token(a))
  +r = result(c,t,a,i,q,Nat.is_eq(P.kind(t,i),1n),tail,m)
  proof = Equal.trans(W.Flow,step(check(tail),dest,m),H.bounded(H.rows(t),i,r),W.Trap{},
    inspected(c,t,a,i,q,m,tail),E.short(H.rows(t),i,r,bad))
  outer(ls,m,tail,other,close,W.Trap{},W.Trap{},
    proceed(c,t,a,i,q,m,tail,other,W.Trap{},W.Trap{},pos,proof,stopped(other,m)),
    {==},stopped(close,m))

# Keep the entire suffix in the two proofs that finish before
# the first diagnostic. Only the operand proof ends at the call.
def invoke() -> W.Code:
  W.Call{T.diagnose(),3n,T.callee134(),T.signature_exit()}

def other() -> W.Code:
  Cut.after(5n,Cut.block(36n,T.signature_code()))

def budget() -> {W.allowance(T.signature_code()) == 96n : Nat}:
  {==}

def split() ->
  {code(invoke(),other(),T.signature_close()) == T.signature_code() : W.Code}:
  {==}

def original(ls: W.Locals,m: Nat,budget: Nat) -> W.Flow:
  F.path(W.dispatch(~W.text_step,~W.text_loop,~W.text_call,T.signature_code(),start(ls),m,10n,10n,budget))

def negative(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,
             neg: {H.present(i) == False{} : Bool}) ->
  {original(inputs(c,t,a,i,q),m,W.allowance(T.signature_code())) == start(ready(inputs(c,t,a,i,q))) : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  %Equal.sym(Nat,W.allowance(T.signature_code()),96n,budget()) :
    {original(ls,m,_) == start(ready(ls)) : W.Flow}
  %split() : {run(_,start(ls),m) == start(ready(ls)) : W.Flow}
  early(c,t,a,i,q,m,invoke(),other(),neg)

def trapped(+c: N.Context,+t: H.Table,+a: Tokens,+i: Nat,+q: Nat,+m: Nat,
            pos: {H.present(i) == True{} : Bool},bad: {H.inside(H.rows(t),i) == False{} : Bool}) ->
  {original(inputs(c,t,a,i,q),m,W.allowance(T.signature_code())) == W.Trap{} : W.Flow}:
  +ls = inputs(c,t,a,i,q)
  %Equal.sym(Nat,W.allowance(T.signature_code()),96n,budget()) :
    {original(ls,m,_) == W.Trap{} : W.Flow}
  %split() : {run(_,start(ls),m) == W.Trap{} : W.Flow}
  denied(c,t,a,i,q,m,invoke(),other(),T.signature_close(),pos,bad)
