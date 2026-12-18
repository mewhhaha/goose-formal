import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Backedge.bend as B
import ./Target.bend as T
import ./Bits.bend as Bit
import ./Names.bend as N
import ./ChildFrame.bend as Frame
import ./NameExecution.bend as Names

def ops() -> W.Code:
  B.body(T.code())

def program(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat) -> W.Slot:
  W.get(T.inputs(data,xs,ys,0n,False{},0n,p,0n,a,h,b,g,d,f),0n)

def columns() -> W.Slot:
  W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},
    W.Column{24n,4n,W.Dword{},W.Column{32n,6n,W.Dword{},W.Column{56n,12n,W.Dword{},W.Unknown{}}}}}}}

def rows(ys: List<&2,List<&2,Nat>>, d: Nat) -> W.Slot:
  W.Rows{d,64n,columns(),ys}

def slot(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{_,head,_}}}}: head
    case _: W.Unknown{}

def payload(p: W.Slot) -> W.Slot:
  match p:
    case W.Header{_,data}: data
    case _: W.Unknown{}

# Locals 6 and 7 restore the frame and stack pointers. Local 8
# holds the scratch address and local 9 carries the signed cursor.
def ready(r: W.Slot, token: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Frame{0n},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.Frame{0n},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.Long{token},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,r,W.SetAt{9n,W.Full32{i},ls}}}}}}}}}}

def step(+n: Nat, ls: W.Locals, field: W.Slot, +m: Nat) -> W.Flow:
  +body = ops()
  init : W.State = W.Copying{W.Saved{},64n,field}
  W.copy_rounds(n,body,W.copy_step(n,body,ls,init,m),m)

def run(ops: W.Code, x: W.Flow, m: Nat, +limit: Nat) -> W.Flow:
  W.machine(~W.copy_loop,ops,x,m,limit,limit,64n)

def ended(x: W.Flow, m: Nat, limit: Nat) ->
  {run(W.End{},x,m,limit) == x : W.Flow}:
  match x:
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Trap{}: {==}

def done(+limit: Nat, x: W.Flow, +m: Nat) -> S.Value:
  miss : W.Code = W.Step{W.Boundary64{True{},0n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
  after = run(miss,W.leave(x),m,limit)
  exit : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{6n},W.Step{W.WriteFrame{},W.Step{W.Get{3n},W.End{}}}}}}
  W.observe(run(exit,W.leave(after),m,limit))

def cycle(limit: Nat, n: Nat, r: W.Slot, token: Nat, i: Nat, ls: W.Locals, field: W.Slot, +m: Nat) -> S.Value:
  done(limit,step(n,ready(r,token,i,ls),field,m),m)

def entry(+r: W.Slot, c: Nat, +root: Nat, aliases: Bool, token: Nat) -> W.Locals:
  cursor : W.Slot = W.Record{c,0n,W.Cell{54n,W.Long{root},W.Cell{62n,W.Flag{aliases},W.Unknown{}}}}
  args : W.Locals = W.SetAt{2n,W.Long{token},W.SetAt{1n,cursor,W.SetAt{0n,r,W.BaseLocals{}}}}
  frame : W.Locals = W.SetAt{7n,W.Frame{64n},W.SetAt{6n,W.Frame{0n},args}}
  ls : W.Locals = W.SetAt{8n,W.Frame{0n},W.SetAt{7n,W.Saved{},frame}}
  W.SetAt{5n,W.Long{root},W.SetAt{4n,payload(slot(r)),W.SetAt{9n,slot(r),ls}}}

def check(enabled: Bool, sign: Cmp, order: Cmp, out: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(enabled)),L.absent(),
    S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,out),L.absent()))

def load(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat, +p: Nat, +c: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f),m,ys) ==
   check(aliases,Z.compare(root,0n),Nat.cmp(root,S.rows(ys)),
    cycle(1n+S.rows(ys),S.rows(ys),program(data,xs,ys,p,a,h,b,g,d,f),token,D.value(ys,root,4n),
      entry(program(data,xs,ys,p,a,h,b,g,d,f),c,root,aliases,token),W.Unknown{},m)) : S.Value}:
  +r = program(data,xs,ys,p,a,h,b,g,d,f)
  +ls = ready(r,token,D.value(ys,root,4n),entry(r,c,root,aliases,token))
  +limit : Nat = 1n+S.rows(ys)
  %ended(step(S.rows(ys),ls,W.Unknown{},m),m,limit) :
    {W.walk(T.code(),T.inputs(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f),m,ys) ==
     check(aliases,Z.compare(root,0n),Nat.cmp(root,S.rows(ys)),done(limit,_,m)) : S.Value}
    {==}

def last(code: W.Code, part: Bool) -> W.Code:
  match code:
    case W.Step{_,next}: last(next,part)
    case W.Call{_,_,_,next}: last(next,part)
    case W.If64{_,_,next}: last(next,part)
    case W.IfVoid{_,next}: last(next,part)
    case W.Block{body,next}: Bool.pick(W.Code,part,body,next)
    case _: W.End{}

def suffix(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,next}: suffix(next)
    case W.Call{_,3n,_,next}: next
    case W.Call{_,_,_,next}: suffix(next)
    case _: W.End{}

def execute(ops: W.Code, x: W.Flow, m: Nat) -> W.Flow:
  W.dispatch(~W.advance_step,~W.nested,~W.predicate_call,ops,x,m,0n,0n,64n)

# Resume at the original call suffix. The branch depth selects
# either the scope return or the next link from the copied row.
def after(limit: Nat, n: Nat, ls: W.Locals, field: W.Slot, +m: Nat, v: S.Value) -> S.Value:
  start = W.return_bit(v,ls,W.Copying{W.Saved{},64n,field})
  inner = execute(suffix(last(ops(),True{})),start,m)
  next = execute(last(ops(),False{}),W.leave(inner),m)
  done(limit,W.copy_rounds(n,ops(),next,m),m)

def frame(+r: W.Slot, token: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  +base = payload(slot(r))
  +j = D.wide(i)
  addr = Frame.address(base,j)
  prev : W.Locals = W.SetAt{10n,W.Frame{0n},ready(r,token,i,ls)}
  W.SetAt{11n,addr,W.SetAt{5n,W.Long{j},W.SetAt{4n,base,W.SetAt{11n,slot(r),prev}}}}

def args(r: W.Slot, token: Nat, id: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Long{token},W.SetAt{1n,W.Long{id},W.SetAt{0n,r,W.shared(ls)}}}

def compare(r: W.Slot, token: Nat, row: List<&2,Nat>, ls: W.Locals, m: Nat) -> S.Value:
  W.run_with(Names.routine(),args(r,token,D.wide(S.cell(row,3n)),ls),m,10n)

def tests(neg: Bool, order: Cmp, wrong: Bool, clear: Bool, +more: S.Value, call: S.Value) -> S.Value:
  S.choose(S.bit(neg),L.absent(),Q.load(1n,order,
    S.choose(S.bit(wrong),more,S.choose(S.bit(clear),more,call))))

def check_row(+ys: List<&2,List<&2,Nat>>, +i: Nat, more: S.Value, call: S.Value) -> S.Value:
  +j = D.wide(i)
  +r = S.row_at(ys,j)
  tests(Cmp.is_lt(Z.compare32(i,0n)),Nat.cmp(j,S.rows(ys)),Nat.is_ne(D.wide(S.cell(r,2n)),2n),
    Nat.is_eq(Bit.masked(64n,S.cell(r,1n),32n),0n),more,call)

def matched(+limit: Nat, n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat) -> S.Value:
  +r = program(data,xs,ys,p,a,h,b,g,d,f)
  +row = S.row_at(ys,D.wide(i))
  after(limit,n,frame(r,token,i,ls),W.project(columns(),row),m,compare(r,token,row,ls,m))

def stop(+limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +field: W.Slot) ->
  {cycle(limit,0n,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,field,m) ==
   check_row(ys,i,S.Fault{},matched(limit,0n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)) : S.Value}:
  {==}

def field(+ys: List<&2,List<&2,Nat>>, i: Nat) -> W.Slot:
  W.project(columns(),S.row_at(ys,D.wide(i)))

def more(+limit: Nat, n: Nat, +ys: List<&2,List<&2,Nat>>, +r: W.Slot, +token: Nat, +i: Nat, ls: W.Locals, m: Nat) -> S.Value:
  cycle(limit,n,r,token,D.value(ys,D.wide(i),6n),frame(r,token,i,ls),field(ys,i),m)

def next(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +old: W.Slot) ->
  {cycle(limit,1n+n,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,old,m) ==
   check_row(ys,i,more(limit,n,ys,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,m),
     matched(limit,1n+n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)) : S.Value}:
  {==}

def applied(v: S.Value, scope: Nat, more: S.Value) -> S.Value:
  match v:
    case S.Good{S.Bit{b}}: S.choose(S.bit(Bool.not(b)),more,S.word(scope))
    case _: S.Fault{}

def branch0(+limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +allowed: Bool, +answer: Bool) ->
  {after(limit,0n,frame(program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls),field(ys,i),m,S.within(allowed,S.bit(answer))) ==
   applied(S.within(allowed,S.bit(answer)),L.scope(S.row_at(ys,D.wide(i))),S.Fault{}) : S.Value}:
  match allowed:
    case True{}: {==}
    case False{}: {==}

def branch(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +allowed: Bool, +answer: Bool) ->
  {after(limit,1n+n,frame(program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls),field(ys,i),m,S.within(allowed,S.bit(answer))) ==
   applied(S.within(allowed,S.bit(answer)),L.scope(S.row_at(ys,D.wide(i))),more(limit,n,ys,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,m)) : S.Value}:
  match allowed:
    case True{}: {==}
    case False{}: {==}

def match_result(+tag: Bool, +clear: Bool, +ok: Bool, +test: Bool, +scope: Nat, +more: S.Value) ->
  {S.choose(S.bit(Bool.not(tag)),more,S.choose(S.bit(clear),more,applied(S.within(ok,S.bit(test)),scope,more))) ==
   L.select(tag,Bool.not(clear),S.within(ok,S.bit(test)),scope,more) : S.Value}:
  match tag clear ok test:
    case False{} _ _ _: {==}
    case True{} True{} _ _: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} True{} False{}: {==}

def supported(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +token: Nat, +row: List<&2,Nat>) -> Bool:
  +i = D.wide(S.cell(row,3n))
  N.safe(Nat.is_eq(i,token),S.count(data),N.load(xs,i),N.load(xs,token))

def answer(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +token: Nat, +row: List<&2,Nat>) -> Bool:
  +i = D.wide(S.cell(row,3n))
  N.answer(Nat.is_eq(i,token),data,N.load(xs,i),N.load(xs,token))

def outcome(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +token: Nat, +row: List<&2,Nat>) -> S.Value:
  S.within(supported(data,xs,token,row),S.bit(answer(data,xs,token,row)))

def control(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +token: Nat, +row: List<&2,Nat>,
            +sign: Cmp, +order: Cmp, +more: S.Value) ->
  {tests(Cmp.is_lt(sign),order,Nat.is_ne(D.wide(S.cell(row,2n)),2n),Nat.is_eq(Bit.masked(64n,S.cell(row,1n),32n),0n),
    more,applied(outcome(data,xs,token,row),L.scope(row),more)) ==
   L.step(Cmp.is_ge(sign),Cmp.is_lt(order),L.visit(data,xs,token,row,more)) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}:
      match_result(L.kind(row),Nat.is_eq(Bit.masked(64n,S.cell(row,1n),32n),0n),
        supported(data,xs,token,row),answer(data,xs,token,row),L.scope(row),more)
    case GT{} LT{}:
      match_result(L.kind(row),Nat.is_eq(Bit.masked(64n,S.cell(row,1n),32n),0n),
        supported(data,xs,token,row),answer(data,xs,token,row),L.scope(row),more)

def initial_case(+enabled: Bool, +sign: Cmp, +order: Cmp, +v: S.Value) ->
  {check(enabled,sign,order,v) == L.start(enabled,Cmp.is_lt(sign),Cmp.is_lt(order),v) : S.Value}:
  match enabled sign order:
    case False{} _ _: {==}
    case True{} LT{} _: {==}
    case True{} EQ{} LT{}: {==}
    case True{} EQ{} EQ{}: {==}
    case True{} EQ{} GT{}: {==}
    case True{} GT{} LT{}: {==}
    case True{} GT{} EQ{}: {==}
    case True{} GT{} GT{}: {==}

def compared(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +row: List<&2,Nat>, +ls: W.Locals, +m: Nat) ->
  {compare(program(data,xs,ys,p,a,h,b,g,d,f),token,row,ls,m) == outcome(data,xs,token,row) : S.Value}:
  +i = D.wide(S.cell(row,3n))
  extra : W.Slot = W.Cell{16n,W.Header{f,rows(ys,d)},W.Unknown{}}
  +ctx : Names.Context = Names.Input{data,xs,i,token,p,a,h,b,g,m,extra,W.shared(ls)}
  +r = program(data,xs,ys,p,a,h,b,g,d,f)
  +left = N.load(xs,i)
  +right = N.load(xs,token)
  +eq = Nat.is_eq(i,token)
  %N.reduced(eq,data,left,right,N.ready(xs,i),N.ready(xs,token)) :
    {compare(r,token,row,ls,m) == _ : S.Value}
    Names.correct(ctx)

def called(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {matched(limit,n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m) == after(limit,n,frame(program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls),field(ys,i),m,
    outcome(data,xs,token,S.row_at(ys,D.wide(i)))) : S.Value}:
  %compared(data,xs,ys,p,a,h,b,g,d,f,token,S.row_at(ys,D.wide(i)),ls,m) :
    {matched(limit,n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m) == after(limit,n,frame(program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls),field(ys,i),m,_) : S.Value}
    {==}

def verdict(+limit: Nat, +n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +rest: S.Value,
            k: {after(limit,n,frame(program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls),field(ys,i),m,
                  outcome(data,xs,token,S.row_at(ys,D.wide(i)))) ==
                applied(outcome(data,xs,token,S.row_at(ys,D.wide(i))),L.scope(S.row_at(ys,D.wide(i))),rest) : S.Value}) ->
  {check_row(ys,i,rest,matched(limit,n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)) ==
   L.step(Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),
    L.visit(data,xs,token,S.row_at(ys,D.wide(i)),rest)) : S.Value}:
  +row = S.row_at(ys,D.wide(i))
  +res = outcome(data,xs,token,row)
  +app = applied(res,L.scope(row),rest)
  +r = program(data,xs,ys,p,a,h,b,g,d,f)
  +after_call = after(limit,n,frame(r,token,i,ls),field(ys,i),m,res)
  %Equal.sym(S.Value,matched(limit,n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m),after_call,called(limit,n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)) :
    {check_row(ys,i,rest,_) ==
     L.step(Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),L.visit(data,xs,token,row,rest)) : S.Value}
    %Equal.sym(S.Value,after_call,app,k) :
      {check_row(ys,i,rest,_) ==
       L.step(Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),L.visit(data,xs,token,row,rest)) : S.Value}
      control(data,xs,token,row,Z.compare32(i,0n),Nat.cmp(D.wide(i),S.rows(ys)),rest)

def simulate(n: Nat, +limit: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +token: Nat, +i: Nat, +ls: W.Locals, +m: Nat, +old: W.Slot) ->
  {cycle(limit,n,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,old,m) == L.scan(1n+n,data,xs,ys,token,i) : S.Value}:
  match n:
    case 0n:
      +row = S.row_at(ys,D.wide(i))
      %Equal.sym(S.Value,cycle(limit,0n,program(data,xs,ys,p,a,h,b,g,d,f),token,i,ls,old,m),
          check_row(ys,i,S.Fault{},matched(limit,0n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)),stop(limit,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,old)) :
        {_ == L.scan(1n,data,xs,ys,token,i) : S.Value}
        verdict(limit,0n,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,S.Fault{},
          branch0(limit,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,supported(data,xs,token,row),answer(data,xs,token,row)))
    case 1n+ +k:
      +row = S.row_at(ys,D.wide(i))
      +j = S.cell(row,6n)
      +r = program(data,xs,ys,p,a,h,b,g,d,f)
      +rest = more(limit,k,ys,r,token,i,ls,m)
      +start = cycle(limit,1n+k,r,token,i,ls,old,m)
      %Equal.sym(S.Value,start,check_row(ys,i,rest,matched(limit,1n+k,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)),
          next(limit,k,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,old)) :
        {_ == L.scan(2n+k,data,xs,ys,token,i) : S.Value}
        %simulate(k,limit,data,xs,ys,p,a,h,b,g,d,f,token,j,frame(r,token,i,ls),m,field(ys,i)) :
          {check_row(ys,i,rest,matched(limit,1n+k,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m)) ==
           L.step(Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),L.visit(data,xs,token,row,_)) : S.Value}
          verdict(limit,1n+k,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,rest,
            branch(limit,k,data,xs,ys,p,a,h,b,g,d,f,token,i,ls,m,supported(data,xs,token,row),answer(data,xs,token,row)))

def compiled(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat, +p: Nat, +c: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +d: Nat, +f: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f),m,ys) ==
   L.result(data,xs,ys,root,aliases,token) : S.Value}:
  +v = W.walk(T.code(),T.inputs(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f),m,ys)
  +r = program(data,xs,ys,p,a,h,b,g,d,f)
  +j = D.value(ys,root,4n)
  +ls = entry(r,c,root,aliases,token)
  +n : Nat = 1n+S.rows(ys)
  +out = L.scan(n,data,xs,ys,token,j)
  +sign = Z.compare(root,0n)
  +order = Nat.cmp(root,S.rows(ys))
  %initial_case(aliases,sign,order,out) : {v == _ : S.Value}
    %simulate(S.rows(ys),n,data,xs,ys,p,a,h,b,g,d,f,token,j,ls,m,W.Unknown{}) :
      {v == check(aliases,sign,order,_) : S.Value}
      load(data,xs,ys,root,aliases,token,p,c,a,h,b,g,d,f,m)
