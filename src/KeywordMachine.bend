import Base
import ./SelectedFlow.bend as P
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# Select the last loop inside the identifier branch. Entry and step
# prove the register map against the actual quoted instructions.
def last(code: W.Code) -> W.Code:
  match code:
    case W.End{}:
      W.End{}
    case W.Step{instr,next}:
      last(next)
    case W.Call{i,arity,W.Step{W.ReadSP{},body},next}:
      Edge.found(last(next),Edge.body(body))
    case W.Call{i,arity,body,next}:
      last(next)
    case W.Block{inner,next}:
      Edge.found(last(next),last(inner))
    case W.Loop{inner,next}:
      Edge.found(last(next),inner)
    case W.IfElse{yes,no,next}:
      Edge.found(last(next),Edge.found(last(no),last(yes)))
    case W.If32{yes,no,next}:
      Edge.found(last(next),Edge.found(last(no),last(yes)))
    case W.If64{yes,no,next}:
      last(next)
    case W.IfVoid{yes,next}:
      last(next)

def ops() -> W.Code:
  last(Target.callee341())

def ready(+i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Length{V.size(a)},W.SetAt{14n,W.Index{i,V.size(a)},W.SetAt{13n,I.packed(M.right(c),V.data(b)),
  W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),
  W.SetAt{9n,W.Flag{False{}},W.SetAt{8n,M.base(M.left(c),a),W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
  W.SetAt{5n,W.Flag{False{}},W.prefix(5n,ls)}}}}}}}}}}}

def update(+i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> W.Locals:
  W.SetAt{14n,W.Index{1n+i,V.size(a)},W.SetAt{12n,W.Index{i,V.size(a)},
  W.SetAt{10n,W.Small{M.load(a,i)},ready(i,a,b,c,ls)}}}

def initial(+a: V.Range, c: M.Context) -> W.Locals:
  +c = c
  +n = V.size(a)
  W.SetAt{14n,W.Index{0n,n},W.SetAt{8n,M.base(M.left(c),a),W.SetAt{15n,W.Length{n},W.SetAt{14n,W.Long{0n},
  W.SetAt{5n,W.Flag{False{}},W.SetAt{12n,M.slot(M.left(c),a),M.saved(c)}}}}}}

# Distinguish a trap from every ill-shaped return. A word sentinel
# cannot be mistaken for a boolean when proving the continuation.
def classify(f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}:
      S.choose(S.bit(b),classify(x),classify(y))
    case W.Trap{}:
      S.Fault{}
    case W.Run{locals,W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}:
      S.bit(b)
    case _:
      S.word(0n)

def finish(f: W.Flow, +m: Nat) -> S.Value:
  yes : W.Code = W.Step{W.True32{},W.Step{W.Set{6n},W.Step{W.Get{5n},
    W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
  save : W.Code = W.Step{W.Get{6n},W.Step{W.Set{4n},W.Step{W.Get{9n},
    W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
  get : W.Code = W.Step{W.Get{4n},W.End{}}
  set : W.Code = W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}
  done : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
  compared = W.exec(save,W.leave(W.exec(yes,W.leave(f),m)),m)
  returned = W.exec(set,W.leave(W.exec(get,W.leave(compared),m)),m)
  classify(W.exec(done,W.leave(returned),m))

def other(b: V.Range) -> V.Range:
  V.whole(V.data(b))

def attempt(n: Nat, i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> S.Value:
  +c = c
  +m = M.policy(c)
  finish(I.run(n,ops(),ready(i,a,b,c,ls),m),m)

def after(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      attempt(k,1n+i,a,b,c,update(i,a,b,c,ls))

# Relate one execution of the selected instructions to the shared
# interval invariant for the inlined comparison.
def step(+n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) ->
  {attempt(n,i,a,b,c,ls) == M.one(False{},i,a,other(b),after(n,i,a,b,c,ls)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

def walk(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals,
         lhs: V.Live(n,i,a), rhs: V.Live(n,i,other(b))) ->
  {attempt(n,i,a,b,c,ls) == S.bit(V.rest(n,i,a,other(b))) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,attempt(0n,i,a,b,c,ls),M.one(False{},i,a,other(b),S.Fault{}),step(0n,i,a,b,c,ls)) :
        {_ == S.bit(True{}) : S.Value}
      M.stop(False{},i,a,other(b),lhs)
    case 1n+ +k:
      +r = other(b)
      +regs = update(i,a,b,c,ls)
      +next = attempt(k,1n+i,a,b,c,regs)
      %Equal.sym(S.Value,attempt(1n+k,i,a,b,c,ls),M.one(False{},i,a,r,next),step(1n+k,i,a,b,c,ls)) :
        {_ == S.bit(V.rest(1n+k,i,a,r)) : S.Value}
      M.advance(False{},k,i,a,r,next,V.read(k,i,a,lhs),V.read(k,i,r,rhs),
        u => v => walk(k,1n+i,a,b,c,regs,u,v))

def compared(+a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals, fit: V.Valid(a)) ->
  {S.choose(S.bit(Nat.is_eq(V.size(a),V.size(other(b)))),attempt(V.size(a),0n,a,b,c,ls),S.bit(False{})) ==
   S.bit(V.same(a,other(b))) : S.Value}:
  +r = other(b)
  +out = attempt(V.size(a),0n,a,b,c,ls)
  Q.dispatch(Nat.is_eq(V.size(a),V.size(r)),V.same(a,r),out,p => V.aligned(a,r,p),
    p => M.start(a,r,out,fit,V.valid(V.data(b)),Q.identical(V.size(a),V.size(r),p),
      u => v => walk(V.size(a),0n,a,b,c,ls,u,v)))

def previous(kind: Nat, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
             +p: Nat, h: Nat, +token: Nat, +header: Nat, args: W.Locals) -> W.Locals:
  +r = S.row_at(rows,id)
  +cells : W.Slot = W.Cell{8n,W.Full32{S.cell(r,1n)},W.Cell{12n,W.Full32{S.cell(r,2n)},W.Unknown{}}}
  +table : W.Slot = W.Rows{token,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},rows}
  +entry : W.Slot = W.Record{Nat.add(token,Nat.mul(id,32n)),0n,W.RowData{32n,cells}}
  +text = I.packed(p,data)
  +view : W.Slot = W.Header{h,text}
  +fields : W.Slot = W.Header{header,table}
  +args = args
  +before : W.Locals = W.SetAt{12n,W.Long{kind},W.SetAt{8n,W.get(args,1n),W.SetAt{7n,W.Saved{},args}}}
  W.SetAt{15n,W.Long{T.stop(r)},W.SetAt{14n,W.Long{T.start(r)},W.SetAt{12n,text,W.SetAt{8n,view,
  W.SetAt{5n,entry,W.SetAt{14n,table,W.SetAt{5n,fields,W.SetAt{10n,fields,W.SetAt{9n,W.Flag{False{}},
  W.SetAt{13n,W.get(args,2n),W.SetAt{12n,W.Long{id},W.SetAt{8n,W.get(args,0n),before}}}}}}}}}}}}

def compared_at(+a: V.Range, +b: V.Range, +c: M.Context) -> S.Value:
  S.choose(S.bit(Nat.is_eq(V.size(a),V.size(b))),attempt(V.size(a),0n,a,b,c,initial(a,c)),S.bit(False{}))

def tested(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(half)),S.choose(S.bit(Nat.is_eq(kind,1n)),value,S.bit(False{})),S.bit(False{}))

def identifier(+kind: Nat, +half: Bool, +value: S.Value) ->
  {tested(kind,half,value) == L.check(kind,half,value) : S.Value}:
  match half:
    case True{}:
      {==}
    case False{}:
      {==}

def frame(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
          +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +ys: List<&2,Nat>,
          +q: Nat, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat,
          +ahead: Nat, base: W.Locals) -> W.Locals:
  +cols : W.Slot = W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}}
  +table : W.Slot = W.Rows{token,32n,cols,rows}
  +input : W.Slot = W.Record{record,0n,W.Cell{0n,W.Header{h,I.packed(p,data)},
    W.Cell{12n,W.Header{header,table},W.Unknown{}}}}
  +look : W.Slot = W.Rows{ahead,32n,W.Column{30n,7n,W.Byte{},W.Unknown{}},kinds}
  +state : W.Slot = W.Record{cursor,0n,W.Cell{8n,W.Long{id},W.Cell{16n,W.Long{end},
    W.Cell{24n,look,W.Cell{32n,W.Small{kind},W.Cell{37n,W.Flag{half},W.Unknown{}}}}}}}
  W.SetAt{0n,input,W.SetAt{1n,state,W.SetAt{2n,I.packed(q,ys),base}}}

def run(args: W.Locals, m: Nat) -> W.Flow:
  W.exec(Target.callee341(),W.Run{args,W.EmptyStack{},W.Plain{W.Saved{}}},m)

def entry(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +ys: List<&2,Nat>,
          +q: Nat, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat, +ahead: Nat, +base: W.Locals, +m: Nat) ->
  {classify(run(frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base),m)) ==
   tested(kind,half,K.machine(data,rows,id,ys,compared_at(K.part(data,S.row_at(rows,id)),V.whole(ys),M.State{p,q,m,
     previous(kind,data,rows,id,p,h,token,header,frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base))}))) : S.Value}:
  +args = frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base)
  +c : M.Context = M.State{p,q,m,previous(kind,data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +ls = ready(0n,a,b,c,initial(a,c))
  +flow = I.run(V.size(a),ops(),ls,m)
  +len = Nat.is_eq(V.size(a),V.size(b))
  %I.ended(flow,m) :
    {classify(run(args,m)) == tested(kind,half,K.machine(data,rows,id,ys,
      S.choose(S.bit(len),finish(_,m),S.bit(False{})))) : S.Value}
  {==}

def word(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat, +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool, +ys: List<&2,Nat>, +q: Nat, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat,
         +token: Nat, +header: Nat, +ahead: Nat, +base: W.Locals, +m: Nat) ->
  {classify(run(frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base),m)) ==
    L.check(kind,half,X.same(data,rows,id,ys)) : S.Value}:
  +args = frame(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base)
  +c : M.Context = M.State{p,q,m,previous(kind,data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +out = compared_at(a,b,c)
  +machine = K.machine(data,rows,id,ys,out)
  +source = L.check(kind,half,X.same(data,rows,id,ys))
  %Equal.sym(S.Value,classify(run(args,m)),tested(kind,half,machine),
    entry(data,rows,id,end,kinds,kind,half,ys,q,record,cursor,p,h,token,header,ahead,base,m)) :
    {_ == source : S.Value}
  %Equal.sym(S.Value,tested(kind,half,machine),L.check(kind,half,machine),identifier(kind,half,machine)) : {_ == source : S.Value}
  %K.result(data,rows,id,ys,out,fit => compared(a,b,c,initial(a,c),fit)) :
    {L.check(kind,half,machine) == L.check(kind,half,_) : S.Value}
  {==}

def Known(v: S.Value) -> Type:
  match v:
    case S.Good{S.Word{n}}:
      Empty
    case _:
      Unit

def valid(+ok: Bool, answer: Bool) -> Known(S.within(ok,S.bit(answer))):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def usable(+ident: Bool, +ok: Bool, +answer: Bool) ->
  Known(S.choose(S.bit(ident),S.within(ok,S.bit(answer)),S.bit(False{}))):
  match ident:
    case True{}:
      valid(ok,answer)
    case False{}:
      Unit{}

def known(+kind: Nat, +half: Bool, +ok: Bool, +answer: Bool) ->
  Known(L.check(kind,half,S.within(ok,S.bit(answer)))):
  match half:
    case True{}:
      Unit{}
    case False{}:
      usable(Nat.is_eq(kind,1n),ok,answer)

# The final equality checks this split against the complete code,
# including the stack pointer save, actual arguments and function index.
def tail(code: W.Code) -> W.Code:
  match code:
    case W.Step{instr,next}:
      tail(next)
    case W.Block{inner,next}:
      Edge.found(tail(next),tail(inner))
    case W.Call{i,3n,body,next}:
      next
    case W.Call{i,arity,body,next}:
      tail(next)
    case _:
      W.End{}

# An early return places the lookahead after the inner block.
def outer(code: W.Code) -> W.Code:
  match code:
    case W.Step{instr,next}:
      outer(next)
    case W.Block{W.Block{body,next},rest}:
      next
    case _:
      W.End{}

def resume(code: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  match code:
    case W.End{}:
      f
    case code:
      W.exec(code,W.leave(f),m)

def ending(code: W.Code) -> W.Code:
  match code:
    case W.Step{instr,next}:
      ending(next)
    case W.Block{inner,next}:
      next
    case _:
      W.End{}

def at(+cmd: W.Code, f: W.Flow, ls: W.Locals, +m: Nat) -> S.Value:
  done = ending(cmd)
  branch = W.exec(tail(cmd),W.resume(f,ls),m)
  W.observe(W.exec(done,W.leave(resume(outer(cmd),branch,m)),m))

def post(f: W.Flow, ls: W.Locals, m: Nat) -> S.Value:
  at(Target.code(),f,ls,m)

def flag(b: Bool) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}

# An outer continuation can run after either side of the call.
# Distribute a fork through it without expanding the suffix.
def later(+c: W.Code, +b: Bool, +x: W.Flow, +y: W.Flow, +m: Nat) ->
  {resume(c,W.Fork{b,x,y},m) == W.Fork{b,resume(c,x,m),resume(c,y,m)} : W.Flow}:
  match c:
    case W.End{}: {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def fork(+cmd: W.Code, +b: Bool, +x: W.Flow, +y: W.Flow, +ls: W.Locals, +m: Nat) ->
  {at(cmd,W.Fork{b,x,y},ls,m) == S.choose(S.bit(b),at(cmd,x,ls,m),at(cmd,y,ls,m)) : S.Value}:
  +i = tail(cmd)
  +o = outer(cmd)
  +e = ending(cmd)
  +v = W.resume(x,ls)
  +w = W.resume(y,ls)
  +a = W.exec(i,v,m)
  +d = W.exec(i,w,m)
  +l = W.leave(resume(o,a,m))
  +r = W.leave(resume(o,d,m))
  +answer = S.choose(S.bit(b),at(cmd,x,ls,m),at(cmd,y,ls,m))
  %Equal.sym(W.Flow,W.exec(i,W.Fork{b,v,w},m),W.Fork{b,a,d},P.split(i,b,v,w,m)) :
    {W.observe(W.exec(e,W.leave(resume(o,_,m)),m)) == answer : S.Value}
  %Equal.sym(W.Flow,resume(o,W.Fork{b,a,d},m),W.Fork{b,resume(o,a,m),resume(o,d,m)},later(o,b,a,d,m)) :
    {W.observe(W.exec(e,W.leave(_),m)) == answer : S.Value}
  %Equal.sym(W.Flow,W.exec(e,W.Fork{b,l,r},m),W.Fork{b,W.exec(e,l,m),W.exec(e,r,m)},P.split(e,b,l,r,m)) :
    {W.observe(_) == answer : S.Value}
  {==}

def apply(+cmd: W.Code, +f: W.Flow, +ls: W.Locals, +m: Nat, +out: S.Value,
          trap: {at(cmd,W.Trap{},ls,m) == S.Fault{} : S.Value},
          yes: {at(cmd,flag(True{}),ls,m) == L.follows(out) : S.Value},
          no: {at(cmd,flag(False{}),ls,m) == S.bit(False{}) : S.Value},
          ok: Known(classify(f))) ->
  {at(cmd,f,ls,m) == L.test(classify(f),out) : S.Value}:
  match f:
    case W.Fork{True{},+x,+y}:
      %Equal.sym(S.Value,at(cmd,W.Fork{True{},x,y},ls,m),at(cmd,x,ls,m),fork(cmd,True{},x,y,ls,m)) :
        {_ == L.test(classify(x),out) : S.Value}
      apply(cmd,x,ls,m,out,trap,yes,no,ok)
    case W.Fork{False{},+x,+y}:
      %Equal.sym(S.Value,at(cmd,W.Fork{False{},x,y},ls,m),at(cmd,y,ls,m),fork(cmd,False{},x,y,ls,m)) :
        {_ == L.test(classify(y),out) : S.Value}
      apply(cmd,y,ls,m,out,trap,yes,no,ok)
    case W.Trap{}:
      trap
    case W.Run{locals,W.Push{W.Flag{True{}},W.EmptyStack{}},W.Plain{W.Saved{}}}:
      yes
    case W.Run{locals,W.Push{W.Flag{False{}},W.EmptyStack{}},W.Plain{W.Saved{}}}:
      no
    # Each other return shape has the sentinel classification.
    # Bend needs a constructor here to reduce Known to Empty.
    case W.Jump{_,_,_}:
      match ok:
    case W.Exited{_,_}:
      match ok:
    case W.Run{_,W.EmptyStack{},_}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.Push{_,_}},_}:
      match ok:
    case W.Run{_,W.Push{W.Small{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Large{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Signed8{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Signed16{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Half{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Full32{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Float32{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Float64{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Extended{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Raised{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Limb{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.LowMask{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.AllOnes32{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Long{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Limit{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Power{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Pattern{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Length{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Index{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Packed{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.DirectSlice{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.EmptySlice{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Region{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Low{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Shifted64{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Pointer{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Offset{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Address{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Ref{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Position{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Ending{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Output{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.OutputView{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.OutputBase{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.OutputIndex{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.OutputCell{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Image{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Static{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Parcel{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.SliceBase{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.FrameView{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Used64{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Used{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Pool{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Floor{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Frontier{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Available{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Available64{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Wide{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Octet{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Record{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Cell{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Inline{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Header{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Rows{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Reserved{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Elastic{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Batch{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.SavedLength{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Published{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.PublishedBase{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.SavedOffset{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.SavedScale{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.NewCell{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Building{_,_,_,_,_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.RefWord{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Existing{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Lasting{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.ReadOnly{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Held{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.SliceAt{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Growable{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Enlarge{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Changed{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Column{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.RowBase{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Scaled{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.RowData{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.RowArgument{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.GrowthHeader{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Packing{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Literals{_,_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Mutable{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Entry{_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Written{_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Dest{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Frame{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Ceiling{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.PageEnd{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.PageStart{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Listed{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Append{_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.OpaqueBit{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.PageCount{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Capacity{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Saved{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Mask{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Unknown{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Owned{_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.DeferredCall{_,_,_,_,_},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Apart{},_},_}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Copying{_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.WordFrame{_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.FinalAppend{_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Revising{_,_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Linking{_,_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Editing{_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Writing{_,_,_,_,_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Borrowed{_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Returning{_,_,_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Stores{_,_}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Flag{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Small{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Large{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Signed8{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Signed16{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Half{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Full32{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Float32{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Float64{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Extended{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Raised{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Limb{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.LowMask{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.AllOnes32{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Long{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Limit{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Power{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Pattern{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Length{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Index{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Packed{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.DirectSlice{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.EmptySlice{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Region{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Low{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Shifted64{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Pointer{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Offset{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Address{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Ref{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Position{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Ending{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Output{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.OutputView{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.OutputBase{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.OutputIndex{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.OutputCell{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Image{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Static{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Parcel{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.SliceBase{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.FrameView{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Used64{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Used{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Pool{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Floor{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Frontier{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Available{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Available64{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Wide{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Octet{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Record{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Cell{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Inline{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Header{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Rows{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Reserved{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Elastic{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Batch{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.SavedLength{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Published{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.PublishedBase{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.SavedOffset{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.SavedScale{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.NewCell{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Building{_,_,_,_,_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.RefWord{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Existing{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Lasting{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.ReadOnly{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Held{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.SliceAt{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Growable{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Enlarge{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Changed{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Column{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.RowBase{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Scaled{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.RowData{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.RowArgument{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.GrowthHeader{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Packing{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Literals{_,_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Mutable{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Entry{_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Written{_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Dest{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Frame{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Ceiling{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.PageEnd{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.PageStart{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Listed{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Append{_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.OpaqueBit{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.PageCount{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Capacity{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Mask{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Unknown{}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Owned{_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.DeferredCall{_,_,_,_,_}}}:
      match ok:
    case W.Run{_,W.Push{W.Flag{_},W.EmptyStack{}},W.Plain{W.Apart{}}}:
      match ok:

def compose(+f: W.Flow, +ls: W.Locals, +m: Nat, +out: S.Value,
            yes: {post(flag(True{}),ls,m) == L.follows(out) : S.Value},
            no: {post(flag(False{}),ls,m) == S.bit(False{}) : S.Value},
            ok: Known(classify(f))) ->
  {post(f,ls,m) == L.test(classify(f),out) : S.Value}:
  apply(Target.code(),f,ls,m,out,{==},yes,no,ok)
