import Base
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Capture.bend as C
import ./PROOF.bend as User
import ./Goose.bend as G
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
      Edge.found(last(next),last(yes))
    case W.If32{yes,no,next}:
      Edge.found(last(next),last(yes))
    case W.If64{yes,no,next}:
      last(next)
    case W.IfVoid{yes,next}:
      last(next)

def ops() -> W.Code:
  last(Target.code())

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
  W.observe(W.exec(done,W.leave(returned),m))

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

def entry(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool, +ys: List<&2,Nat>,
          +q: Nat, +record: Nat, +cursor: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header),m) ==
   tested(kind,half,K.machine(data,rows,id,ys,compared_at(K.part(data,S.row_at(rows,id)),V.whole(ys),M.State{p,q,m,
     previous(kind,data,rows,id,p,h,token,header,Target.inputs(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header))}))) : S.Value}:
  +args = Target.inputs(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header)
  +c : M.Context = M.State{p,q,m,previous(kind,data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +ls = ready(0n,a,b,c,initial(a,c))
  +flow = I.run(V.size(a),ops(),ls,m)
  +len = Nat.is_eq(V.size(a),V.size(b))
  %I.ended(flow,m) :
    {W.run(Target.code(),args,m) == tested(kind,half,K.machine(data,rows,id,ys,
      S.choose(S.bit(len),finish(_,m),S.bit(False{})))) : S.Value}
  {==}

def Target.execution(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header,m):
  +data = data
  +rows = rows
  +id = id
  +kind = kind
  +half = half
  +cursor = cursor
  +ys = ys
  +p = p
  +q = q
  +record = record
  +h = h
  +token = token
  +header = header
  +m = m
  +args = Target.inputs(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header)
  +c : M.Context = M.State{p,q,m,previous(kind,data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +out = compared_at(a,b,c)
  +machine = K.machine(data,rows,id,ys,out)
  +source = G.eval(C.tree(),C.inputs(data,rows,id,kind,half,ys),S.Modulo{m})
  %Equal.sym(S.Value,W.run(Target.code(),args,m),tested(kind,half,machine),
    entry(data,rows,id,kind,half,ys,q,record,cursor,p,h,token,header,m)) :
    {_ == source : S.Value}
  %Equal.sym(S.Value,tested(kind,half,machine),L.check(kind,half,machine),identifier(kind,half,machine)) : {_ == source : S.Value}
  %Equal.sym(S.Value,source,L.check(kind,half,X.same(data,rows,id,ys)),User.exact(S.Modulo{m},data,rows,id,kind,half,ys)) :
    {L.check(kind,half,machine) == _ : S.Value}
  %K.result(data,rows,id,ys,out,fit => compared(a,b,c,initial(a,c),fit)) :
    {L.check(kind,half,machine) == L.check(kind,half,_) : S.Value}
  {==}
