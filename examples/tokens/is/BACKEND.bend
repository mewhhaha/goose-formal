import Base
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

# The final comparison can be inlined or invoked. The representative
# loop body and register map are hints. Their equations must hold for
# the whole emitted function and for every later traversal step.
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
    case W.If32{yes,no,next}:
      last(next)
    case W.If64{yes,no,next}:
      last(next)
    case W.IfVoid{yes,next}:
      last(next)

def ops() -> W.Code:
  last(Target.code())

def direct(body: W.Code) -> Bool:
  match body:
    case W.Step{W.Get{7n},rest}:
      True{}
    case _:
      False{}

def linked() -> Bool:
  direct(ops())

def other(b: V.Range) -> V.Range:
  V.whole(V.data(b))

def packed(c: M.Context, +b: V.Range) -> W.Slot:
  I.packed(M.right(c),V.data(b))

def ready(called: Bool, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) -> W.Locals:
  match called:
    case True{}:
      W.SetAt{8n,W.Length{V.size(a)},W.SetAt{7n,W.Index{i,V.size(a)},W.SetAt{6n,W.get(ls,6n),
      W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,M.base(M.left(c),a),W.SetAt{3n,W.Saved{},
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,packed(c,b),W.SetAt{0n,M.slot(M.left(c),a),ls}}}}}}}}}
    case False{}:
      W.SetAt{12n,W.Length{V.size(a)},W.SetAt{11n,W.Index{i,V.size(a)},W.SetAt{10n,packed(c,b),
      W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,M.base(M.left(c),a),
      W.SetAt{6n,W.Saved{},W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Flag{False{}},W.SetAt{3n,W.get(ls,3n),
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}}}}}

def update(i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> W.Locals:
  +i = i
  +a = a
  +bound = V.size(a)
  +reg = ready(linked(),i,a,b,c,ls)
  +x = M.load(a,i)
  Bool.pick(W.Locals,linked(),
    W.SetAt{7n,W.Index{1n+i,bound},W.SetAt{6n,W.Index{i,bound},W.SetAt{5n,W.Small{x},reg}}},
    W.SetAt{11n,W.Index{1n+i,bound},W.SetAt{9n,W.Index{i,bound},W.SetAt{8n,W.Small{x},reg}}})

def head(ls: W.Locals) -> W.Slot:
  match ls:
    case W.SetAt{i,v,old}:
      v
    case _:
      W.Unknown{}

def skip(ls: W.Locals) -> W.Locals:
  match ls:
    case W.SetAt{i,v,old}:
      old
    case _:
      W.BaseLocals{}

# Rebuild only the stack of writes over the saved stack pointer. The
# equality on entry checks the sequence and the saved value itself.
def saved(keys: List<&2,Nat>, +ls: W.Locals) -> W.Locals:
  match keys:
    case Nil{}:
      W.SetAt{4n,W.Saved{},skip(ls)}
    case x <> xs:
      W.SetAt{x,head(ls),saved(xs,skip(ls))}

def finish(called: Bool, f: W.Flow, +m: Nat, ls: W.Locals) -> S.Value:
  match called:
    case True{}:
      yes : W.Code = W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
      out : W.Code = W.Step{W.Get{3n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
      save : W.Code = W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}
      done : W.Code = W.Step{W.Get{4n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
      frame = saved([9n,8n,7n,6n,5n,7n,5n,5n],ls)
      compared = W.exec(out,W.leave(W.exec(yes,W.leave(f),m)),m)
      W.observe(W.exec(done,W.leave(W.exec(save,W.resume(compared,frame),m)),m))
    case False{}:
      yes : W.Code = W.Step{W.True32{},W.Step{W.Set{5n},W.Step{W.Get{4n},
        W.Step{W.RestoreAliases{},W.Step{W.Br{0n},W.End{}}}}}}
      save : W.Code = W.Step{W.Get{5n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}
      done : W.Code = W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{3n},W.End{}}}}
      W.observe(W.exec(done,W.leave(W.exec(save,W.leave(W.exec(yes,W.leave(f),m)),m)),m))

def attempt(n: Nat, i: Nat, a: V.Range, b: V.Range, c: M.Context, ls: W.Locals) -> S.Value:
  +c = c
  +m = M.policy(c)
  finish(linked(),I.run(n,ops(),ready(linked(),i,a,b,c,ls),m),m,M.saved(c))

def after(n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, ls: W.Locals) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      attempt(k,1n+i,a,b,c,update(i,a,b,c,ls))

# Relate one execution of the selected instructions to the shared
# interval invariant for both linked calls and inlined bodies.
def step(+n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals) ->
  {attempt(n,i,a,b,c,ls) == M.one(linked(),i,a,other(b),after(n,i,a,b,c,ls)) : S.Value}:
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
      %Equal.sym(S.Value,attempt(0n,i,a,b,c,ls),M.one(linked(),i,a,other(b),S.Fault{}),step(0n,i,a,b,c,ls)) :
        {_ == S.bit(True{}) : S.Value}
      M.stop(linked(),i,a,other(b),lhs)
    case 1n+ +k:
      +r = other(b)
      +regs = update(i,a,b,c,ls)
      +next = attempt(k,1n+i,a,b,c,regs)
      %Equal.sym(S.Value,attempt(1n+k,i,a,b,c,ls),M.one(linked(),i,a,r,next),step(1n+k,i,a,b,c,ls)) :
        {_ == S.bit(V.rest(1n+k,i,a,r)) : S.Value}
      M.advance(linked(),k,i,a,r,next,V.read(k,i,a,lhs),V.read(k,i,r,rhs),
        u => v => walk(k,1n+i,a,b,c,regs,u,v))

def compared(+a: V.Range, +b: V.Range, +c: M.Context, +ls: W.Locals, fit: V.Valid(a)) ->
  {S.choose(S.bit(Nat.is_eq(V.size(a),V.size(other(b)))),attempt(V.size(a),0n,a,b,c,ls),S.bit(False{})) ==
   S.bit(V.same(a,other(b))) : S.Value}:
  +r = other(b)
  +out = attempt(V.size(a),0n,a,b,c,ls)
  Q.dispatch(Nat.is_eq(V.size(a),V.size(r)),V.same(a,r),out,p => V.aligned(a,r,p),
    p => M.start(a,r,out,fit,V.valid(V.data(b)),Q.identical(V.size(a),V.size(r),p),
      u => v => walk(V.size(a),0n,a,b,c,ls,u,v)))

def previous(called: Bool, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat,
             +p: Nat, h: Nat, +token: Nat, +header: Nat, args: W.Locals) -> W.Locals:
  +r = S.row_at(rows,id)
  +cells : W.Slot = W.Cell{8n,W.Full32{S.cell(r,1n)},W.Cell{12n,W.Full32{S.cell(r,2n)},W.Unknown{}}}
  +table : W.Slot = W.Rows{token,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}},rows}
  +entry : W.Slot = W.Record{Nat.add(token,Nat.mul(id,32n)),0n,W.RowData{32n,cells}}
  +text = I.packed(p,data)
  +view : W.Slot = W.Header{h,text}
  +fields : W.Slot = W.Header{header,table}
  +args = args
  Bool.pick(W.Locals,called,
    W.SetAt{9n,W.Long{T.stop(r)},W.SetAt{8n,W.Long{T.start(r)},W.SetAt{7n,text,W.SetAt{6n,view,
    W.SetAt{5n,entry,W.SetAt{7n,table,W.SetAt{5n,fields,W.SetAt{5n,fields,W.SetAt{4n,W.Saved{},args}}}}}}}}},
    W.SetAt{11n,W.Long{T.stop(r)},W.SetAt{10n,W.Long{T.start(r)},W.SetAt{9n,text,W.SetAt{7n,view,
    W.SetAt{4n,entry,W.SetAt{9n,table,W.SetAt{4n,fields,W.SetAt{7n,fields,W.SetAt{6n,W.Saved{},args}}}}}}}}})

def initial(called: Bool, +a: V.Range, +b: V.Range, +c: M.Context) -> W.Locals:
  +n = V.size(a)
  +v = M.slot(M.left(c),a)
  +w = packed(c,b)
  +ptr = M.base(M.left(c),a)
  Bool.pick(W.Locals,called,
    W.SetAt{7n,W.Index{0n,n},W.SetAt{4n,ptr,W.SetAt{8n,W.Length{n},W.SetAt{7n,W.Long{0n},
    W.SetAt{6n,v,W.SetAt{3n,W.Saved{},W.SetAt{0n,v,W.SetAt{1n,w,W.BaseLocals{}}}}}}}}},
    W.SetAt{11n,W.Index{0n,n},W.SetAt{7n,ptr,W.SetAt{12n,W.Length{n},W.SetAt{11n,W.Long{0n},
    W.SetAt{4n,W.Flag{False{}},W.SetAt{10n,w,W.SetAt{9n,v,M.saved(c)}}}}}}})

def compared_at(+a: V.Range, +b: V.Range, +c: M.Context) -> S.Value:
  S.choose(S.bit(Nat.is_eq(V.size(a),V.size(b))),attempt(V.size(a),0n,a,b,c,initial(linked(),a,b,c)),S.bit(False{}))

def entry(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +ys: List<&2,Nat>,
          +q: Nat, +record: Nat, +p: Nat, +h: Nat, +token: Nat, +header: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(data,rows,id,ys,q,record,p,h,token,header),m) ==
   K.machine(data,rows,id,ys,compared_at(K.part(data,S.row_at(rows,id)),V.whole(ys),M.State{p,q,m,
     previous(linked(),data,rows,id,p,h,token,header,Target.inputs(data,rows,id,ys,q,record,p,h,token,header))})) : S.Value}:
  +args = Target.inputs(data,rows,id,ys,q,record,p,h,token,header)
  +c : M.Context = M.State{p,q,m,previous(linked(),data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +ls = ready(linked(),0n,a,b,c,initial(linked(),a,b,c))
  +flow = I.run(V.size(a),ops(),ls,m)
  +len = Nat.is_eq(V.size(a),V.size(b))
  %I.ended(flow,m) :
    {W.run(Target.code(),args,m) == K.machine(data,rows,id,ys,
      S.choose(S.bit(len),finish(linked(),_,m,M.saved(c)),S.bit(False{}))) : S.Value}
  {==}

def Target.execution(data,rows,id,ys,q,record,p,h,token,header,m):
  +data = data
  +rows = rows
  +id = id
  +ys = ys
  +p = p
  +q = q
  +record = record
  +h = h
  +token = token
  +header = header
  +m = m
  +args = Target.inputs(data,rows,id,ys,q,record,p,h,token,header)
  +c : M.Context = M.State{p,q,m,previous(linked(),data,rows,id,p,h,token,header,args)}
  +a = K.part(data,S.row_at(rows,id))
  +b = V.whole(ys)
  +out = compared_at(a,b,c)
  +machine = K.machine(data,rows,id,ys,out)
  +source = G.eval(C.tree(),C.inputs(data,rows,id,ys),S.Modulo{m})
  %Equal.sym(S.Value,W.run(Target.code(),args,m),machine,entry(data,rows,id,ys,q,record,p,h,token,header,m)) :
    {_ == source : S.Value}
  %Equal.sym(S.Value,source,X.same(data,rows,id,ys),User.exact(S.Modulo{m},data,rows,id,ys)) :
    {machine == _ : S.Value}
  K.result(data,rows,id,ys,out,fit => compared(a,b,c,initial(linked(),a,b,c),fit))
