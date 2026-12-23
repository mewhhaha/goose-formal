import Base
import ./Capture.bend as C
import ./CursorMatch.bend as K
import ./CursorMatchMachine.bend as D
import ./Each.bend as E
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# The next block after straight-line code, and its two parts.
def seek(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: seek(tail)
    case W.IfVoid{a,tail}: seek(tail)
    case W.Call{i,arity,callee,tail}: seek(tail)
    case W.Block{a,b}: W.Block{a,b}
    case W.Loop{a,b}: W.Loop{a,b}
    case _: W.End{}

def inside(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: a
    case W.Loop{a,b}: a
    case _: W.End{}

def past(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: b
    case _: W.End{}

# The function's block, the block after the first test, the inlined
# comparison and the block around its loop.
def whole() -> W.Code: seek(Target.code())
def tested() -> W.Code: seek(past(seek(inside(whole()))))
def compare() -> W.Code: seek(inside(tested()))
def around() -> W.Code: seek(past(seek(inside(compare()))))
def ops() -> W.Code: inside(seek(inside(around())))

# Every exit of the loop runs the rest of the function.
def finish(f: W.Flow, +m: Nat) -> S.Value:
  compared = W.exec(past(around()),W.leave(f),m)
  matched = W.exec(past(compare()),W.leave(compared),m)
  moved = W.exec(past(tested()),W.leave(matched),m)
  W.observe(W.exec(past(whole()),W.leave(moved),m))

type Frame is Data:
  Args{text: Nat, literal: Nat, record: Nat, modulus: Nat, cursor: Nat, end: Nat}

def cell(v: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Long{v},W.Position{}}

def slices(+f: Frame, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> W.Locals:
  match f:
    case Args{p,q,record,m,v,s}:
      W.SetAt{2n,W.Packed{q,S.count(ys),ys},W.SetAt{1n,W.Mutable{record,0n,cell(v)},
        W.SetAt{0n,W.DirectSlice{p,S.count(xs),xs},W.BaseLocals{}}}}

# Local 5 holds the address of the window, 8 the literal, 9 the index
# and 10 the length. The others are temporaries.
def ready(+f: Frame, +i: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Locals:
  match f:
    case Args{+p,+q,+record,m,+v,+s}:
      +a = D.part(xs,v,s)
      W.SetAt{10n,W.Length{V.size(a)},W.SetAt{9n,W.Index{i,V.size(a)},W.SetAt{8n,W.Packed{q,S.count(ys),ys},
        W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,M.base(p,a),W.SetAt{4n,W.get(ls,4n),
        W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.Packed{q,S.count(ys),ys},W.SetAt{1n,W.Mutable{record,0n,cell(v)},
        W.SetAt{0n,W.DirectSlice{p,S.count(xs),xs},ls}}}}}}}}}}}

def update(+f: Frame, +i: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Locals:
  match f:
    case Args{+p,+q,+record,+m,+v,+s}:
      +a = D.part(xs,v,s)
      W.SetAt{9n,W.Index{1n+i,V.size(a)},W.SetAt{7n,W.Index{i,V.size(a)},W.SetAt{6n,W.Small{M.load(a,i)},
        ready(Args{p,q,record,m,v,s},i,xs,ys,ls)}}}

def loop(+n: Nat, +i: Nat, +f: Frame, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Flow:
  match f:
    case Args{+p,+q,+record,+m,+v,+s}:
      +code = ops()
      W.rounds(n,code,W.scheduled(n,code,ready(Args{p,q,record,m,v,s},i,xs,ys,ls),W.Editing{W.Saved{},cell(v)},m),m)

def attempt(+n: Nat, +i: Nat, +f: Frame, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) -> S.Value:
  match f:
    case Args{+p,+q,+record,+m,+v,+s}:
      finish(loop(n,i,Args{p,q,record,m,v,s},xs,ys,ls),m)

# The end is added up again when the cursor moves.
def last(v: Nat, +ys: List<&2,Nat>) -> S.Value:
  D.moved(S.sum(64n,v,S.count(ys)))

def one(+i: Nat, +xs: List<&2,Nat>, +v: Nat, +s: Nat, +ys: List<&2,Nat>, next: S.Value) -> S.Value:
  D.one(i,D.part(xs,v,s),V.whole(ys),last(v,ys),K.miss(v),next)

def after(n: Nat, +i: Nat, +f: Frame, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      attempt(k,1n+i,f,xs,ys,update(f,i,xs,ys,ls))

def step(+n: Nat, +i: Nat, +p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +s: Nat,
         +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals) ->
  {attempt(n,i,Args{p,q,record,m,v,s},xs,ys,ls) ==
    one(i,xs,v,s,ys,after(n,i,Args{p,q,record,m,v,s},xs,ys,ls)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

def walk(n: Nat, +i: Nat, +p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +s: Nat,
         +xs: List<&2,Nat>, +ys: List<&2,Nat>, +ls: W.Locals,
         lhs: V.Live(n,i,D.part(xs,v,s)), rhs: V.Live(n,i,V.whole(ys))) ->
  {attempt(n,i,Args{p,q,record,m,v,s},xs,ys,ls) ==
    D.pick(V.rest(n,i,D.part(xs,v,s),V.whole(ys)),last(v,ys),K.miss(v)) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(S.Value,attempt(0n,i,Args{p,q,record,m,v,s},xs,ys,ls),one(i,xs,v,s,ys,S.Fault{}),
          step(0n,i,p,q,record,m,v,s,xs,ys,ls)) : {_ == last(v,ys) : S.Value}
      D.stop(i,D.part(xs,v,s),V.whole(ys),last(v,ys),K.miss(v),lhs)
    case 1n+ +k:
      +f : Frame = Args{p,q,record,m,v,s}
      +a = D.part(xs,v,s)
      +b = V.whole(ys)
      +regs = update(f,i,xs,ys,ls)
      +next = attempt(k,1n+i,f,xs,ys,regs)
      %Equal.sym(S.Value,attempt(1n+k,i,f,xs,ys,ls),one(i,xs,v,s,ys,next),step(1n+k,i,p,q,record,m,v,s,xs,ys,ls)) :
        {_ == D.pick(V.rest(1n+k,i,a,b),last(v,ys),K.miss(v)) : S.Value}
      D.advance(k,i,a,b,last(v,ys),K.miss(v),next,V.read(k,i,a,lhs),V.read(k,i,b,rhs),
        x => y => walk(k,1n+i,p,q,record,m,v,s,xs,ys,regs,x,y))

# The locals when control first reaches the loop header.
def initial(+p: Nat, +q: Nat, record: Nat, +v: Nat, +s: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> W.Locals:
  +a = D.part(xs,v,s)
  +data : W.Slot = W.DirectSlice{p,S.count(xs),xs}
  +literal : W.Slot = W.Packed{q,S.count(ys),ys}
  W.SetAt{9n,W.Index{0n,V.size(a)},W.SetAt{5n,M.base(p,a),W.SetAt{10n,W.Length{V.size(a)},W.SetAt{9n,W.Long{0n},
    W.SetAt{8n,literal,W.SetAt{7n,M.slot(p,a),W.SetAt{9n,W.Long{s},W.SetAt{8n,W.Long{v},W.SetAt{7n,data,
    W.SetAt{2n,literal,W.SetAt{1n,W.Mutable{record,0n,cell(v)},W.SetAt{0n,data,W.BaseLocals{}}}}}}}}}}}}}

def first(+p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +s: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> S.Value:
  +n = V.size(D.part(xs,v,s))
  D.pick(Nat.is_eq(n,S.count(ys)),
    attempt(n,0n,Args{p,q,record,m,v,s},xs,ys,initial(p,q,record,v,s,xs,ys)),K.miss(v))

def compared(+p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +s: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>,
             fit: V.Valid(D.part(xs,v,s))) ->
  {first(p,q,record,m,v,s,xs,ys) == D.pick(V.same(D.part(xs,v,s),V.whole(ys)),last(v,ys),K.miss(v)) : S.Value}:
  +a = D.part(xs,v,s)
  +b = V.whole(ys)
  +ls = initial(p,q,record,v,s,xs,ys)
  +hit = attempt(V.size(a),0n,Args{p,q,record,m,v,s},xs,ys,ls)
  D.dispatch(Nat.is_eq(V.size(a),V.size(b)),V.same(a,b),hit,last(v,ys),K.miss(v),t => V.aligned(a,b,t),
    t => D.start(a,b,last(v,ys),K.miss(v),hit,fit,V.valid(ys),Q.identical(V.size(a),V.size(b),t),
      x => y => walk(V.size(a),0n,p,q,record,m,v,s,xs,ys,ls,x,y)))

# The whole function with the cursor held as an open word.
def entry(+p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {W.run(Target.code(),slices(Args{p,q,record,m,v,0n},xs,ys),m) ==
    D.machine(xs,v,S.sum(64n,v,S.count(ys)),first(p,q,record,m,v,S.sum(64n,v,S.count(ys)),xs,ys)) : S.Value}:
  +s = S.sum(64n,v,S.count(ys))
  +n = V.size(D.part(xs,v,s))
  +flow = loop(n,0n,Args{p,q,record,m,v,s},xs,ys,initial(p,q,record,v,s,xs,ys))
  %I.ended(flow,m) :
    {W.run(Target.code(),slices(Args{p,q,record,m,v,0n},xs,ys),m) ==
      D.machine(xs,v,s,D.pick(Nat.is_eq(n,S.count(ys)),finish(_,m),K.miss(v))) : S.Value}
  {==}

# The source under the emitted arithmetic, for any cursor value.
def total(+m: Nat, +v: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> S.Value:
  K.source(S.Modulo{m},xs,v,S.word(S.sum(64n,v,S.count(ys))),ys)

def words(v: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> G.Env:
  G.Bind{2n,S.view(ys),G.Bind{1n,S.word(v),G.Bind{0n,S.view(xs),G.EmptyEnv{}}}}

def source(+m: Nat, +v: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {G.eval(C.tree(),words(v,xs,ys),S.Modulo{m}) == total(m,v,xs,ys) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +s = S.sum(64n,v,S.count(ys))
  +a = K.window(xs,v,S.word(s))
  +b = S.view(ys)
  +env = words(v,xs,ys)
  %E.call(~3n,~(+q => +k => +i => +e => E.proof(~3n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +data => +y => +e => ({==},{==},{==})),p,a,b,env,K.input(True{},xs,v,s)) :
    {G.eval(C.tree(),env,p) == K.body(v,S.word(s),K.beyond(p,S.word(s),xs),_) : S.Value}
  {==}

def exact(+p: Nat, +q: Nat, +record: Nat, +m: Nat, +v: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {W.run(Target.code(),slices(Args{p,q,record,m,v,0n},xs,ys),m) == G.eval(C.tree(),words(v,xs,ys),S.Modulo{m}) : S.Value}:
  +s = S.sum(64n,v,S.count(ys))
  +left = W.run(Target.code(),slices(Args{p,q,record,m,v,0n},xs,ys),m)
  +hit = first(p,q,record,m,v,s,xs,ys)
  %Equal.sym(S.Value,G.eval(C.tree(),words(v,xs,ys),S.Modulo{m}),total(m,v,xs,ys),source(m,v,xs,ys)) :
    {left == _ : S.Value}
  %Equal.sym(S.Value,left,D.machine(xs,v,s,hit),entry(p,q,record,m,v,xs,ys)) : {_ == total(m,v,xs,ys) : S.Value}
  D.result(m,xs,v,s,ys,hit,fit => compared(p,q,record,m,v,s,xs,ys,fit))

def Target.execution(xs,pos,ys,p,q,record,m):
  exact(p,q,record,m,S.bits64(pos),xs,ys)
