import Base
import ./Bounds.bend as A
import ./Iteration.bend as I
import ./Refine.bend as R
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# The register allocation is a proof parameter. Every instantiation must
# agree with all instructions in the independently quoted caller.
type Site is Data:
  Source{}
  SourceNext{}
  SourceThird{}
  SourceLast{}
  Assert{}
  Parser{}
  ParserNext{}
  ParserThird{}
  ParserFourth{}
  ParserLast{}

def sp(r: Site) -> Nat:
  match r:
    case Source{}: 15n
    case SourceNext{}: 15n
    case SourceThird{}: 15n
    case SourceLast{}: 15n
    case Assert{}: 6n
    case Parser{}: 18n
    case ParserNext{}: 18n
    case ParserThird{}: 18n
    case ParserFourth{}: 18n
    case ParserLast{}: 18n

def program(r: Site) -> Nat:
  match r:
    case Source{}: 16n
    case SourceNext{}: 3n
    case SourceThird{}: 3n
    case SourceLast{}: 3n
    case Assert{}: 7n
    case Parser{}: 19n
    case ParserNext{}: 3n
    case ParserThird{}: 3n
    case ParserFourth{}: 3n
    case ParserLast{}: 3n

def outer(r: Site) -> Nat:
  match r:
    case Source{}: 17n
    case SourceNext{}: 4n
    case SourceThird{}: 4n
    case SourceLast{}: 4n
    case Assert{}: 8n
    case Parser{}: 20n
    case ParserNext{}: 4n
    case ParserThird{}: 4n
    case ParserFourth{}: 4n
    case ParserLast{}: 4n

def scratch(r: Site) -> Nat:
  match r:
    case Source{}: 18n
    case SourceNext{}: 5n
    case SourceThird{}: 5n
    case SourceLast{}: 5n
    case Assert{}: 9n
    case Parser{}: 21n
    case ParserNext{}: 5n
    case ParserThird{}: 5n
    case ParserFourth{}: 5n
    case ParserLast{}: 5n

def temp(r: Site) -> Nat:
  match r:
    case Source{}: 19n
    case SourceNext{}: 16n
    case SourceThird{}: 6n
    case SourceLast{}: 6n
    case Assert{}: 10n
    case Parser{}: 22n
    case ParserNext{}: 19n
    case ParserThird{}: 6n
    case ParserFourth{}: 6n
    case ParserLast{}: 6n

def left(r: Site) -> Nat:
  match r:
    case Source{}: 20n
    case SourceNext{}: 20n
    case SourceThird{}: 20n
    case SourceLast{}: 20n
    case Assert{}: 11n
    case Parser{}: 23n
    case ParserNext{}: 23n
    case ParserThird{}: 23n
    case ParserFourth{}: 23n
    case ParserLast{}: 23n

def counter(r: Site) -> Nat:
  match r:
    case Source{}: 22n
    case SourceNext{}: 22n
    case SourceThird{}: 22n
    case SourceLast{}: 22n
    case Assert{}: 14n
    case Parser{}: 25n
    case ParserNext{}: 25n
    case ParserThird{}: 25n
    case ParserFourth{}: 25n
    case ParserLast{}: 25n

def out(r: Site) -> Nat:
  match r:
    case Source{}: 3n
    case SourceNext{}: 6n
    case SourceThird{}: 9n
    case SourceLast{}: 12n
    case Assert{}: 3n
    case Parser{}: 3n
    case ParserNext{}: 6n
    case ParserThird{}: 9n
    case ParserFourth{}: 12n
    case ParserLast{}: 15n

def empty(r: Site) -> Nat:
  match r:
    case Source{}: 4n
    case SourceNext{}: 7n
    case SourceThird{}: 10n
    case SourceLast{}: 13n
    case Assert{}: 4n
    case Parser{}: 4n
    case ParserNext{}: 7n
    case ParserThird{}: 10n
    case ParserFourth{}: 13n
    case ParserLast{}: 16n

def inner(r: Site) -> Nat:
  match r:
    case Source{}: 4n
    case SourceNext{}: 3n
    case SourceThird{}: 3n
    case SourceLast{}: 3n
    case Assert{}: 4n
    case Parser{}: 4n
    case ParserNext{}: 3n
    case ParserThird{}: 3n
    case ParserFourth{}: 3n
    case ParserLast{}: 3n

def base(r: Site) -> Nat:
  match r:
    case Source{}: 16n
    case SourceNext{}: 5n
    case SourceThird{}: 5n
    case SourceLast{}: 5n
    case Assert{}: 7n
    case Parser{}: 19n
    case ParserNext{}: 5n
    case ParserThird{}: 5n
    case ParserFourth{}: 5n
    case ParserLast{}: 5n

def byte(r: Site) -> Nat:
  match r:
    case Source{}: 18n
    case SourceNext{}: 7n
    case SourceThird{}: 6n
    case SourceLast{}: 6n
    case Assert{}: 9n
    case Parser{}: 21n
    case ParserNext{}: 7n
    case ParserThird{}: 6n
    case ParserFourth{}: 6n
    case ParserLast{}: 6n

def right(r: Site) -> Nat:
  1n+left(r)

def result(r: Site) -> Nat:
  2n+out(r)

def limit(r: Site) -> Nat:
  1n+counter(r)

def set(+r: Site, op: W.Instr, depth: Nat) -> W.Code:
  W.Step{op,W.Step{W.Set{result(r)},W.Step{W.Get{inner(r)},
  W.Step{W.RestoreAliases{},W.Step{W.Br{depth},W.End{}}}}}}

def resolve(tail: W.Code) -> W.Code:
  W.Step{W.True32{},W.Call{W.Groups{125n,23n},2n,Target.callee3069(),W.Step{W.Load8{},tail}}}

def compare(+r: Site) -> W.Code:
  W.Step{W.Get{byte(r)},W.Step{W.Get{right(r)},W.Step{W.Wrap64{},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Add32{},
  resolve(W.Step{W.Eq32{},W.Step{W.BrIf{0n},set(r,W.False32{},4n)}})
  }}}}}}

def increment(+r: Site) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Const64{1n},W.Step{W.Add64{},
  W.Step{W.Set{counter(r)},W.Step{W.Br{0n},W.End{}}}}}}

def loads(+r: Site) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Wrap64{},
  W.Step{W.True32{},W.Step{W.Mul32{},W.Step{W.Add32{},
  resolve(W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{byte(r)},
    W.Step{W.Get{counter(r)},W.Step{W.Set{left(r)},
    W.Block{W.Block{compare(r),W.End{}},increment(r)}}}}}})
  }}}}}

def ops(+r: Site) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Get{limit(r)},W.Step{W.Ge64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{base(r)},loads(r)}}}}}

def check_length(+r: Site) -> W.Code:
  W.Step{W.Get{left(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Get{right(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Eq64{},W.Step{W.BrIf{0n},set(r,W.False32{},1n)}}}}}}}}

def loop(+r: Site) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{counter(r)},W.Step{W.Get{left(r)},
  W.Step{W.Count64{},W.Step{W.Shr64{},W.Step{W.Set{limit(r)},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Set{base(r)},
  W.Block{W.Loop{ops(r),W.End{}},set(r,W.True32{},0n)}
  }}}}}}}}}

def block(+r: Site) -> W.Code:
  W.Block{check_length(r),loop(r)}

# At each backedge the Wasm machine refreshes the prefix through
# the bound. Only the live registers have prescribed values here.
def live(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +j: Nat) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,limit(r)),W.Length{V.size(a)},
  Bool.pick(W.Slot,Nat.is_eq(j,counter(r)),W.Index{i,V.size(a)},
  Bool.pick(W.Slot,Nat.is_eq(j,right(r)),I.packed(M.right(c),ys),
  Bool.pick(W.Slot,Nat.is_eq(j,base(r)),M.base(M.left(c),a),
  Bool.pick(W.Slot,Nat.is_eq(j,inner(r)),W.Flag{False{}},W.get(ls,j))))))

def prefix(n: Nat, +r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+ +j:
      W.SetAt{j,live(r,a,c,ys,i,ls,j),prefix(j,r,a,c,ys,i,ls)}

def ready(+r: Site, a: V.Range, c: M.Context, ys: List<&2,Nat>, i: Nat, ls: W.Locals) -> W.Locals:
  prefix(1n+limit(r),r,a,c,ys,i,ls)

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def attempt(+r: Site, a: V.Range, +c: M.Context, ys: List<&2,Nat>, i: Nat, ls: W.Locals, n: Nat) -> W.Flow:
  +m = M.policy(c)
  step = I.run(n,ops(r),ready(r,a,c,ys,i,ls),m)
  W.leave(W.exec(set(r,W.True32{},0n),W.leave(step),m))

def changed(+r: Site, +a: V.Range, c: M.Context, ys: List<&2,Nat>, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{left(r),W.Index{i,V.size(a)},W.SetAt{byte(r),W.Small{M.load(a,i)},ready(r,a,c,ys,i,ls)}}

def next(+r: Site, +a: V.Range, c: M.Context, ys: List<&2,Nat>, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Index{1n+i,V.size(a)},changed(r,a,c,ys,i,ls)}

def answer(r: Site, b: Bool, ls: W.Locals) -> W.Flow:
  run(W.SetAt{result(r),W.Flag{b},ls})

def pass(+ord: Cmp, l: Bool, t: Bool, same: Bool, yes: W.Flow, no: W.Flow, again: W.Flow) -> W.Flow:
  W.Fork{Cmp.is_ge(ord),yes,W.Fork{True{},W.Fork{l,W.Fork{True{},W.Fork{t,
    W.Fork{same,W.Fork{Cmp.is_lt(ord),again,W.Trap{}},no},W.Trap{}},W.Trap{}},W.Trap{}},W.Trap{}}}

def one(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, rest: W.Flow) -> W.Flow:
  +b = V.whole(ys)
  pass(Nat.cmp(i,V.size(a)),M.physical(a,i),M.physical(b,i),Nat.is_eq(M.load(a,i),M.load(b,i)),
    answer(r,True{},ready(r,a,c,ys,i,ls)),answer(r,False{},changed(r,a,c,ys,i,ls)),rest)

def zero(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) ->
  {attempt(r,a,c,ys,i,ls,0n) == one(r,a,c,ys,i,ls,W.Trap{}) : W.Flow}:
  match r:
    case Source{}: {==}
    case SourceNext{}: {==}
    case SourceThird{}: {==}
    case SourceLast{}: {==}
    case Assert{}: {==}
    case Parser{}: {==}
    case ParserNext{}: {==}
    case ParserThird{}: {==}
    case ParserFourth{}: {==}
    case ParserLast{}: {==}

def step(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +n: Nat) ->
  {attempt(r,a,c,ys,i,ls,1n+n) == one(r,a,c,ys,i,ls,attempt(r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),n)) : W.Flow}:
  match r:
    case Source{}: {==}
    case SourceNext{}: {==}
    case SourceThird{}: {==}
    case SourceLast{}: {==}
    case Assert{}: {==}
    case Parser{}: {==}
    case ParserNext{}: {==}
    case ParserThird{}: {==}
    case ParserFourth{}: {==}
    case ParserLast{}: {==}

# Only these locals and the static image are observable by the suffix.
def frame(+r: Site, +ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.get(ls,outer(r)),W.SetAt{2n,W.get(ls,sp(r)),
  W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),W.shared(ls)}}}}

def kept(+c: M.Context) -> W.Locals:
  +ls = M.saved(c)
  W.SetAt{3n,W.Flag{False{}},W.SetAt{2n,W.Saved{},
  W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),W.shared(ls)}}}}

def Frame(r: Site, +c: M.Context, ls: W.Locals) -> Type:
  {frame(r,ls) == kept(c) : W.Locals}

def Found(+r: Site, c: M.Context, b: Bool, f: W.Flow) -> Type:
  &ls: W.Locals ->
    {f == answer(r,b,ls) : W.Flow} & Frame(r,c,ls)

def stable(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) ->
  {frame(r,ready(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals} &
  {frame(r,changed(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals} &
  {frame(r,next(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals}:
  match r:
    case Source{}: ({==},{==},{==})
    case SourceNext{}: ({==},{==},{==})
    case SourceThird{}: ({==},{==},{==})
    case SourceLast{}: ({==},{==},{==})
    case Assert{}: ({==},{==},{==})
    case Parser{}: ({==},{==},{==})
    case ParserNext{}: ({==},{==},{==})
    case ParserThird{}: ({==},{==},{==})
    case ParserFourth{}: ({==},{==},{==})
    case ParserLast{}: ({==},{==},{==})

def preserve(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
             ok: Frame(r,c,ls)) ->
  Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
  Frame(r,c,next(r,a,c,ys,i,ls)):
  %ok : {frame(r,ready(r,a,c,ys,i,ls)) == _ : W.Locals} &
        {frame(r,changed(r,a,c,ys,i,ls)) == _ : W.Locals} &
        {frame(r,next(r,a,c,ys,i,ls)) == _ : W.Locals}
  stable(r,a,c,ys,i,ls)

def stop(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
         frames: Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
                 Frame(r,c,next(r,a,c,ys,i,ls)), end: V.Live(0n,i,a)) ->
  Found(r,c,True{},P.path(attempt(r,a,c,ys,i,ls,0n))):
  (ready_ok,_,_) = frames
  +b = V.whole(ys)
  +reg = ready(r,a,c,ys,i,ls)
  %Equal.sym(W.Flow,attempt(r,a,c,ys,i,ls,0n),one(r,a,c,ys,i,ls,W.Trap{}),zero(r,a,c,ys,i,ls)) :
    Found(r,c,True{},P.path(_))
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),EQ{},M.done(i,a,end)) :
    Found(r,c,True{},P.path(pass(_,M.physical(a,i),M.physical(b,i),Nat.is_eq(M.load(a,i),M.load(b,i)),
      answer(r,True{},reg),answer(r,False{},changed(r,a,c,ys,i,ls)),W.Trap{})))
  (reg,{==},ready_ok)

def decide(+r: Site, +c: M.Context, +ls: W.Locals, +same: Bool, +rest: Bool, +f: W.Flow,
           ok: Frame(r,c,ls), tail: Found(r,c,rest,P.path(f))) ->
  Found(r,c,Bool.and(same,rest),P.path(W.Fork{same,W.Fork{True{},f,W.Trap{}},answer(r,False{},ls)})):
  match same:
    case True{}: tail
    case False{}: (ls,{==},ok)

def pair(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +n: Nat,
         +f: W.Flow, ok: Frame(r,c,changed(r,a,c,ys,i,ls)), lhs: V.Read(n,i,a), rhs: V.Read(n,i,V.whole(ys)),
         tail: V.Live(n,1n+i,a) -> V.Live(n,1n+i,V.whole(ys)) ->
           Found(r,c,V.rest(n,1n+i,a,V.whole(ys)),P.path(f))) ->
  Found(r,c,V.rest(1n+n,i,a,V.whole(ys)),P.path(one(r,a,c,ys,i,ls,f))):
  (test,l,_,u) = lhs
  (_,t,_,v) = rhs
  +b = V.whole(ys)
  +yes = answer(r,True{},ready(r,a,c,ys,i,ls))
  +no = answer(r,False{},changed(r,a,c,ys,i,ls))
  +x = M.load(a,i)
  +y = M.load(b,i)
  +q = V.rest(1n+n,i,a,b)
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),LT{},test) :
    Found(r,c,q,P.path(pass(_,M.physical(a,i),M.physical(b,i),Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Bool,M.physical(a,i),True{},l) :
    Found(r,c,q,P.path(pass(LT{},_,M.physical(b,i),Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Bool,M.physical(b,i),True{},t) :
    Found(r,c,q,P.path(pass(LT{},True{},_,Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Nat,x,V.byte(a,i),M.byte(V.data(a),V.address(a,i))) :
    Found(r,c,q,P.path(W.Fork{Nat.is_eq(_,y),W.Fork{True{},f,W.Trap{}},no}))
  %Equal.sym(Nat,y,V.byte(b,i),M.byte(V.data(b),V.address(b,i))) :
    Found(r,c,q,P.path(W.Fork{Nat.is_eq(V.byte(a,i),_),W.Fork{True{},f,W.Trap{}},no}))
  decide(r,c,changed(r,a,c,ys,i,ls),Nat.is_eq(V.byte(a,i),V.byte(b,i)),V.rest(n,1n+i,a,b),f,ok,tail(u,v))

def advance(+k: Nat, +r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
            lhs: V.Live(1n+k,i,a), rhs: V.Live(1n+k,i,V.whole(ys)),
            frames: Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
                    Frame(r,c,next(r,a,c,ys,i,ls)),
            tail: Frame(r,c,next(r,a,c,ys,i,ls)) -> V.Live(k,1n+i,a) -> V.Live(k,1n+i,V.whole(ys)) ->
              Found(r,c,V.rest(k,1n+i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),k)))) ->
  Found(r,c,V.rest(1n+k,i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,i,ls,1n+k))):
  (_,hit,again) = frames
  +regs = next(r,a,c,ys,i,ls)
  +f = attempt(r,a,c,ys,1n+i,regs,k)
  %Equal.sym(W.Flow,attempt(r,a,c,ys,i,ls,1n+k),one(r,a,c,ys,i,ls,f),step(r,a,c,ys,i,ls,k)) :
    Found(r,c,V.rest(1n+k,i,a,V.whole(ys)),P.path(_))
  pair(r,a,c,ys,i,ls,k,f,hit,V.read(k,i,a,lhs),V.read(k,i,V.whole(ys),rhs),
    tail(again))

def walk(n: Nat, +r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
         ok: Frame(r,c,ls), lhs: V.Live(n,i,a), rhs: V.Live(n,i,V.whole(ys))) ->
  Found(r,c,V.rest(n,i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,i,ls,n))):
  match n:
    case 0n: stop(r,a,c,ys,i,ls,preserve(r,a,c,ys,i,ls,ok),lhs)
    case 1n+ +k:
      advance(k,r,a,c,ys,i,ls,lhs,rhs,preserve(r,a,c,ys,i,ls,ok),
        again => p => q => walk(k,r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),again,p,q))

def initial(+r: Site, +a: V.Range, c: M.Context, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Index{0n,V.size(a)},W.SetAt{base(r),M.base(M.left(c),a),
    W.SetAt{limit(r),W.Length{V.size(a)},W.SetAt{counter(r),W.Long{0n},ls}}}}

def initialized(+r: Site, +a: V.Range, +c: M.Context, +ls: W.Locals, ok: Frame(r,c,ls)) ->
  Frame(r,c,initial(r,a,c,ls)):
  match r:
    case Source{}: ok
    case SourceNext{}: ok
    case SourceThird{}: ok
    case SourceLast{}: ok
    case Assert{}: ok
    case Parser{}: ok
    case ParserNext{}: ok
    case ParserThird{}: ok
    case ParserFourth{}: ok
    case ParserLast{}: ok

def start(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals, fit: V.Valid(a),
          ok: Frame(r,c,ls), eq: {V.size(a) == V.size(V.whole(ys)) : Nat}) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(attempt(r,a,c,ys,0n,initial(r,a,c,ls),V.size(a)))):
  +b = V.whole(ys)
  +reg = initial(r,a,c,ls)
  +f = P.path(attempt(r,a,c,ys,0n,reg,V.size(a)))
  use : V.Live(V.size(b),0n,b) -> Found(r,c,V.same(a,b),f) =
    %eq : (V.Live(_,0n,b) -> Found(r,c,Q.equal(V.content(a),V.bytes(_,0n,b)),f))
    p => walk(V.size(a),r,a,c,ys,0n,reg,initialized(r,a,c,ls,ok),({==},fit),p)
  use(({==},V.valid(ys)))

def select(+r: Site, +c: M.Context, +ls: W.Locals, +f: W.Flow, +length: Bool, +hit: Bool,
           aligned: A.Truth(hit) -> A.Truth(length), short: Frame(r,c,ls),
           body: A.Truth(length) -> Found(r,c,hit,P.path(f))) ->
  Found(r,c,hit,P.path(W.Fork{length,f,answer(r,False{},ls)})):
  match length hit:
    case True{} b: body(Unit{})
    case False{} False{}: (ls,{==},short)
    case False{} True{}:
      Empty.absurd(Found(r,c,True{},answer(r,False{},ls)),aligned(Unit{}))

def choice(+r: Site, a: V.Range, ys: List<&2,Nat>, ls: W.Locals, f: W.Flow) -> W.Flow:
  W.Fork{Nat.is_eq(V.size(a),S.count(ys)),f,answer(r,False{},ls)}

def compare_bytes(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Flow:
  choice(r,a,ys,ls,attempt(r,a,c,ys,0n,initial(r,a,c,ls),V.size(a)))

def split(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
            fit: V.Valid(a), ok: Frame(r,c,ls) & Frame(r,c,ls)) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(compare_bytes(r,a,c,ys,ls))):
  (short,body) = ok
  +b = V.whole(ys)
  +n = V.size(a)
  +k = V.size(b)
  +f = attempt(r,a,c,ys,0n,initial(r,a,c,ls),n)
  select(r,c,ls,f,Nat.is_eq(n,k),V.same(a,b),u => V.aligned(a,b,u),short,
    q => start(r,a,c,ys,ls,fit,body,Q.identical(n,k,q)))

def checked(+r: Site, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
            fit: V.Valid(a), ok: Frame(r,c,ls)) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(compare_bytes(r,a,c,ys,ls))):
  split(r,a,c,ys,ls,fit,R.duplicate(W.Locals,frame(r,ls),kept(c),ok))
