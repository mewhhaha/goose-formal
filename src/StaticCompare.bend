import Base
import ./Bounds.bend as A
import ./Iteration.bend as I
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Backedge.bend as E

# Register assignments for the three stage comparisons and the nine
# dispatch names. The proof checks each assignment against the actual code.
type Registers is Data:
  Vertex{}
  Fragment{}
  Compute{}
  Parse{}
  Spmd{}
  Other{offset: Nat}

def result(r: Registers) -> Nat:
  match r:
    case Vertex{}: 2n
    case Fragment{}: 3n
    case Compute{}: 4n
    case Parse{}: 6n
    case Spmd{}: 7n
    case Other{n}: 8n+n

def base(r: Registers) -> Nat:
  match r:
    case Vertex{}: 6n
    case Fragment{}: 2n
    case Compute{}: 2n
    case Parse{}: 15n
    case Spmd{}: 6n
    case Other{n}: 6n

def byte(r: Registers) -> Nat:
  match r:
    case Vertex{}: 7n
    case Fragment{}: 6n
    case Compute{}: 3n
    case Parse{}: 16n
    case Spmd{}: 15n
    case Other{n}: 7n

def left(r: Registers) -> Nat:
  match r:
    case Vertex{}: 8n
    case Fragment{}: 8n
    case Compute{}: 8n
    case Parse{}: 2n
    case Spmd{}: 2n
    case Other{n}: 2n

def right(r: Registers) -> Nat:
  1n+left(r)

def counter(r: Registers) -> Nat:
  2n+left(r)

def limit(r: Registers) -> Nat:
  3n+left(r)

def set(+r: Registers, op: W.Instr, depth: Nat) -> W.Code:
  W.Step{op,W.Step{W.Set{result(r)},W.Step{W.Br{depth},W.End{}}}}

def resolve(tail: W.Code) -> W.Code:
  W.Step{W.True32{},W.Call{W.Groups{125n,23n},2n,Target.callee3069(),W.Step{W.Load8{},tail}}}

def compare(+r: Registers) -> W.Code:
  W.Step{W.Get{byte(r)},W.Step{W.Get{right(r)},W.Step{W.Wrap64{},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Add32{},
  resolve(W.Step{W.Eq32{},W.Step{W.BrIf{0n},set(r,W.False32{},4n)}})
  }}}}}}

def increment(+r: Registers) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Const64{1n},W.Step{W.Add64{},
  W.Step{W.Set{counter(r)},W.Step{W.Br{0n},W.End{}}}}}}

def loads(+r: Registers) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Wrap64{},
  W.Step{W.True32{},W.Step{W.Mul32{},W.Step{W.Add32{},
  resolve(W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{byte(r)},
    W.Step{W.Get{counter(r)},W.Step{W.Set{left(r)},
    W.Block{W.Block{compare(r),W.End{}},increment(r)}}}}}})
  }}}}}

def ops(+r: Registers) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Get{limit(r)},W.Step{W.Ge64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{base(r)},loads(r)}}}}}

def check_length(+r: Registers) -> W.Code:
  W.Step{W.Get{left(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Get{right(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Eq64{},W.Step{W.BrIf{0n},set(r,W.False32{},1n)}}}}}}}}

def loop(+r: Registers) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{counter(r)},W.Step{W.Get{left(r)},
  W.Step{W.Count64{},W.Step{W.Shr64{},W.Step{W.Set{limit(r)},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Set{base(r)},
  W.Block{W.Loop{ops(r),W.End{}},set(r,W.True32{},0n)}
  }}}}}}}}}

def block(+r: Registers) -> W.Code:
  W.Block{check_length(r),loop(r)}

def code(+r: Registers, image: W.Instr, tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Set{left(r)},W.Step{image,W.Step{W.Set{right(r)},
  W.Block{block(r),tail}}}}}

type Args is Data:
  Inputs{xs: List<&2,Nat>, ys: List<&2,Nat>, p: Nat, q: Nat}

def first(x: Args) -> List<&2,Nat>:
  match x:
    case Inputs{xs,ys,p,q}: xs

def second(x: Args) -> List<&2,Nat>:
  match x:
    case Inputs{xs,ys,p,q}: ys

def source(x: Args) -> W.Slot:
  match x:
    case Inputs{xs,ys,p,q}: I.packed(p,xs)

def pointer(x: Args) -> W.Slot:
  match x:
    case Inputs{xs,ys,p,q}: W.Pointer{p,xs}

def key(x: Args) -> W.Slot:
  match x:
    case Inputs{xs,ys,p,q}: I.packed(q,ys)

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def put(+r: Registers, x: W.Slot, y: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{right(r),y,W.SetAt{left(r),x,ls}}

def start(+r: Registers, +x: Args, ls: W.Locals) -> W.Locals:
  W.SetAt{base(r),pointer(x),W.SetAt{limit(r),W.Long{S.count(first(x))},
  W.SetAt{counter(r),W.Long{0n},put(r,source(x),key(x),ls)}}}

def registers(+r: Registers, +x: Args, +i: Nat, +ls: W.Locals, arg: W.Slot) -> W.Locals:
  match r:
    case Vertex{}:
      W.SetAt{11n,W.Long{S.count(first(x))},W.SetAt{10n,W.Long{i},W.SetAt{9n,key(x),
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,pointer(x),
      W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}}}}
    case Fragment{}:
      W.SetAt{11n,W.Long{S.count(first(x))},W.SetAt{10n,W.Long{i},W.SetAt{9n,key(x),
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
      W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
      W.SetAt{2n,pointer(x),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}}}}
    case Compute{}:
      W.SetAt{11n,W.Long{S.count(first(x))},W.SetAt{10n,W.Long{i},W.SetAt{9n,key(x),
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
      W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
      W.SetAt{2n,pointer(x),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}}}}
    case Parse{}:
      W.SetAt{15n,W.get(ls,15n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),
      W.SetAt{12n,W.get(ls,12n),W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
      W.SetAt{5n,W.Long{S.count(first(x))},W.SetAt{4n,W.Long{i},W.SetAt{3n,key(x),
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}}}}}}}}
    case Spmd{}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,pointer(x),
      W.SetAt{5n,W.Long{S.count(first(x))},W.SetAt{4n,W.Long{i},W.SetAt{3n,key(x),
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}
    case Other{n}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,pointer(x),
      W.SetAt{5n,W.Long{S.count(first(x))},W.SetAt{4n,W.Long{i},W.SetAt{3n,key(x),
      W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,arg,ls}}}}}}}}}

def ready(r: Registers, +x: Args, i: Nat, ls: W.Locals) -> W.Locals:
  registers(r,x,i,ls,source(x))

def attempt(+r: Registers, x: Args, i: Nat, ls: W.Locals, n: Nat, +m: Nat) -> W.Flow:
  +step = I.run(n,ops(r),ready(r,x,i,ls),m)
  W.leave(W.exec(set(r,W.True32{},0n),W.leave(step),m))

def changed(+r: Registers, +x: Args, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{left(r),W.Long{i},W.SetAt{byte(r),W.Small{W.byte(first(x),i)},ready(r,x,i,ls)}}

def wrong(+r: Registers, x: Args, i: Nat, ls: W.Locals) -> W.Flow:
  run(W.SetAt{result(r),W.Flag{False{}},changed(r,x,i,ls)})

def next(+r: Registers, +x: Args, +i: Nat, j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Long{j},changed(r,x,i,ls)}

def passed(r: Registers, ls: W.Locals) -> W.Flow:
  run(W.SetAt{result(r),W.Flag{True{}},ls})

def pass(done: Bool, l: Bool, t: Bool, same: Bool, more: Bool,
         yes: W.Flow, no: W.Flow, again: W.Flow) -> W.Flow:
  W.Fork{done,yes,W.Fork{True{},W.Fork{l,W.Fork{True{},W.Fork{t,
    W.Fork{same,W.Fork{more,again,W.Trap{}},no},W.Trap{}},W.Trap{}},W.Trap{}},W.Trap{}}}

def one(+r: Registers, +x: Args, +i: Nat, +ls: W.Locals, rest: W.Flow) -> W.Flow:
  +xs = first(x)
  +ys = second(x)
  +n = S.count(xs)
  pass(Nat.is_ge(i,n),Nat.is_lt(i,n),Nat.is_lt(i,S.count(ys)),Nat.is_eq(W.byte(xs,i),W.byte(ys,i)),
    Nat.is_le(Nat.add(i,1n),n),passed(r,ready(r,x,i,ls)),wrong(r,x,i,ls),rest)

# Preserve the high pointer register of the parser dispatch at every backedge.
def Held(r: Registers, x: Args, ls: W.Locals) -> Type:
  match r:
    case Parse{}: {W.get(ls,15n) == pointer(x) : W.Slot}
    case _: Unit

def fetched(+x: Args, +i: Nat, ls: W.Locals, +n: Nat, +m: Nat, ptr: W.Slot) -> W.Flow:
  +ls = ready(Parse{},x,i,ls)
  +s : W.State = W.Plain{W.Saved{}}
  f = W.machine(~W.nested,loads(Parse{}),W.push(ptr,ls,W.EmptyStack{},s),m,0n,0n,0n)
  step = W.rounds(n,ops(Parse{}),W.Fork{Nat.is_ge(i,S.count(first(x))),W.Jump{1n,ls,s},f},m)
  W.leave(W.exec(set(Parse{},W.True32{},0n),W.leave(step),m))

def zero(+r: Registers, +x: Args, +i: Nat, +ls: W.Locals, +m: Nat, held: Held(r,x,ls)) ->
  {attempt(r,x,i,ls,0n,m) == one(r,x,i,ls,W.Trap{}) : W.Flow}:
  match r x:
    case Vertex{} Inputs{xs,ys,p,q}: {==}
    case Fragment{} Inputs{xs,ys,p,q}: {==}
    case Compute{} Inputs{xs,ys,p,q}: {==}
    case Parse{} Inputs{+xs,+ys,+p,+q}:
      +x : Args = Inputs{xs,ys,p,q}
      %Equal.sym(W.Slot,W.get(ls,15n),pointer(x),held) :
        {fetched(x,i,ls,0n,m,_) == one(Parse{},x,i,ls,W.Trap{}) : W.Flow}
      {==}
    case Spmd{} Inputs{xs,ys,p,q}: {==}
    case Other{n} Inputs{xs,ys,p,q}: {==}

def step(+r: Registers, +x: Args, +i: Nat, +ls: W.Locals, +m: Nat, +n: Nat, held: Held(r,x,ls)) ->
  {attempt(r,x,i,ls,1n+n,m) == one(r,x,i,ls,
     attempt(r,x,Nat.add(i,1n),next(r,x,i,Nat.add(i,1n),ls),n,m)) : W.Flow}:
  match r x:
    case Vertex{} Inputs{xs,ys,p,q}: {==}
    case Fragment{} Inputs{xs,ys,p,q}: {==}
    case Compute{} Inputs{xs,ys,p,q}: {==}
    case Parse{} Inputs{+xs,+ys,+p,+q}:
      +x : Args = Inputs{xs,ys,p,q}
      %Equal.sym(W.Slot,W.get(ls,15n),pointer(x),held) :
        {fetched(x,i,ls,1n+n,m,_) == one(Parse{},x,i,ls,attempt(Parse{},x,Nat.add(i,1n),next(Parse{},x,i,Nat.add(i,1n),ls),n,m)) : W.Flow}
      {==}
    case Spmd{} Inputs{xs,ys,p,q}: {==}
    case Other{d} Inputs{xs,ys,p,q}: {==}

def saved(r: Registers, ls: W.Locals) -> W.Slot:
  match r:
    case Vertex{}: W.get(ls,5n)
    case Fragment{}: W.get(ls,5n)
    case Compute{}: W.get(ls,5n)
    case Parse{}: W.Saved{}
    case Spmd{}: W.Saved{}
    case Other{n}: W.Saved{}

def Frame(r: Registers, x: Args, images: W.Locals, +ls: W.Locals) -> Type:
  {W.get(ls,0n) == source(x) : W.Slot} &
  {W.shared(ls) == images : W.Locals} & {saved(r,ls) == W.Saved{} : W.Slot}

def Enter(+r: Registers, +x: Args, images: W.Locals, +ls: W.Locals) -> Type:
  Frame(r,x,images,ls) & Held(r,x,ls)

def three(-A: Type, -x: A, -y: A, p: {x == y : A}) ->
  {x == y : A} & {x == y : A} & {x == y : A}:
  %p : {x == _ : A} & {x == _ : A} & {x == _ : A}
  ({==},{==},{==})

def unchanged(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +j: Nat,
              data: {W.shared(ls) == images : W.Locals} & {W.shared(ls) == images : W.Locals} &
                    {W.shared(ls) == images : W.Locals},
              sp: {saved(r,ls) == W.Saved{} : W.Slot} & {saved(r,ls) == W.Saved{} : W.Slot} &
                  {saved(r,ls) == W.Saved{} : W.Slot}, held: Held(r,x,ls)) ->
  Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
  Enter(r,x,images,next(r,x,i,j,ls)):
  match r:
    case Vertex{}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)
    case Fragment{}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)
    case Compute{}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)
    case Parse{}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)
    case Spmd{}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)
    case Other{n}:
      (a,b,c) = data
      (d,e,f) = sp
      (({==},a,d),({==},b,e),({==},c,f),held)

def preserved(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +j: Nat,
              ok: Frame(r,x,images,ls), held: Held(r,x,ls)) ->
  Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
  Enter(r,x,images,next(r,x,i,j,ls)):
  (_,data,sp) = ok
  unchanged(r,x,images,ls,i,j,three(W.Locals,W.shared(ls),images,data),
    three(W.Slot,saved(r,ls),W.Saved{},sp),held)

def Found(+r: Registers, x: Args, images: W.Locals, value: Bool, f: W.Flow) -> Type:
  &ls: W.Locals ->
    {f == run(W.SetAt{result(r),W.Flag{value},ls}) : W.Flow} & Frame(r,x,images,ls)

def ended(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat,
          ok: Frame(r,x,images,ready(r,x,i,ls)), last: Q.After(i,first(x),Nil{})) ->
  Found(r,x,images,True{},P.path(one(r,x,i,ls,W.Trap{}))):
  +n = S.count(first(x))
  %Equal.sym(Bool,Nat.is_ge(i,n),True{},I.done(i,first(x),last)) :
    Found(r,x,images,True{},P.path(pass(_,Nat.is_lt(i,n),Nat.is_lt(i,S.count(second(x))),
      Nat.is_eq(W.byte(first(x),i),W.byte(second(x),i)),Nat.is_le(Nat.add(i,1n),n),
      passed(r,ready(r,x,i,ls)),wrong(r,x,i,ls),W.Trap{})))
  (ready(r,x,i,ls),{==},ok)

def tested(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +same: Bool,
           +rest: Bool, +f: W.Flow, ok: Frame(r,x,images,changed(r,x,i,ls)),
           tail: Found(r,x,images,rest,P.path(f))) ->
  Found(r,x,images,Bool.and(same,rest),P.path(W.Fork{same,W.Fork{True{},f,W.Trap{}},wrong(r,x,i,ls)})):
  match same:
    case True{}: tail
    case False{}: (changed(r,x,i,ls),{==},ok)

def pair(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +rest: W.Flow,
         +u: Nat, +a: List<&2,Nat>, +v: Nat, +b: List<&2,Nat>,
         left: I.Read(i,first(x),u,a), right: I.Read(i,second(x),v,b),
         ok: Frame(r,x,images,changed(r,x,i,ls)),
         tail: Q.After(1n+i,first(x),a) -> Q.After(1n+i,second(x),b) ->
               Found(r,x,images,Q.equal(a,b),P.path(rest))) ->
  Found(r,x,images,Q.equal(u <> a,v <> b),P.path(one(r,x,i,ls,rest))):
  (past,hit,room,h,pa) = left
  (_,inside,k_unused,k,pb) = right
  +n = S.count(first(x))
  +m = S.count(second(x))
  +s = W.byte(first(x),i)
  +t = W.byte(second(x),i)
  +yes = passed(r,ready(r,x,i,ls))
  +no = wrong(r,x,i,ls)
  +q = Q.equal(u <> a,v <> b)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) :
    Found(r,x,images,q,P.path(pass(Nat.is_ge(i,n),Nat.is_lt(i,n),Nat.is_lt(i,m),Nat.is_eq(s,t),
      Nat.is_le(_,n),yes,no,rest)))
  +space = Nat.is_le(1n+i,n)
  %Equal.sym(Bool,Nat.is_ge(i,n),False{},past) :
    Found(r,x,images,q,P.path(pass(_,Nat.is_lt(i,n),Nat.is_lt(i,m),Nat.is_eq(s,t),space,yes,no,rest)))
  %Equal.sym(Bool,Nat.is_lt(i,n),True{},hit) :
    Found(r,x,images,q,P.path(pass(False{},_,Nat.is_lt(i,m),Nat.is_eq(s,t),space,yes,no,rest)))
  %Equal.sym(Bool,Nat.is_lt(i,m),True{},inside) :
    Found(r,x,images,q,P.path(pass(False{},True{},_,Nat.is_eq(s,t),space,yes,no,rest)))
  %Equal.sym(Bool,space,True{},room) :
    Found(r,x,images,q,P.path(pass(False{},True{},True{},Nat.is_eq(s,t),_,yes,no,rest)))
  %Equal.sym(Nat,s,u,h) :
    Found(r,x,images,q,P.path(W.Fork{Nat.is_eq(_,t),W.Fork{True{},rest,W.Trap{}},no}))
  %Equal.sym(Nat,t,v,k) :
    Found(r,x,images,q,P.path(W.Fork{Nat.is_eq(u,_),W.Fork{True{},rest,W.Trap{}},no}))
  tested(r,x,images,ls,i,Nat.is_eq(u,v),Q.equal(a,b),rest,ok,tail(pa,pb))

def held_twice(+r: Registers, +x: Args, +ls: W.Locals, h: Held(r,x,ls)) ->
  Held(r,x,ls) & Held(r,x,ls):
  match r:
    case Parse{}:
      %h : {W.get(ls,15n) == _ : W.Slot} & {W.get(ls,15n) == _ : W.Slot}
      ({==},{==})
    case Vertex{}: (Unit{},Unit{})
    case Fragment{}: (Unit{},Unit{})
    case Compute{}: (Unit{},Unit{})
    case Spmd{}: (Unit{},Unit{})
    case Other{n}: (Unit{},Unit{})

def frames(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +j: Nat,
           ok: Frame(r,x,images,ls), both: Held(r,x,ls) & Held(r,x,ls)) ->
  Held(r,x,ls) & Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
  Enter(r,x,images,next(r,x,i,j,ls)):
  (first,second) = both
  (first,preserved(r,x,images,ls,i,j,ok,second))

def enter(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +j: Nat,
          ok: Enter(r,x,images,ls)) ->
  Held(r,x,ls) & Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
  Enter(r,x,images,next(r,x,i,j,ls)):
  (frame,held) = ok
  frames(r,x,images,ls,i,j,frame,held_twice(r,x,ls,held))

def stop(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +m: Nat,
         proof: Held(r,x,ls) & Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
                 Enter(r,x,images,next(r,x,i,1n+i,ls)),
         last: Q.After(i,first(x),Nil{})) ->
  Found(r,x,images,True{},P.path(attempt(r,x,i,ls,0n,m))):
  (held,ok,_,_) = proof
  %Equal.sym(W.Flow,attempt(r,x,i,ls,0n,m),one(r,x,i,ls,W.Trap{}),zero(r,x,i,ls,m,held)) :
    Found(r,x,images,True{},P.path(_))
  ended(r,x,images,ls,i,ok,last)

def advance(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +i: Nat, +m: Nat,
            +u: Nat, +a: List<&2,Nat>, +v: Nat, +b: List<&2,Nat>,
            proof: Held(r,x,ls) & Frame(r,x,images,ready(r,x,i,ls)) & Frame(r,x,images,changed(r,x,i,ls)) &
                   Enter(r,x,images,next(r,x,i,1n+i,ls)),
            lhs: Q.After(i,first(x),u <> a), rhs: Q.After(i,second(x),v <> b),
            tail: Enter(r,x,images,next(r,x,i,1n+i,ls)) -> Q.After(1n+i,first(x),a) -> Q.After(1n+i,second(x),b) ->
              Found(r,x,images,Q.equal(a,b),P.path(attempt(r,x,1n+i,next(r,x,i,1n+i,ls),S.count(a),m)))) ->
  Found(r,x,images,Q.equal(u <> a,v <> b),P.path(attempt(r,x,i,ls,1n+S.count(a),m))):
  (held,_,changed,next_ok) = proof
  +answer = Q.equal(u <> a,v <> b)
  +n = S.count(a)
  +j = Nat.add(i,1n)
  +later = attempt(r,x,j,next(r,x,i,j,ls),n,m)
  %Equal.sym(W.Flow,attempt(r,x,i,ls,1n+n,m),one(r,x,i,ls,later),step(r,x,i,ls,m,n,held)) :
    Found(r,x,images,answer,P.path(_))
  %Equal.sym(Nat,j,1n+i,A.swap(i,1n)) :
    Found(r,x,images,answer,P.path(one(r,x,i,ls,attempt(r,x,_,next(r,x,i,_,ls),n,m))))
  pair(r,x,images,ls,i,attempt(r,x,1n+i,next(r,x,i,1n+i,ls),n,m),u,a,v,b,
    I.read(i,first(x),u,a,lhs),I.read(i,second(x),v,b,rhs),changed,tail(next_ok))

def walk(a: List<&2,Nat>, b: List<&2,Nat>, +r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals,
         +i: Nat, +m: Nat, ok: Enter(r,x,images,ls), eq: A.Truth(Nat.is_eq(S.count(a),S.count(b))),
         lhs: Q.After(i,first(x),a), rhs: Q.After(i,second(x),b)) ->
  Found(r,x,images,Q.equal(a,b),P.path(attempt(r,x,i,ls,S.count(a),m))):
  match a b:
    case Nil{} Nil{}:
      stop(r,x,images,ls,i,m,enter(r,x,images,ls,i,1n+i,ok),lhs)
    case Nil{} y <> t:
      match eq:
    case x <> t Nil{}:
      match eq:
    case +u <> +a +v <> +b:
      advance(r,x,images,ls,i,m,u,a,v,b,enter(r,x,images,ls,i,1n+i,ok),lhs,rhs,
        ready => left => right => walk(a,b,r,x,images,next(r,x,i,1n+i,ls),1n+i,m,ready,eq,left,right))

def evaluate(+r: Registers, x: W.Slot, y: W.Slot, ls: W.Locals, m: Nat) -> W.Flow:
  W.leave(W.exec(block(r),run(put(r,x,y,ls)),m))

def decision(+r: Registers, +x: Args, ls: W.Locals, cmp: W.Flow) -> W.Flow:
  +n = S.count(first(x))
  +k = S.count(second(x))
  short = run(W.SetAt{result(r),W.Flag{False{}},put(r,source(x),key(x),ls)})
  W.Fork{Nat.is_eq(n,k),cmp,short}

def front(+r: Registers, +x: Args, +ls: W.Locals, +m: Nat, arg: W.Slot) -> W.Flow:
  regs = registers(r,x,0n,start(r,x,ls),arg)
  body = I.run(S.count(first(x)),ops(r),regs,m)
  decision(r,x,ls,W.leave(W.exec(set(r,W.True32{},0n),W.leave(W.exec(W.End{},body,m)),m)))

def open_loop(+r: Registers, +x: Args, +ls: W.Locals, +m: Nat) ->
  {evaluate(r,source(x),key(x),ls,m) == front(r,x,ls,m,W.get(ls,0n)) : W.Flow}:
  match r x:
    case Vertex{} Inputs{xs,ys,p,q}: {==}
    case Fragment{} Inputs{xs,ys,p,q}: {==}
    case Compute{} Inputs{xs,ys,p,q}: {==}
    case Parse{} Inputs{xs,ys,p,q}: {==}
    case Spmd{} Inputs{xs,ys,p,q}: {==}
    case Other{n} Inputs{xs,ys,p,q}: {==}

def opened(+r: Registers, +x: Args, +ls: W.Locals, +m: Nat, arg: {W.get(ls,0n) == source(x) : W.Slot}) ->
  {evaluate(r,source(x),key(x),ls,m) ==
    decision(r,x,ls,attempt(r,x,0n,start(r,x,ls),S.count(first(x)),m)) : W.Flow}:
  +body = I.run(S.count(first(x)),ops(r),ready(r,x,0n,start(r,x,ls)),m)
  %I.ended(body,m) :
    {evaluate(r,source(x),key(x),ls,m) ==
     decision(r,x,ls,W.leave(W.exec(set(r,W.True32{},0n),W.leave(_),m))) : W.Flow}
  %arg : {evaluate(r,source(x),key(x),ls,m) == front(r,x,ls,m,_) : W.Flow}
  open_loop(r,x,ls,m)

def start_frames(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals,
               a: {W.get(ls,0n) == source(x) : W.Slot} & {W.get(ls,0n) == source(x) : W.Slot} &
                  {W.get(ls,0n) == source(x) : W.Slot},
               b: {W.shared(ls) == images : W.Locals} & {W.shared(ls) == images : W.Locals} &
                  {W.shared(ls) == images : W.Locals},
               c: {saved(r,ls) == W.Saved{} : W.Slot} & {saved(r,ls) == W.Saved{} : W.Slot} &
                  {saved(r,ls) == W.Saved{} : W.Slot}) ->
  {W.get(ls,0n) == source(x) : W.Slot} &
  Frame(r,x,images,put(r,source(x),key(x),ls)) & Enter(r,x,images,start(r,x,ls)):
  match r:
    case Vertex{}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),Unit{})
    case Fragment{}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),Unit{})
    case Compute{}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),Unit{})
    case Parse{}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),{==})
    case Spmd{}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),Unit{})
    case Other{n}:
      (p,q,s) = a
      (u,v,_) = b
      (i,j,_) = c
      (p,(q,u,i),(s,v,j),Unit{})

def select(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +f: W.Flow,
           +length: Bool, +answer: Bool, aligned: A.Truth(answer) -> A.Truth(length),
           short: Frame(r,x,images,put(r,source(x),key(x),ls)),
           body: A.Truth(length) -> Found(r,x,images,answer,P.path(f))) ->
  Found(r,x,images,answer,P.path(W.Fork{length,f,run(W.SetAt{result(r),W.Flag{False{}},put(r,source(x),key(x),ls)})})):
  match length answer:
    case True{} b: body(Unit{})
    case False{} False{}: (put(r,source(x),key(x),ls),{==},short)
    case False{} True{}:
      Empty.absurd(Found(r,x,images,True{},run(W.SetAt{result(r),W.Flag{False{}},put(r,source(x),key(x),ls)})),
        aligned(Unit{}))

def dispatch(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +m: Nat,
             evidence: {W.get(ls,0n) == source(x) : W.Slot} &
               Frame(r,x,images,put(r,source(x),key(x),ls)) & Enter(r,x,images,start(r,x,ls))) ->
  Found(r,x,images,Q.equal(first(x),second(x)),P.path(evaluate(r,source(x),key(x),ls,m))):
  (arg,short,ok) = evidence
  +xs = first(x)
  +ys = second(x)
  +init = start(r,x,ls)
  +body = attempt(r,x,0n,init,S.count(xs),m)
  %Equal.sym(W.Flow,evaluate(r,source(x),key(x),ls,m),decision(r,x,ls,body),opened(r,x,ls,m,arg)) :
    Found(r,x,images,Q.equal(xs,ys),P.path(_))
  select(r,x,images,ls,body,Nat.is_eq(S.count(xs),S.count(ys)),Q.equal(xs,ys),
    proof => Q.length(xs,ys,proof),short,
    eq => walk(xs,ys,r,x,images,init,0n,m,ok,eq,{==},{==}))

def match_bytes(+r: Registers, +x: Args, +images: W.Locals, +ls: W.Locals, +m: Nat,
             frame: Frame(r,x,images,ls)) ->
  Found(r,x,images,Q.equal(first(x),second(x)),P.path(evaluate(r,source(x),key(x),ls,m))):
  (arg,data,sp) = frame
  dispatch(r,x,images,ls,m,start_frames(r,x,images,ls,three(W.Slot,W.get(ls,0n),source(x),arg),
    three(W.Locals,W.shared(ls),images,data),three(W.Slot,saved(r,ls),W.Saved{},sp)))
