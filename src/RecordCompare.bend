import Base
import ./Bounds.bend as A
import ./Iteration.bend as I
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./StaticCompare.bend as C
import ./StaticViews.bend as V
import ./Target.bend as Target
import ./Semantics.bend as S
import ./Wasm.bend as W

# Inlined comparisons of parameter one with a static literal while
# parameter zero is a writable record. The optimizer keeps the packed
# operands and counters in four consecutive locals. The first of them
# depends on the function, and the low temporaries on the comparison.
type Width is Data:
  Six{}
  Seven{}
  Eleven{}
  Thirteen{}

type Phase is Data:
  First{}
  Second{}
  Later{extra: Nat}

type Site is Data:
  At{width: Width, phase: Phase}

def spare(w: Width) -> Nat:
  match w:
    case Six{}: 0n
    case Seven{}: 1n
    case Eleven{}: 5n
    case Thirteen{}: 7n

def width(r: Site) -> Width:
  match r:
    case At{w,p}: w

def phase(r: Site) -> Phase:
  match r:
    case At{w,p}: p

def left(r: Site) -> Nat:
  6n+spare(width(r))

def right(r: Site) -> Nat:
  1n+left(r)

def counter(r: Site) -> Nat:
  2n+left(r)

def limit(r: Site) -> Nat:
  3n+left(r)

def result_at(p: Phase) -> Nat:
  match p:
    case First{}: 0n
    case Second{}: 1n
    case Later{k}: 2n+k

def result(r: Site) -> Nat:
  2n+result_at(phase(r))

# Every written register is at least two. The two parameters therefore
# survive each comparison.
def base_at(p: Phase, high: Nat) -> Nat:
  match p:
    case First{}: high
    case Second{}: 0n
    case Later{k}: 0n

def base(+r: Site) -> Nat:
  2n+base_at(phase(r),2n+spare(width(r)))

def byte_at(p: Phase, +high: Nat) -> Nat:
  match p:
    case First{}: 1n+high
    case Second{}: high
    case Later{k}: 1n

def byte(+r: Site) -> Nat:
  2n+byte_at(phase(r),2n+spare(width(r)))

def set(+r: Site, op: W.Instr, depth: Nat) -> W.Code:
  W.Step{op,W.Step{W.Set{result(r)},W.Step{W.Br{depth},W.End{}}}}

def compare(+r: Site) -> W.Code:
  W.Step{W.Get{byte(r)},W.Step{W.Get{right(r)},W.Step{W.Wrap64{},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Add32{},
  C.resolve(W.Step{W.Eq32{},W.Step{W.BrIf{0n},set(r,W.False32{},4n)}})
  }}}}}}

def increment(+r: Site) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Const64{1n},W.Step{W.Add64{},
  W.Step{W.Set{counter(r)},W.Step{W.Br{0n},W.End{}}}}}}

def ops(+r: Site) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Get{limit(r)},W.Step{W.Ge64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{base(r)},W.Step{W.Get{counter(r)},W.Step{W.Wrap64{},
  W.Step{W.True32{},W.Step{W.Mul32{},W.Step{W.Add32{},
  C.resolve(W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{byte(r)},
    W.Step{W.Get{counter(r)},W.Step{W.Set{left(r)},
    W.Block{W.Block{compare(r),W.End{}},increment(r)}}}}}})
  }}}}}}}}}}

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

def get(+r: Site, tail: W.Code) -> W.Code:
  W.Step{W.Get{result(r)},tail}

def code(+r: Site, image: W.Instr, tail: W.Code) -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Set{left(r)},W.Step{image,W.Step{W.Set{right(r)},
  W.Block{block(r),get(r,tail)}}}}}

# The writable record in parameter zero, at its address.
type Owner is Data:
  Held{address: Nat, initial: W.Slot}

def pointer(o: Owner) -> W.Slot:
  match o:
    case Held{a,f}: W.Mutable{a,0n,f}

# What every later comparison and store needs from the locals.
type Kept is Data:
  Keep{record: W.Slot, text: W.Slot, images: W.Locals}

def kept(+ls: W.Locals) -> Kept:
  Keep{W.get(ls,0n),W.get(ls,1n),W.shared(ls)}

def saved(+o: Owner, x: C.Args, images: W.Locals) -> Kept:
  Keep{pointer(o),C.source(x),images}

def Frame(+o: Owner, x: C.Args, images: W.Locals, ls: W.Locals) -> Type:
  {kept(ls) == saved(o,x,images) : Kept}

def text(k: Kept) -> W.Slot:
  match k:
    case Keep{a,b,c}: b

def statics(k: Kept) -> W.Locals:
  match k:
    case Keep{a,b,c}: c

def run(ls: W.Locals, fields: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Editing{W.Saved{},fields}}

def put(+r: Site, x: W.Slot, y: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{right(r),y,W.SetAt{left(r),x,ls}}

def start(+r: Site, +x: C.Args, ls: W.Locals) -> W.Locals:
  W.SetAt{base(r),C.pointer(x),W.SetAt{limit(r),W.Long{S.count(C.first(x))},
  W.SetAt{counter(r),W.Long{0n},put(r,C.source(x),C.key(x),ls)}}}

# The interpreter refreshes a prefix of the locals at each backedge.
def layer(n: Nat, +top: W.Locals, ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+k:
      +k = k
      W.SetAt{k,W.get(top,k),layer(k,top,ls)}

def registers(+r: Site, +x: C.Args, i: Nat, +ls: W.Locals, owner: W.Slot) -> W.Locals:
  layer(1n+limit(r),W.SetAt{0n,owner,W.SetAt{base(r),C.pointer(x),W.SetAt{limit(r),W.Long{S.count(C.first(x))},
    W.SetAt{counter(r),W.Long{i},W.SetAt{right(r),C.key(x),ls}}}}},ls)

def ready(+r: Site, +o: Owner, +x: C.Args, i: Nat, ls: W.Locals) -> W.Locals:
  registers(r,x,i,ls,pointer(o))

def changed(+r: Site, +o: Owner, +x: C.Args, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{left(r),W.Long{i},W.SetAt{byte(r),W.Small{W.byte(C.first(x),i)},ready(r,o,x,i,ls)}}

def next(+r: Site, +o: Owner, +x: C.Args, +i: Nat, j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Long{j},changed(r,o,x,i,ls)}

def visits(+n: Nat, +body: W.Code, ls: W.Locals, fields: W.Slot, +m: Nat) -> W.Flow:
  first = W.scheduled(n,body,ls,W.Editing{W.Saved{},fields},m)
  W.rounds(n,body,first,m)

def attempt(+r: Site, +o: Owner, x: C.Args, fields: W.Slot, i: Nat, ls: W.Locals, n: Nat, +m: Nat) -> W.Flow:
  turns = visits(n,ops(r),ready(r,o,x,i,ls),fields,m)
  W.leave(W.exec(set(r,W.True32{},0n),W.leave(turns),m))

def answered(+r: Site, b: Bool, ls: W.Locals, fields: W.Slot) -> W.Flow:
  run(W.SetAt{result(r),W.Flag{b},ls},fields)

# The interpreter keeps this sum modulo 2^64 because the bound of a
# counter is only known from a byte view in parameter zero.
def after(+i: Nat) -> Nat:
  S.sum(64n,i,1n)

def pass(done: Bool, l: Bool, t: Bool, same: Bool,
         yes: W.Flow, no: W.Flow, again: W.Flow) -> W.Flow:
  W.Fork{done,yes,W.Fork{True{},W.Fork{l,W.Fork{True{},W.Fork{t,
    W.Fork{same,again,no},W.Trap{}},W.Trap{}},W.Trap{}},W.Trap{}}}

def one(+r: Site, +o: Owner, +x: C.Args, +fields: W.Slot, +i: Nat, +ls: W.Locals, rest: W.Flow) -> W.Flow:
  +xs = C.first(x)
  +ys = C.second(x)
  +n = S.count(xs)
  pass(Nat.is_ge(i,n),Nat.is_lt(i,n),Nat.is_lt(i,S.count(ys)),Nat.is_eq(W.byte(xs,i),W.byte(ys,i)),
    answered(r,True{},ready(r,o,x,i,ls),fields),
    answered(r,False{},changed(r,o,x,i,ls),fields),rest)

def zero(+r: Site, +o: Owner, +x: C.Args, +fields: W.Slot, +i: Nat, +ls: W.Locals, +m: Nat) ->
  {attempt(r,o,x,fields,i,ls,0n,m) == one(r,o,x,fields,i,ls,W.Trap{}) : W.Flow}:
  match r o x:
    case At{Six{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}

def step(+r: Site, +o: Owner, +x: C.Args, +fields: W.Slot, +i: Nat, +ls: W.Locals, +m: Nat, +n: Nat) ->
  {attempt(r,o,x,fields,i,ls,1n+n,m) == one(r,o,x,fields,i,ls,
     attempt(r,o,x,fields,after(i),next(r,o,x,i,after(i),ls),n,m)) : W.Flow}:
  match r o x:
    case At{Six{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},First{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Second{}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Later{k}} Held{a,f} C.Inputs{xs,ys,p,q}: {==}

# A comparison never writes to either parameter.
def refreshed(+o: Owner, +x: C.Args, +images: W.Locals, +ls: W.Locals, ok: Frame(o,x,images,ls)) ->
  {Keep{pointer(o),W.get(ls,1n),W.shared(ls)} == saved(o,x,images) : Kept}:
  +k = saved(o,x,images)
  %Equal.sym(Kept,kept(ls),k,ok) : {Keep{pointer(o),text(_),statics(_)} == k : Kept}
  {==}

def readied(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +ls: W.Locals, +i: Nat,
            ok: Frame(o,x,images,ls)) ->
  Frame(o,x,images,ready(r,o,x,i,ls)):
  match r:
    case At{Six{},p}: refreshed(o,x,images,ls,ok)
    case At{Seven{},p}: refreshed(o,x,images,ls,ok)
    case At{Eleven{},p}: refreshed(o,x,images,ls,ok)
    case At{Thirteen{},p}: refreshed(o,x,images,ls,ok)

def twice(+o: Owner, +x: C.Args, +images: W.Locals, +ls: W.Locals, ok: Frame(o,x,images,ls)) ->
  Frame(o,x,images,ls) & Frame(o,x,images,ls):
  +k = saved(o,x,images)
  %Equal.sym(Kept,kept(ls),k,ok) : {_ == k : Kept} & {_ == k : Kept}
  ({==},{==})

def Found(+r: Site, +o: Owner, x: C.Args, images: W.Locals, fields: W.Slot, value: Bool, f: W.Flow) -> Type:
  &ls: W.Locals -> {f == answered(r,value,ls,fields) : W.Flow} & Frame(o,x,images,ls)

def ended(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +i: Nat,
          ok: Frame(o,x,images,ls), last: Q.After(i,C.first(x),Nil{})) ->
  Found(r,o,x,images,fields,True{},P.path(one(r,o,x,fields,i,ls,W.Trap{}))):
  +n = S.count(C.first(x))
  %Equal.sym(Bool,Nat.is_ge(i,n),True{},I.done(i,C.first(x),last)) :
    Found(r,o,x,images,fields,True{},P.path(pass(_,Nat.is_lt(i,n),Nat.is_lt(i,S.count(C.second(x))),
      Nat.is_eq(W.byte(C.first(x),i),W.byte(C.second(x),i)),
      answered(r,True{},ready(r,o,x,i,ls),fields),answered(r,False{},changed(r,o,x,i,ls),fields),W.Trap{})))
  (ready(r,o,x,i,ls),{==},readied(r,o,x,images,ls,i,ok))

def tested(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +i: Nat,
           +same: Bool, +rest: Bool, +f: W.Flow, ok: Frame(o,x,images,changed(r,o,x,i,ls)),
           tail: Found(r,o,x,images,fields,rest,P.path(f))) ->
  Found(r,o,x,images,fields,Bool.and(same,rest),
    P.path(W.Fork{same,f,answered(r,False{},changed(r,o,x,i,ls),fields)})):
  match same:
    case True{}: tail
    case False{}: (changed(r,o,x,i,ls),{==},ok)

def pair(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +i: Nat,
         +rest: W.Flow, +u: Nat, +a: List<&2,Nat>, +v: Nat, +b: List<&2,Nat>,
         left: I.Read(i,C.first(x),u,a), right: I.Read(i,C.second(x),v,b),
         ok: Frame(o,x,images,changed(r,o,x,i,ls)),
         tail: Q.After(1n+i,C.first(x),a) -> Q.After(1n+i,C.second(x),b) ->
               Found(r,o,x,images,fields,Q.equal(a,b),P.path(rest))) ->
  Found(r,o,x,images,fields,Q.equal(u <> a,v <> b),P.path(one(r,o,x,fields,i,ls,rest))):
  (past,hit,_,h,pa) = left
  (_,inside,_,k,pb) = right
  +n = S.count(C.first(x))
  +m = S.count(C.second(x))
  +s = W.byte(C.first(x),i)
  +t = W.byte(C.second(x),i)
  +yes = answered(r,True{},ready(r,o,x,i,ls),fields)
  +no = answered(r,False{},changed(r,o,x,i,ls),fields)
  +q = Q.equal(u <> a,v <> b)
  %Equal.sym(Bool,Nat.is_ge(i,n),False{},past) :
    Found(r,o,x,images,fields,q,P.path(pass(_,Nat.is_lt(i,n),Nat.is_lt(i,m),Nat.is_eq(s,t),yes,no,rest)))
  %Equal.sym(Bool,Nat.is_lt(i,n),True{},hit) :
    Found(r,o,x,images,fields,q,P.path(pass(False{},_,Nat.is_lt(i,m),Nat.is_eq(s,t),yes,no,rest)))
  %Equal.sym(Bool,Nat.is_lt(i,m),True{},inside) :
    Found(r,o,x,images,fields,q,P.path(pass(False{},True{},_,Nat.is_eq(s,t),yes,no,rest)))
  %Equal.sym(Nat,s,u,h) :
    Found(r,o,x,images,fields,q,P.path(W.Fork{Nat.is_eq(_,t),rest,no}))
  %Equal.sym(Nat,t,v,k) :
    Found(r,o,x,images,fields,q,P.path(W.Fork{Nat.is_eq(u,_),rest,no}))
  tested(r,o,x,images,fields,ls,i,Nat.is_eq(u,v),Q.equal(a,b),rest,ok,tail(pa,pb))

# Every index of a static literal has an exact successor.
def exact(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+k: Bool.and(Nat.is_eq(after(i),1n+i),exact(k,1n+i))

def advance(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +i: Nat, +m: Nat,
            +u: Nat, +a: List<&2,Nat>, +v: Nat, +b: List<&2,Nat>, both: Frame(o,x,images,ls) & Frame(o,x,images,ls),
            count: A.Truth(Nat.is_eq(after(i),1n+i)) & A.Truth(exact(S.count(b),1n+i)),
            lhs: Q.After(i,C.first(x),u <> a), rhs: Q.After(i,C.second(x),v <> b),
            tail: Frame(o,x,images,next(r,o,x,i,1n+i,ls)) -> A.Truth(exact(S.count(b),1n+i)) ->
              Q.After(1n+i,C.first(x),a) -> Q.After(1n+i,C.second(x),b) ->
              Found(r,o,x,images,fields,Q.equal(a,b),
                P.path(attempt(r,o,x,fields,1n+i,next(r,o,x,i,1n+i,ls),S.count(a),m)))) ->
  Found(r,o,x,images,fields,Q.equal(u <> a,v <> b),P.path(attempt(r,o,x,fields,i,ls,1n+S.count(a),m))):
  (here,later) = both
  (succ,more) = count
  +answer = Q.equal(u <> a,v <> b)
  +n = S.count(a)
  +again = attempt(r,o,x,fields,after(i),next(r,o,x,i,after(i),ls),n,m)
  %Equal.sym(W.Flow,attempt(r,o,x,fields,i,ls,1n+n,m),one(r,o,x,fields,i,ls,again),step(r,o,x,fields,i,ls,m,n)) :
    Found(r,o,x,images,fields,answer,P.path(_))
  %Equal.sym(Nat,after(i),1n+i,Q.identical(after(i),1n+i,succ)) :
    Found(r,o,x,images,fields,answer,P.path(one(r,o,x,fields,i,ls,attempt(r,o,x,fields,_,next(r,o,x,i,_,ls),n,m))))
  pair(r,o,x,images,fields,ls,i,attempt(r,o,x,fields,1n+i,next(r,o,x,i,1n+i,ls),n,m),u,a,v,b,
    I.read(i,C.first(x),u,a,lhs),I.read(i,C.second(x),v,b,rhs),readied(r,o,x,images,ls,i,here),
    tail(readied(r,o,x,images,ls,i,later),more))

def walk(a: List<&2,Nat>, b: List<&2,Nat>, +r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot,
         +ls: W.Locals, +i: Nat, +m: Nat, ok: Frame(o,x,images,ls), size: A.Truth(exact(S.count(b),i)),
         eq: A.Truth(Nat.is_eq(S.count(a),S.count(b))),
         lhs: Q.After(i,C.first(x),a), rhs: Q.After(i,C.second(x),b)) ->
  Found(r,o,x,images,fields,Q.equal(a,b),P.path(attempt(r,o,x,fields,i,ls,S.count(a),m))):
  match a b:
    case Nil{} Nil{}:
      %Equal.sym(W.Flow,attempt(r,o,x,fields,i,ls,0n,m),one(r,o,x,fields,i,ls,W.Trap{}),zero(r,o,x,fields,i,ls,m)) :
        Found(r,o,x,images,fields,True{},P.path(_))
      ended(r,o,x,images,fields,ls,i,ok,lhs)
    case Nil{} y <> t:
      match eq:
    case x <> t Nil{}:
      match eq:
    case +u <> +a +v <> +b:
      advance(r,o,x,images,fields,ls,i,m,u,a,v,b,twice(o,x,images,ls,ok),
        Q.split(Nat.is_eq(after(i),1n+i),exact(S.count(b),1n+i),size),lhs,rhs,
        ready => more => left => right =>
          walk(a,b,r,o,x,images,fields,next(r,o,x,i,1n+i,ls),1n+i,m,ready,more,eq,left,right))

def evaluate(+r: Site, x: W.Slot, y: W.Slot, ls: W.Locals, fields: W.Slot, m: Nat) -> W.Flow:
  W.leave(W.exec(block(r),run(put(r,x,y,ls),fields),m))

def decision(+r: Site, +x: C.Args, +fields: W.Slot, ls: W.Locals, equal: W.Flow) -> W.Flow:
  short = answered(r,False{},put(r,C.source(x),C.key(x),ls),fields)
  W.Fork{Nat.is_eq(S.count(C.first(x)),S.count(C.second(x))),equal,short}

def front(+r: Site, +x: C.Args, +fields: W.Slot, +ls: W.Locals, +m: Nat, owner: W.Slot) -> W.Flow:
  turns = visits(S.count(C.first(x)),ops(r),registers(r,x,0n,start(r,x,ls),owner),fields,m)
  decision(r,x,fields,ls,W.leave(W.exec(set(r,W.True32{},0n),W.leave(W.exec(W.End{},turns,m)),m)))

def open_loop(+r: Site, +x: C.Args, +fields: W.Slot, +ls: W.Locals, +m: Nat) ->
  {evaluate(r,C.source(x),C.key(x),ls,fields,m) == front(r,x,fields,ls,m,W.get(ls,0n)) : W.Flow}:
  match r x:
    case At{Six{},First{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Second{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Six{},Later{k}} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},First{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Second{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Seven{},Later{k}} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},First{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Second{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Eleven{},Later{k}} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},First{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Second{}} C.Inputs{xs,ys,p,q}: {==}
    case At{Thirteen{},Later{k}} C.Inputs{xs,ys,p,q}: {==}

def owner(k: Kept) -> W.Slot:
  match k:
    case Keep{a,b,c}: a

def opened(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +m: Nat,
           ok: Frame(o,x,images,ls)) ->
  {evaluate(r,C.source(x),C.key(x),ls,fields,m) ==
    decision(r,x,fields,ls,attempt(r,o,x,fields,0n,start(r,x,ls),S.count(C.first(x)),m)) : W.Flow}:
  +turns = visits(S.count(C.first(x)),ops(r),ready(r,o,x,0n,start(r,x,ls)),fields,m)
  +f = evaluate(r,C.source(x),C.key(x),ls,fields,m)
  %I.ended(turns,m) :
    {f == decision(r,x,fields,ls,W.leave(W.exec(set(r,W.True32{},0n),W.leave(_),m))) : W.Flow}
  %ok : {f == front(r,x,fields,ls,m,owner(_)) : W.Flow}
  open_loop(r,x,fields,ls,m)

def select(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +f: W.Flow,
           +length: Bool, +answer: Bool, aligned: A.Truth(answer) -> A.Truth(length),
           short: Frame(o,x,images,ls), body: A.Truth(length) -> Found(r,o,x,images,fields,answer,P.path(f))) ->
  Found(r,o,x,images,fields,answer,
    P.path(W.Fork{length,f,answered(r,False{},put(r,C.source(x),C.key(x),ls),fields)})):
  match length answer:
    case True{} b: body(Unit{})
    case False{} False{}: (put(r,C.source(x),C.key(x),ls),{==},short)
    case False{} True{}:
      Empty.absurd(Found(r,o,x,images,fields,True{},answered(r,False{},put(r,C.source(x),C.key(x),ls),fields)),
        aligned(Unit{}))

def dispatch(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +m: Nat,
             size: A.Truth(exact(S.count(C.second(x)),0n)),
             first: Frame(o,x,images,ls), rest: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  Found(r,o,x,images,fields,Q.equal(C.first(x),C.second(x)),
    P.path(evaluate(r,C.source(x),C.key(x),ls,fields,m))):
  (short,ok) = rest
  +xs = C.first(x)
  +ys = C.second(x)
  +init = start(r,x,ls)
  +body = attempt(r,o,x,fields,0n,init,S.count(xs),m)
  %Equal.sym(W.Flow,evaluate(r,C.source(x),C.key(x),ls,fields,m),decision(r,x,fields,ls,body),
    opened(r,o,x,images,fields,ls,m,first)) : Found(r,o,x,images,fields,Q.equal(xs,ys),P.path(_))
  select(r,o,x,images,fields,ls,body,Nat.is_eq(S.count(xs),S.count(ys)),Q.equal(xs,ys),
    proof => Q.length(xs,ys,proof),short,
    eq => walk(xs,ys,r,o,x,images,fields,init,0n,m,ok,size,eq,{==},{==}))

def split(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +m: Nat,
          size: A.Truth(exact(S.count(C.second(x)),0n)), both: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  Found(r,o,x,images,fields,Q.equal(C.first(x),C.second(x)),
    P.path(evaluate(r,C.source(x),C.key(x),ls,fields,m))):
  (first,rest) = both
  dispatch(r,o,x,images,fields,ls,m,size,first,twice(o,x,images,ls,rest))

def flag(value: Bool, ls: W.Locals, fields: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{W.Flag{value},W.EmptyStack{}},W.Editing{W.Saved{},fields}}

# The next instructions see the exact answer. The record is unchanged,
# and a later comparison can use the same argument and module bytes.
def Suffix(+o: Owner, x: C.Args, images: W.Locals, +fields: W.Slot, b: Bool, tail: W.Code, m: Nat, f: W.Flow) -> Type:
  &ls: W.Locals -> {P.path(f) == P.path(W.exec(tail,flag(b,ls,fields),m)) : W.Flow} & Frame(o,x,images,ls)

def loaded(+r: Site, z: V.Address, tail: W.Code, ls: W.Locals, fields: W.Slot, m: Nat, arg: W.Slot) -> W.Flow:
  W.exec(W.Step{W.Set{left(r)},W.Step{V.literal(z),W.Step{W.Set{right(r)},
    W.Block{block(r),get(r,tail)}}}},W.push(arg,ls,W.EmptyStack{},W.Editing{W.Saved{},fields}),m)

def literal_loaded(+r: Site, +x: C.Args, tail: W.Code, ls: W.Locals, fields: W.Slot, m: Nat, v: W.Slot) -> W.Flow:
  W.exec(W.Step{W.Set{right(r)},W.Block{block(r),get(r,tail)}},
    W.Run{W.SetAt{left(r),C.source(x),ls},W.Push{v,W.EmptyStack{}},W.Editing{W.Saved{},fields}},m)

def load(+r: Site, +x: C.Args, +z: V.Address, +tail: W.Code, +ls: W.Locals, +fields: W.Slot, +m: Nat) ->
  {loaded(r,z,tail,ls,fields,m,C.source(x)) == literal_loaded(r,x,tail,ls,fields,m,V.read(z,ls)) : W.Flow}:
  match x z:
    case C.Inputs{xs,ys,p,q} V.At{a,b,c,n}: {==}

def stored(+r: Site, +x: C.Args, +tail: W.Code, +ls: W.Locals, +fields: W.Slot, +m: Nat) ->
  {literal_loaded(r,x,tail,ls,fields,m,C.key(x)) ==
   W.exec(get(r,tail),evaluate(r,C.source(x),C.key(x),ls,fields,m),m) : W.Flow}:
  match x:
    case C.Inputs{xs,ys,p,q}: {==}

def open_branch(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +z: V.Address, +tail: W.Code,
                +ls: W.Locals, +fields: W.Slot, +m: Nat, bytes: {V.read(z,images) == C.key(x) : W.Slot},
                both: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  {W.exec(code(r,V.literal(z),tail),run(ls,fields),m) ==
   W.exec(get(r,tail),evaluate(r,C.source(x),C.key(x),ls,fields,m),m) : W.Flow}:
  (first,second) = both
  +k = saved(o,x,images)
  +out = W.exec(get(r,tail),evaluate(r,C.source(x),C.key(x),ls,fields,m),m)
  %Equal.sym(Kept,kept(ls),k,first) : {loaded(r,z,tail,ls,fields,m,text(_)) == out : W.Flow}
  %Equal.sym(W.Flow,loaded(r,z,tail,ls,fields,m,C.source(x)),literal_loaded(r,x,tail,ls,fields,m,V.read(z,ls)),
    load(r,x,z,tail,ls,fields,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,V.read(z,ls),V.read(z,W.shared(ls)),V.known(z,ls)) :
    {literal_loaded(r,x,tail,ls,fields,m,_) == out : W.Flow}
  %Equal.sym(Kept,kept(ls),k,second) : {literal_loaded(r,x,tail,ls,fields,m,V.read(z,statics(_))) == out : W.Flow}
  %Equal.sym(W.Slot,V.read(z,images),C.key(x),bytes) : {literal_loaded(r,x,tail,ls,fields,m,_) == out : W.Flow}
  stored(r,x,tail,ls,fields,m)

def pushed(+r: Site, +b: Bool, +ls: W.Locals, +fields: W.Slot, +tail: W.Code, +m: Nat) ->
  {W.exec(get(r,tail),answered(r,b,ls,fields),m) ==
   W.exec(tail,flag(b,W.SetAt{result(r),W.Flag{b},ls},fields),m) : W.Flow}:
  +i = result(r)
  +out : W.Locals = W.SetAt{i,W.Flag{b},ls}
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},Q.reflexive(i)) :
    {W.exec(tail,W.push(Bool.pick(W.Slot,_,W.Flag{b},W.get(ls,i)),out,W.EmptyStack{},W.Editing{W.Saved{},fields}),m) ==
     W.exec(tail,flag(b,out,fields),m) : W.Flow}
  {==}

def resume(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +b: Bool, +tail: W.Code, +m: Nat,
           +f: W.Flow, proof: Found(r,o,x,images,fields,b,P.path(f))) ->
  Suffix(o,x,images,fields,b,tail,m,W.exec(get(r,tail),f,m)):
  (+ls,done,frame) = proof
  +out : W.Locals = W.SetAt{result(r),W.Flag{b},ls}
  (out,
    %pushed(r,b,ls,fields,tail,m) : {P.path(W.exec(get(r,tail),f,m)) == P.path(_) : W.Flow}
    P.exec(get(r,tail),f,m,answered(r,b,ls,fields),done),
    frame)

def continue(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +z: V.Address,
             +tail: W.Code, +m: Nat, bytes: {V.read(z,images) == C.key(x) : W.Slot},
             size: A.Truth(exact(S.count(C.second(x)),0n)),
             both: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  Suffix(o,x,images,fields,Q.equal(C.first(x),C.second(x)),tail,m,
    W.exec(code(r,V.literal(z),tail),run(ls,fields),m)):
  (first,second) = both
  +f = evaluate(r,C.source(x),C.key(x),ls,fields,m)
  %Equal.sym(W.Flow,W.exec(code(r,V.literal(z),tail),run(ls,fields),m),W.exec(get(r,tail),f,m),
     open_branch(r,o,x,images,z,tail,ls,fields,m,bytes,twice(o,x,images,ls,first))) :
    Suffix(o,x,images,fields,Q.equal(C.first(x),C.second(x)),tail,m,_)
  resume(r,o,x,images,fields,Q.equal(C.first(x),C.second(x)),tail,m,f,
    split(r,o,x,images,fields,ls,m,size,twice(o,x,images,ls,second)))

def execute(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +ls: W.Locals, +z: V.Address,
            +tail: W.Code, +m: Nat, bytes: {V.read(z,images) == C.key(x) : W.Slot},
            size: A.Truth(exact(S.count(C.second(x)),0n)), frame: Frame(o,x,images,ls)) ->
  Suffix(o,x,images,fields,Q.equal(C.first(x),C.second(x)),tail,m,
    W.exec(code(r,V.literal(z),tail),run(ls,fields),m)):
  continue(r,o,x,images,fields,ls,z,tail,m,bytes,size,twice(o,x,images,ls,frame))

# A chain of assignments guarded by such comparisons. An arm which is
# taken stores its value and leaves the chain. Otherwise the next arm
# starts with the same record and argument.
def state(fields: W.Slot) -> W.State:
  W.Editing{W.Saved{},fields}

def Ends(f: W.Flow, out: W.Slot) -> Type:
  &ls: W.Locals -> {P.path(f) == run(ls,out) : W.Flow}

def Leaves(depth: Nat, f: W.Flow, out: W.Slot) -> Type:
  &ls: W.Locals -> {P.path(f) == W.Jump{depth,ls,state(out)} : W.Flow}

def Arm(+o: Owner, x: C.Args, images: W.Locals, fields: W.Slot, out: W.Slot, b: Bool, f: W.Flow) -> Type:
  match b:
    case True{}: Leaves(0n,f,out)
    case False{}: &ls: W.Locals -> {P.path(f) == run(ls,fields) : W.Flow} & Frame(o,x,images,ls)

def Store(+o: Owner, x: C.Args, images: W.Locals, +fields: W.Slot, +body: W.Code, out: W.Slot, +m: Nat) -> Type:
  @+ls: W.Locals -> Frame(o,x,images,ls) -> Leaves(1n,W.exec(body,run(ls,fields),m),out)

def jump(+code: W.Code, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {W.exec(code,W.Jump{d,ls,st},m) == W.Jump{d,ls,st} : W.Flow}:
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

def unless(tail: W.Code) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},tail}}

def follow(+f: W.Flow, +g: W.Flow, +out: W.Slot, eq: {P.path(f) == P.path(g) : W.Flow}, rest: Leaves(1n,g,out)) ->
  Leaves(0n,W.leave(f),out):
  (+ls,done) = rest
  (ls,P.leave(f,W.Jump{1n,ls,state(out)},Equal.trans(W.Flow,P.path(f),P.path(g),W.Jump{1n,ls,state(out)},eq,done)))

def guarded(+o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +out: W.Slot, +body: W.Code, +m: Nat,
            +b: Bool, +f: W.Flow, +ls: W.Locals, store: Store(o,x,images,fields,body,out,m),
            eq: {P.path(f) == P.path(W.exec(unless(body),flag(b,ls,fields),m)) : W.Flow}, frame: Frame(o,x,images,ls)) ->
  Arm(o,x,images,fields,out,b,W.leave(f)):
  match b:
    case True{}:
      +start = run(ls,fields)
      +split : W.Flow = W.Fork{False{},W.Jump{0n,ls,state(fields)},start}
      follow(f,W.exec(body,start,m),out,
        Equal.trans(W.Flow,P.path(f),P.path(W.exec(body,split,m)),P.path(W.exec(body,start,m)),eq,
          P.exec(body,split,m,start,{==})),
        store(ls,frame))
    case False{}:
      +exit : W.Flow = W.Jump{0n,ls,state(fields)}
      +split : W.Flow = W.Fork{True{},exit,run(ls,fields)}
      (ls,P.leave(f,exit,
        Equal.trans(W.Flow,P.path(f),P.path(W.exec(body,split,m)),exit,eq,
          %jump(body,0n,ls,state(fields),m) : {P.path(W.exec(body,split,m)) == P.path(_) : W.Flow}
          P.exec(body,split,m,exit,{==}))),frame)

def settle(+o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +out: W.Slot, +body: W.Code, +m: Nat,
           +b: Bool, +f: W.Flow, store: Store(o,x,images,fields,body,out,m),
           proof: Suffix(o,x,images,fields,b,unless(body),m,f)) ->
  Arm(o,x,images,fields,out,b,W.leave(f)):
  (+ls,eq,frame) = proof
  guarded(o,x,images,fields,out,body,m,b,f,ls,store,eq,frame)

def assign(+r: Site, +o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +out: W.Slot, +ls: W.Locals,
           +z: V.Address, +body: W.Code, +m: Nat, bytes: {V.read(z,images) == C.key(x) : W.Slot},
           size: A.Truth(exact(S.count(C.second(x)),0n)), store: Store(o,x,images,fields,body,out,m),
           frame: Frame(o,x,images,ls)) ->
  Arm(o,x,images,fields,out,Q.equal(C.first(x),C.second(x)),
    W.leave(W.exec(code(r,V.literal(z),unless(body)),run(ls,fields),m))):
  settle(o,x,images,fields,out,body,m,Q.equal(C.first(x),C.second(x)),
    W.exec(code(r,V.literal(z),unless(body)),run(ls,fields),m),store,
    execute(r,o,x,images,fields,ls,z,unless(body),m,bytes,size,frame))

def taken(+rest: W.Code, +m: Nat, +f: W.Flow, +out: W.Slot, arm: Leaves(0n,f,out)) ->
  Ends(W.leave(W.exec(rest,f,m)),out):
  (+ls,eq) = arm
  +exit : W.Flow = W.Jump{0n,ls,state(out)}
  (ls,P.leave(W.exec(rest,f,m),exit,
    %jump(rest,0n,ls,state(out),m) : {P.path(W.exec(rest,f,m)) == P.path(_) : W.Flow}
    P.exec(rest,f,m,exit,eq)))

def skipped(+rest: W.Code, +m: Nat, +f: W.Flow, +g: W.Flow, +out: W.Slot, eq: {P.path(f) == g : W.Flow},
            later: Ends(W.leave(W.exec(rest,g,m)),out)) ->
  Ends(W.leave(W.exec(rest,f,m)),out):
  (+ls,done) = later
  +a = W.exec(rest,f,m)
  +b = W.exec(rest,g,m)
  (ls,Equal.trans(W.Flow,P.path(W.leave(a)),P.path(W.leave(P.path(a))),run(ls,out),P.leaving(a),
    %Equal.sym(W.Flow,P.path(a),P.path(b),P.exec(rest,f,m,g,eq)) : {P.path(W.leave(_)) == run(ls,out) : W.Flow}
    Equal.trans(W.Flow,P.path(W.leave(P.path(b))),P.path(W.leave(b)),run(ls,out),
      Equal.sym(W.Flow,P.path(W.leave(b)),P.path(W.leave(P.path(b))),P.leaving(b)),done)))

def ladder(+o: Owner, +x: C.Args, +images: W.Locals, +fields: W.Slot, +out: W.Slot, +other: W.Slot,
           +rest: W.Code, +m: Nat, +b: Bool, +f: W.Flow, arm: Arm(o,x,images,fields,out,b,f),
           miss: @+ls: W.Locals -> Frame(o,x,images,ls) -> Ends(W.leave(W.exec(rest,run(ls,fields),m)),other)) ->
  Ends(W.leave(W.exec(rest,f,m)),Bool.pick(W.Slot,b,out,other)):
  match b:
    case True{}: taken(rest,m,f,out,arm)
    case False{}:
      (+ls,eq,ok) = arm
      skipped(rest,m,f,run(ls,fields),other,eq,miss(ls,ok))

def nested(+inner: W.Code, +ls: W.Locals, +fields: W.Slot, +out: W.Slot, +m: Nat,
           done: Ends(W.leave(W.exec(inner,run(ls,fields),m)),out)) ->
  Ends(W.leave(W.exec(W.Block{inner,W.End{}},run(ls,fields),m)),out):
  (+end,eq) = done
  +f = W.leave(W.exec(inner,run(ls,fields),m))
  (end,
    %Equal.sym(W.Flow,W.exec(W.End{},f,m),f,I.ended(f,m)) : {P.path(W.leave(_)) == run(end,out) : W.Flow}
    P.leave(f,run(end,out),eq))

def view(+o: Owner, +x: C.Args, +images: W.Locals, +ls: W.Locals, +z: V.Address, +v: W.Slot,
         bytes: {V.read(z,images) == v : W.Slot}, frame: Frame(o,x,images,ls)) -> {V.read(z,ls) == v : W.Slot}:
  %bytes : {V.read(z,ls) == _ : W.Slot}
  %Equal.sym(W.Slot,V.read(z,ls),V.read(z,W.shared(ls)),V.known(z,ls)) : {_ == V.read(z,images) : W.Slot}
  %Equal.sym(Kept,kept(ls),saved(o,x,images),frame) : {V.read(z,statics(_)) == V.read(z,images) : W.Slot}
  {==}

def address(size: W.Instr, tail: W.Code) -> W.Code:
  W.Step{size,W.Call{W.Groups{125n,23n},2n,Target.callee3069(),tail}}

def last(w: Width) -> Nat:
  6n+spare(w)

# Store an integer in one field and leave the chain.
def assignment(+w: Width, size: Nat, at: Nat, value: Nat) -> W.Code:
  W.Step{W.Get{0n},address(W.Small32{size},W.Step{W.Small32{at},W.Step{W.Add32{},address(W.Small32{8n},
  W.Step{W.Set{2n},W.Step{W.Const64{value},W.Step{W.Set{last(w)},W.Step{W.Get{2n},address(W.Small32{8n},
  W.Step{W.Get{last(w)},W.Step{W.Store64{},W.Step{W.Br{1n},W.End{}}}})}}}})}})}

# The inlined diagnostic writes three views to one stream. The status
# byte is stored afterwards in the same record.
def printing(+w: Width, a: V.Address, b: V.Address, +err: W.Immediate) -> W.Code:
  W.Step{V.literal(a),W.Step{W.WriteBytes{err},W.Step{W.Get{last(w)},W.Step{W.WriteBytes{err},
  W.Step{V.literal(b),W.Step{W.WriteBytes{err},W.End{}}}}}}}

def marking(size: Nat, at: Nat) -> W.Code:
  W.Step{W.Get{0n},address(W.Small32{size},W.Step{W.Small32{at},W.Step{W.Add32{},address(W.True32{},
  W.Step{W.Set{2n},W.Step{W.True32{},W.Step{W.Set{3n},W.Step{W.Get{2n},address(W.True32{},
  W.Step{W.Get{3n},W.Step{W.StoreByte{},W.End{}}})}}}})}})}

def rejection(+w: Width, z: V.Address, a: V.Address, b: V.Address, err: W.Immediate, size: Nat, at: Nat) -> W.Code:
  W.Step{V.literal(z),W.Step{W.Set{last(w)},W.Block{printing(w,a,b,err),marking(size,at)}}}

def announced(fields: W.Slot, +err: W.Immediate, a: W.Slot, v: W.Slot, b: W.Slot) -> W.Slot:
  W.written(W.written(W.written(fields,err,a),err,v),err,b)

type Text is Data:
  Bytes{at: Nat, bytes: List<&2,Nat>}

def packed(t: Text) -> W.Slot:
  match t:
    case Bytes{p,xs}: I.packed(p,xs)

def push(v: W.Slot, ls: W.Locals, fields: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},state(fields)}

def print_last(+err: W.Immediate, +tail: W.Code, ls: W.Locals, fields: W.Slot, v: W.Slot, m: Nat) -> W.Flow:
  +m = m
  W.exec(tail,W.leave(W.exec(W.Step{W.WriteBytes{err},W.End{}},push(v,ls,fields),m)),m)

def print_first(+w: Width, +b: V.Address, +err: W.Immediate, +tail: W.Code, ls: W.Locals, fields: W.Slot, v: W.Slot, m: Nat) -> W.Flow:
  +m = m
  W.exec(tail,W.leave(W.exec(W.Step{W.WriteBytes{err},W.Step{W.Get{last(w)},W.Step{W.WriteBytes{err},
    W.Step{V.literal(b),W.Step{W.WriteBytes{err},W.End{}}}}}},push(v,ls,fields),m)),m)

def begin(+w: Width, +a: V.Address, +b: V.Address, +err: W.Immediate, +tail: W.Code, ls: W.Locals, fields: W.Slot, v: W.Slot, m: Nat) -> W.Flow:
  W.exec(W.Step{W.Set{last(w)},W.Block{printing(w,a,b,err),tail}},push(v,ls,fields),m)

def one_view(+w: Width, +a: V.Address, +b: V.Address, +err: W.Immediate, +tail: W.Code, +ls: W.Locals, +fields: W.Slot, +t: Text, +m: Nat) ->
  {begin(w,a,b,err,tail,ls,fields,packed(t),m) ==
   print_first(w,b,err,tail,W.SetAt{last(w),packed(t),ls},fields,V.read(a,ls),m) : W.Flow}:
  match a t:
    case V.At{i,j,k,n} Bytes{p,xs}: {==}

def two_views(+w: Width, +b: V.Address, +err: W.Immediate, +tail: W.Code, +ls: W.Locals, +fields: W.Slot, +t: Text, +u: Text, +m: Nat) ->
  {print_first(w,b,err,tail,W.SetAt{last(w),packed(t),ls},fields,packed(u),m) ==
   print_last(err,tail,W.SetAt{last(w),packed(t),ls},W.written(W.written(fields,err,packed(u)),err,packed(t)),V.read(b,ls),m) : W.Flow}:
  match w b t u:
    case Six{} V.At{i,j,k,n} Bytes{p,xs} Bytes{q,ys}: {==}
    case Seven{} V.At{i,j,k,n} Bytes{p,xs} Bytes{q,ys}: {==}
    case Eleven{} V.At{i,j,k,n} Bytes{p,xs} Bytes{q,ys}: {==}
    case Thirteen{} V.At{i,j,k,n} Bytes{p,xs} Bytes{q,ys}: {==}

def three_views(+err: W.Immediate, +tail: W.Code, +ls: W.Locals, +fields: W.Slot, +t: Text, +m: Nat) ->
  {print_last(err,tail,ls,fields,packed(t),m) == W.exec(tail,run(ls,W.written(fields,err,packed(t))),m) : W.Flow}:
  match t:
    case Bytes{p,xs}: {==}

def reported(+w: Width, +a: V.Address, +b: V.Address, +z: V.Address, +err: W.Immediate, +tail: W.Code, +ls: W.Locals,
             +fields: W.Slot, +t: Text, +u: Text, +v: Text, +m: Nat,
             first: {V.read(z,ls) == packed(t) : W.Slot}, second: {V.read(a,ls) == packed(u) : W.Slot},
             third: {V.read(b,ls) == packed(v) : W.Slot}) ->
  {begin(w,a,b,err,tail,ls,fields,V.read(z,ls),m) ==
   W.exec(tail,run(W.SetAt{last(w),packed(t),ls},announced(fields,err,packed(u),packed(t),packed(v))),m) : W.Flow}:
  +end : W.Locals = W.SetAt{last(w),packed(t),ls}
  +two = W.written(W.written(fields,err,packed(u)),err,packed(t))
  +out = W.exec(tail,run(end,announced(fields,err,packed(u),packed(t),packed(v))),m)
  %Equal.sym(W.Slot,V.read(z,ls),packed(t),first) : {begin(w,a,b,err,tail,ls,fields,_,m) == out : W.Flow}
  %Equal.sym(W.Flow,begin(w,a,b,err,tail,ls,fields,packed(t),m),print_first(w,b,err,tail,end,fields,V.read(a,ls),m),
    one_view(w,a,b,err,tail,ls,fields,t,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,V.read(a,ls),packed(u),second) : {print_first(w,b,err,tail,end,fields,_,m) == out : W.Flow}
  %Equal.sym(W.Flow,print_first(w,b,err,tail,end,fields,packed(u),m),print_last(err,tail,end,two,V.read(b,ls),m),
    two_views(w,b,err,tail,ls,fields,t,u,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Slot,V.read(b,ls),packed(v),third) : {print_last(err,tail,end,two,_,m) == out : W.Flow}
  three_views(err,tail,end,two,v,m)

def Writes(at: Nat, value: W.Slot, wide: Bool, fields: W.Slot, out: W.Slot) -> Type:
  @+ls: W.Locals -> {W.write_current(at,value,wide,ls,W.EmptyStack{},state(fields)) == run(ls,out) : W.Flow}

def marked(+o: Owner, +at: Nat, +ls: W.Locals) -> W.Locals:
  match o:
    case Held{a,f}: W.SetAt{3n,W.Flag{True{}},W.SetAt{2n,W.Mutable{a,at,f},ls}}

def mark_from(size: Nat, at: Nat, ls: W.Locals, fields: W.Slot, m: Nat, v: W.Slot) -> W.Flow:
  W.exec(address(W.Small32{size},W.Step{W.Small32{at},W.Step{W.Add32{},address(W.True32{},
  W.Step{W.Set{2n},W.Step{W.True32{},W.Step{W.Set{3n},W.Step{W.Get{2n},address(W.True32{},
  W.Step{W.Get{3n},W.Step{W.StoreByte{},W.End{}}})}}}})}}),W.push(v,ls,W.EmptyStack{},state(fields)),m)

# The fields lie at or beyond byte 100. Smaller constants can have a
# second reading in the address arithmetic of the interpreter.
def field_at(more: Nat) -> Nat:
  100n+more

def mark_steps(+o: Owner, +size: Nat, +more: Nat, +ls: W.Locals, +fields: W.Slot, +m: Nat) ->
  {P.path(mark_from(size,field_at(more),ls,fields,m,pointer(o))) ==
   P.path(W.exec(W.End{},W.write_current(field_at(more),W.Flag{True{}},False{},marked(o,field_at(more),ls),
     W.EmptyStack{},state(fields)),m)) : W.Flow}:
  match o:
    case Held{a,f}: {==}

def mark(+o: Owner, +x: C.Args, +images: W.Locals, +size: Nat, +more: Nat, +ls: W.Locals, +fields: W.Slot,
         +out: W.Slot, +m: Nat, writes: Writes(field_at(more),W.Flag{True{}},False{},fields,out),
         frame: Frame(o,x,images,ls)) ->
  {P.path(W.exec(marking(size,field_at(more)),run(ls,fields),m)) == run(marked(o,field_at(more),ls),out) : W.Flow}:
  +at = field_at(more)
  +end = marked(o,at,ls)
  %Equal.sym(Kept,kept(ls),saved(o,x,images),frame) : {P.path(mark_from(size,at,ls,fields,m,owner(_))) == run(end,out) : W.Flow}
  +stop = W.exec(W.End{},W.write_current(at,W.Flag{True{}},False{},end,W.EmptyStack{},state(fields)),m)
  %Equal.sym(W.Flow,P.path(mark_from(size,at,ls,fields,m,pointer(o))),P.path(stop),mark_steps(o,size,more,ls,fields,m)) :
    {_ == run(end,out) : W.Flow}
  %Equal.sym(W.Flow,W.write_current(at,W.Flag{True{}},False{},end,W.EmptyStack{},state(fields)),run(end,out),writes(end)) :
    {P.path(W.exec(W.End{},_,m)) == run(end,out) : W.Flow}
  {==}

def assigned(+w: Width, +o: Owner, +at: Nat, +value: Nat, +ls: W.Locals) -> W.Locals:
  match o:
    case Held{a,f}: W.SetAt{last(w),W.Long{value},W.SetAt{2n,W.Mutable{a,at,f},ls}}

def assign_from(+w: Width, size: Nat, at: Nat, value: Nat, ls: W.Locals, fields: W.Slot, m: Nat, v: W.Slot) -> W.Flow:
  W.exec(address(W.Small32{size},W.Step{W.Small32{at},W.Step{W.Add32{},address(W.Small32{8n},
  W.Step{W.Set{2n},W.Step{W.Const64{value},W.Step{W.Set{last(w)},W.Step{W.Get{2n},address(W.Small32{8n},
  W.Step{W.Get{last(w)},W.Step{W.Store64{},W.Step{W.Br{1n},W.End{}}}})}}}})}}),W.push(v,ls,W.EmptyStack{},state(fields)),m)

def assign_steps(+w: Width, +o: Owner, +size: Nat, +more: Nat, +value: Nat, +ls: W.Locals, +fields: W.Slot, +m: Nat) ->
  {P.path(assign_from(w,size,field_at(more),value,ls,fields,m,pointer(o))) ==
   P.path(W.exec(W.Step{W.Br{1n},W.End{}},W.write_current(field_at(more),W.Long{value},True{},
     assigned(w,o,field_at(more),value,ls),W.EmptyStack{},state(fields)),m)) : W.Flow}:
  match w o:
    case Six{} Held{a,f}: {==}
    case Seven{} Held{a,f}: {==}
    case Eleven{} Held{a,f}: {==}
    case Thirteen{} Held{a,f}: {==}

def store(+w: Width, +o: Owner, +x: C.Args, +images: W.Locals, +size: Nat, +more: Nat, +value: Nat,
          +ls: W.Locals, +fields: W.Slot, +out: W.Slot, +m: Nat,
          writes: Writes(field_at(more),W.Long{value},True{},fields,out), frame: Frame(o,x,images,ls)) ->
  Leaves(1n,W.exec(assignment(w,size,field_at(more),value),run(ls,fields),m),out):
  +at = field_at(more)
  +end = assigned(w,o,at,value,ls)
  +exit : W.Flow = W.Jump{1n,end,state(out)}
  +leave : W.Code = W.Step{W.Br{1n},W.End{}}
  (end,
    %Equal.sym(Kept,kept(ls),saved(o,x,images),frame) :
      {P.path(assign_from(w,size,at,value,ls,fields,m,owner(_))) == exit : W.Flow}
    %Equal.sym(W.Flow,P.path(assign_from(w,size,at,value,ls,fields,m,pointer(o))),
      P.path(W.exec(leave,W.write_current(at,W.Long{value},True{},end,W.EmptyStack{},state(fields)),m)),
      assign_steps(w,o,size,more,value,ls,fields,m)) : {_ == exit : W.Flow}
    %Equal.sym(W.Flow,W.write_current(at,W.Long{value},True{},end,W.EmptyStack{},state(fields)),run(end,out),writes(end)) :
      {P.path(W.exec(leave,_,m)) == exit : W.Flow}
    {==})

def opened_text(+w: Width, +z: V.Address, +a: V.Address, +b: V.Address, +err: W.Immediate, +tail: W.Code,
                +ls: W.Locals, +fields: W.Slot, +m: Nat) ->
  {P.path(W.exec(W.Step{V.literal(z),W.Step{W.Set{last(w)},W.Block{printing(w,a,b,err),tail}}},run(ls,fields),m)) ==
   P.path(begin(w,a,b,err,tail,ls,fields,V.read(z,ls),m)) : W.Flow}:
  match z:
    case V.At{i,j,k,n}: {==}

def reject_from(+w: Width, +o: Owner, +x: C.Args, +images: W.Locals, +z: V.Address, +a: V.Address, +b: V.Address,
                +err: W.Immediate, +size: Nat, +more: Nat, +ls: W.Locals, +fields: W.Slot,
                +t: Text, +u: Text, +v: Text, +out: W.Slot, +m: Nat,
                bytes: {V.read(z,images) == packed(t) : W.Slot}, hello: {V.read(a,images) == packed(u) : W.Slot},
                line: {V.read(b,images) == packed(v) : W.Slot},
                writes: Writes(field_at(more),W.Flag{True{}},False{},announced(fields,err,packed(u),packed(t),packed(v)),out),
                p: Frame(o,x,images,ls) & Frame(o,x,images,ls), q: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  Ends(W.leave(W.exec(rejection(w,z,a,b,err,size,field_at(more)),run(ls,fields),m)),out):
  (p0,p1) = p
  (q0,q1) = q
  +tail = marking(size,field_at(more))
  +mid : W.Locals = W.SetAt{last(w),packed(t),ls}
  +told = announced(fields,err,packed(u),packed(t),packed(v))
  +f = W.exec(rejection(w,z,a,b,err,size,field_at(more)),run(ls,fields),m)
  +g = W.exec(tail,run(mid,told),m)
  +end = marked(o,field_at(more),mid)
  (end,P.leave(f,run(end,out),
    Equal.trans(W.Flow,P.path(f),P.path(g),run(end,out),
      %reported(w,a,b,z,err,tail,ls,fields,t,u,v,m,view(o,x,images,ls,z,packed(t),bytes,p0),
         view(o,x,images,ls,a,packed(u),hello,p1),view(o,x,images,ls,b,packed(v),line,q0)) :
        {P.path(f) == P.path(_) : W.Flow}
      opened_text(w,z,a,b,err,tail,ls,fields,m),
      mark(o,x,images,size,more,mid,told,out,m,writes,q1))))

def reject(+w: Width, +o: Owner, +x: C.Args, +images: W.Locals, +z: V.Address, +a: V.Address, +b: V.Address,
           +err: W.Immediate, +size: Nat, +more: Nat, +ls: W.Locals, +fields: W.Slot,
           +t: Text, +u: Text, +v: Text, +out: W.Slot, +m: Nat,
           bytes: {V.read(z,images) == packed(t) : W.Slot}, hello: {V.read(a,images) == packed(u) : W.Slot},
           line: {V.read(b,images) == packed(v) : W.Slot},
           writes: Writes(field_at(more),W.Flag{True{}},False{},announced(fields,err,packed(u),packed(t),packed(v)),out),
           both: Frame(o,x,images,ls) & Frame(o,x,images,ls)) ->
  Ends(W.leave(W.exec(rejection(w,z,a,b,err,size,field_at(more)),run(ls,fields),m)),out):
  (p,q) = both
  reject_from(w,o,x,images,z,a,b,err,size,more,ls,fields,t,u,v,out,m,bytes,hello,line,writes,
    twice(o,x,images,ls,p),twice(o,x,images,ls,q))

def observed(+f: W.Flow, +key: Nat, +out: Nat, +err: Nat) ->
  {W.traced_observe(f,key,out,err) == W.traced_observe(P.path(f),key,out,err) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: observed(yes,key,out,err)
    case W.Fork{False{},yes,no}: observed(no,key,out,err)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

# The whole body leaves its two enclosing blocks with one more branch.
def body(chain: W.Code) -> W.Code:
  W.Block{W.Block{chain,W.Step{W.Br{0n},W.End{}}},W.End{}}

def finish(+f: W.Flow, +fields: W.Slot, +m: Nat, +key: Nat, +out: Nat, +err: Nat,
           done: Ends(W.leave(f),fields)) ->
  {W.traced_observe(W.leave(W.exec(W.Step{W.Br{0n},W.End{}},W.leave(f),m)),key,out,err) ==
   W.traced_snapshot(fields,key,out,err) : S.Value}:
  (+ls,eq) = done
  +exit : W.Code = W.Step{W.Br{0n},W.End{}}
  +g = W.exec(exit,W.leave(f),m)
  +end : W.Flow = W.Jump{0n,ls,state(fields)}
  %Equal.sym(S.Value,W.traced_observe(W.leave(g),key,out,err),W.traced_observe(P.path(W.leave(g)),key,out,err),
    observed(W.leave(g),key,out,err)) : {_ == W.traced_snapshot(fields,key,out,err) : S.Value}
  %Equal.sym(W.Flow,P.path(W.leave(g)),run(ls,fields),P.leave(g,end,P.exec(exit,W.leave(f),m,run(ls,fields),eq))) :
    {W.traced_observe(_,key,out,err) == W.traced_snapshot(fields,key,out,err) : S.Value}
  {==}
