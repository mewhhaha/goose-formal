import Base
import ./Iteration.bend as I
import ./Refine.bend as R
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./StaticViews.bend as F
import ./Token.bend as T
import ./Window.bend as V
import ./TokenCall.bend as C
import ./TokenLoop.bend as L
import ./TokenSite.bend as D
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./WindowMachine.bend as M

def get(r: L.Site, tail: W.Code) -> W.Code:
  W.Step{W.Get{L.out(L.Flat{r})},tail}

def stored(+r: L.Site, tail: W.Code) -> W.Code:
  D.ops([W.Set{L.right(L.Flat{r})},W.ReadAliases{},W.Set{L.outer(L.Flat{r})}],W.Block{D.body(L.Flat{r}),get(r,tail)})

def key(+r: L.Site, z: F.Address, tail: W.Code) -> W.Code:
  W.Step{W.Set{L.left(L.Flat{r})},W.Step{F.literal(z),stored(r,tail)}}

def load(+r: L.Site, after: W.Code) -> W.Code:
  D.ops([W.Get{0n},W.Set{L.program(L.Flat{r})},W.Get{1n}],after)

def direct(+r: L.Site, z: F.Address, tail: W.Code) -> W.Code:
  load(r,key(r,z,tail))

def first(+r: L.Site, after: W.Code, ls: W.Locals, m: Nat, v: W.Slot) -> W.Flow:
  W.exec(D.ops([W.Set{L.program(L.Flat{r})},W.Get{1n}],after),W.push(v,ls,W.EmptyStack{},W.Plain{W.Saved{}}),m)

def assigned(r: L.Site, x: C.Input, c: M.Context, ls: W.Locals) -> W.Locals:
  W.SetAt{L.program(L.Flat{r}),C.program(x,c),ls}

def second(r: L.Site, x: C.Input, +c: M.Context, after: W.Code, ls: W.Locals, v: W.Slot) -> W.Flow:
  W.exec(after,W.push(v,assigned(r,x,c,ls),W.EmptyStack{},W.Plain{W.Saved{}}),M.policy(c))

def parameters(+r: L.Site, +x: C.Input, +c: M.Context, +after: W.Code, +ls: W.Locals) ->
  {first(r,after,ls,M.policy(c),C.program(x,c)) == second(r,x,c,after,ls,W.get(ls,1n)) : W.Flow}:
  match r:
    case L.Source{}: {==}
    case L.SourceNext{}: {==}
    case L.SourceThird{}: {==}
    case L.SourceLast{}: {==}
    case L.Assert{}: {==}
    case L.Parser{}: {==}
    case L.ParserNext{}: {==}
    case L.ParserThird{}: {==}
    case L.ParserFourth{}: {==}
    case L.ParserLast{}: {==}

def start(+r: L.Site, +x: C.Input, +c: M.Context, +after: W.Code, +ls: W.Locals, +v: W.Slot,
          program: {W.get(ls,0n) == C.program(x,c) : W.Slot}, id: {W.get(ls,1n) == v : W.Slot}) ->
  {W.exec(load(r,after),L.run(ls),M.policy(c)) == second(r,x,c,after,ls,v) : W.Flow}:
  %id : {W.exec(load(r,after),L.run(ls),M.policy(c)) == second(r,x,c,after,ls,_) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),C.program(x,c),program) :
    {first(r,after,ls,M.policy(c),_) == second(r,x,c,after,ls,W.get(ls,1n)) : W.Flow}
  parameters(r,x,c,after,ls)

def image(+r: L.Site, +x: C.Input, +c: M.Context, +tail: W.Code, +ls: W.Locals, v: W.Slot) -> W.Flow:
  regs : W.Locals = W.SetAt{L.left(L.Flat{r}),W.Long{C.id(x)},assigned(r,x,c,ls)}
  W.exec(stored(r,tail),W.Run{regs,W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}},M.policy(c))

def literal(+r: L.Site, +x: C.Input, +c: M.Context, +z: F.Address, +tail: W.Code, +ls: W.Locals) ->
  {second(r,x,c,key(r,z,tail),ls,W.Long{C.id(x)}) == image(r,x,c,tail,ls,F.read(z,ls)) : W.Flow}:
  match z:
    case F.At{a,b,d,n}: {==}

def view(+r: L.Site, +x: C.Input, +c: M.Context, +ys: List<&2,Nat>, +z: F.Address, +tail: W.Code, +ls: W.Locals,
         ok: {F.read(z,ls) == I.packed(M.right(c),ys) : W.Slot}) ->
  {second(r,x,c,key(r,z,tail),ls,W.Long{C.id(x)}) ==
   W.exec(get(r,tail),C.evaluate(L.Flat{r},x,c,ys,ls),M.policy(c)) : W.Flow}:
  %ok : {second(r,x,c,key(r,z,tail),ls,W.Long{C.id(x)}) == image(r,x,c,tail,ls,_) : W.Flow}
  literal(r,x,c,z,tail,ls)

def same(+sp: Nat, +base: W.Locals, +ls: W.Locals, +i: Nat, ok: C.Held(sp,base,ls)) ->
  {W.get(C.preserved(sp,ls),i) == W.get(C.expected(base),i) : W.Slot}:
  %ok : {W.get(C.preserved(sp,ls),i) == W.get(_,i) : W.Slot}
  {==}

def parameter(+sp: Nat, +base: W.Locals, +ls: W.Locals, +i: Nat, +v: W.Slot, ok: C.Held(sp,base,ls),
              arg: {W.get(C.expected(base),i) == v : W.Slot}) ->
  {W.get(C.preserved(sp,ls),i) == v : W.Slot}:
  %arg : {W.get(C.preserved(sp,ls),i) == _ : W.Slot}
  same(sp,base,ls,i,ok)

def globals(+sp: Nat, +base: W.Locals, +ls: W.Locals, ok: C.Held(sp,base,ls)) ->
  {W.shared(ls) == W.shared(base) : W.Locals}:
  %ok : {W.shared(ls) == C.smaller(C.smaller(C.smaller(_))) : W.Locals}
  {==}

def more(+sp: Nat, +base: W.Locals, +ls: W.Locals, ok: C.Held(sp,base,ls)) ->
  C.Held(sp,base,ls) & C.Held(sp,base,ls) & C.Held(sp,base,ls) & C.Held(sp,base,ls):
  %ok : {C.preserved(sp,ls) == _ : W.Locals} & {C.preserved(sp,ls) == _ : W.Locals} &
        {C.preserved(sp,ls) == _ : W.Locals} & {C.preserved(sp,ls) == _ : W.Locals}
  ({==},{==},{==},{==})

def Suffix(+sp: Nat, +base: W.Locals, +value: S.Value, +tail: W.Code, +m: Nat, +f: W.Flow) -> Type:
  match value:
    case S.Good{S.Bit{b}}:
      &ls: W.Locals -> {P.path(f) == P.path(W.exec(tail,F.flag(b,ls),m)) : W.Flow} & C.Held(sp,base,ls)
    case S.Fault{}: {P.path(f) == W.Trap{} : W.Flow}
    case _: Empty

def preserved(+r: L.Site, +base: W.Locals, +b: Bool, +ls: W.Locals, ok: C.Held(L.sp(L.Flat{r}),base,ls)) ->
  C.Held(L.sp(L.Flat{r}),base,C.cell(L.Flat{r},b,ls)):
  match r:
    case L.Source{}: ok
    case L.SourceNext{}: ok
    case L.SourceThird{}: ok
    case L.SourceLast{}: ok
    case L.Assert{}: ok
    case L.Parser{}: ok
    case L.ParserNext{}: ok
    case L.ParserThird{}: ok
    case L.ParserFourth{}: ok
    case L.ParserLast{}: ok

def pushed(+r: L.Site, +b: Bool, +ls: W.Locals, +tail: W.Code, +m: Nat) ->
  {W.exec(get(r,tail),L.run(C.cell(L.Flat{r},b,ls)),m) == W.exec(tail,F.flag(b,C.cell(L.Flat{r},b,ls)),m) : W.Flow}:
  match r:
    case L.Source{}: {==}
    case L.SourceNext{}: {==}
    case L.SourceThird{}: {==}
    case L.SourceLast{}: {==}
    case L.Assert{}: {==}
    case L.Parser{}: {==}
    case L.ParserNext{}: {==}
    case L.ParserThird{}: {==}
    case L.ParserFourth{}: {==}
    case L.ParserLast{}: {==}

def resume(+r: L.Site, +c: M.Context, +ok: Bool, +b: Bool, +tail: W.Code, +f: W.Flow,
           result: C.Returned(L.Flat{r},c,S.within(ok,S.bit(b)),P.path(f))) ->
  Suffix(L.sp(L.Flat{r}),M.saved(c),S.within(ok,S.bit(b)),tail,M.policy(c),W.exec(get(r,tail),f,M.policy(c))):
  match ok:
    case True{}:
      (+ls,done,frame) = result
      +out = C.cell(L.Flat{r},b,ls)
      +m = M.policy(c)
      (out,
        %pushed(r,b,ls,tail,m) :
          {P.path(W.exec(get(r,tail),f,m)) == P.path(_) : W.Flow}
        P.exec(get(r,tail),f,m,L.run(out),done),
        preserved(r,M.saved(c),b,ls,frame))
    case False{}:
      P.exec(get(r,tail),f,M.policy(c),W.Trap{},result)

def valid(+x: C.Input) -> Bool:
  T.valid(C.data(x),C.rows(x),C.id(x))

def hit(+x: C.Input, ys: List<&2,Nat>) -> Bool:
  V.same(X.selected(C.data(x),C.rows(x),C.id(x)),V.whole(ys))

def input(+r: L.Site, +x: C.Input, +c: M.Context, +y: Nat, +ys: List<&2,Nat>, +z: F.Address,
          +tail: W.Code, +ls: W.Locals, program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
          id: {W.get(M.saved(c),1n) == W.Long{C.id(x)} : W.Slot},
          image: {F.read(z,W.shared(M.saved(c))) == I.packed(M.right(c),y <> ys) : W.Slot},
          ok: C.Held(L.sp(L.Flat{r}),M.saved(c),ls) & C.Held(L.sp(L.Flat{r}),M.saved(c),ls) &
              C.Held(L.sp(L.Flat{r}),M.saved(c),ls) & C.Held(L.sp(L.Flat{r}),M.saved(c),ls)) ->
  Suffix(L.sp(L.Flat{r}),M.saved(c),X.same(C.data(x),C.rows(x),C.id(x),y <> ys),tail,M.policy(c),
         W.exec(direct(r,z,tail),L.run(ls),M.policy(c))):
  (a,b,d,e) = ok
  +key_bytes : List<&2,Nat> = y <> ys
  +v : W.Slot = W.Long{C.id(x)}
  +value = X.same(C.data(x),C.rows(x),C.id(x),key_bytes)
  +base = M.saved(c)
  +m = M.policy(c)
  +sp = L.sp(L.Flat{r})
  +code = key(r,z,tail)
  +f = C.evaluate(L.Flat{r},x,c,key_bytes,ls)
  %Equal.sym(W.Flow,W.exec(direct(r,z,tail),L.run(ls),m),second(r,x,c,code,ls,v),
      start(r,x,c,code,ls,v,parameter(sp,base,ls,0n,C.program(x,c),a,program),parameter(sp,base,ls,1n,v,b,id))) :
    Suffix(sp,base,value,tail,m,_)
  %Equal.sym(W.Flow,second(r,x,c,code,ls,v),W.exec(get(r,tail),f,m),
      view(r,x,c,key_bytes,z,tail,ls,F.bind(z,ls,W.shared(base),I.packed(M.right(c),key_bytes),
        globals(sp,base,ls,d),image))) :
    Suffix(sp,base,value,tail,m,_)
  resume(r,c,valid(x),hit(x,key_bytes),tail,f,C.execute(L.Flat{r},x,c,y,ys,ls,e))

# Keep a large continuation suspended while instantiating the projections
# of the call context. Only the leading token check runs in this lemma.
def apply(+r: L.Site, +x: C.Input, +p: Nat, +q: Nat, +m: Nat, +base: W.Locals,
          +y: Nat, +ys: List<&2,Nat>, +z: F.Address, +tail: W.Code, +ls: W.Locals,
          program: {W.get(base,0n) == C.program(x,M.State{p,q,m,base}) : W.Slot},
          id: {W.get(base,1n) == W.Long{C.id(x)} : W.Slot},
          bytes: {F.read(z,W.shared(base)) == I.packed(q,y <> ys) : W.Slot},
          ok: C.Held(L.sp(L.Flat{r}),base,ls)) ->
  Suffix(L.sp(L.Flat{r}),base,S.within(valid(x),S.bit(hit(x,y <> ys))),tail,m,
         W.exec(direct(r,z,tail),L.run(ls),m)):
  input(r,x,M.State{p,q,m,base},y,ys,z,tail,ls,program,id,bytes,more(L.sp(L.Flat{r}),base,ls,ok))

# Short circuit on the path actually reached. A bad span is fatal
# before the next comparison, including for the final alternative.
def either(body: W.Code, tail: W.Code) -> W.Code:
  W.If32{W.Step{W.True32{},W.End{}},body,tail}

def no(+sp: Nat, +base: W.Locals, +b: Bool, +body: W.Code, +tail: W.Code, +m: Nat, +ls: W.Locals,
       proof: Suffix(sp,base,S.bit(b),W.End{},m,W.exec(body,L.run(ls),m))) ->
  Suffix(sp,base,S.bit(b),tail,m,W.exec(either(body,tail),F.flag(False{},ls),m)):
  (+out,eq,frame) = proof
  +f : W.Flow = W.Fork{False{},F.flag(True{},ls),W.exec(body,L.run(ls),m)}
  (out,P.exec(tail,W.leave(f),m,F.flag(b,out),P.leave(f,F.flag(b,out),eq)),frame)

def choose(+sp: Nat, +base: W.Locals, +a: Bool, +b: Bool, +body: W.Code, +tail: W.Code,
           +m: Nat, +ls: W.Locals, ok: C.Held(sp,base,ls),
           rest: C.Held(sp,base,ls) -> Suffix(sp,base,S.bit(b),W.End{},m,W.exec(body,L.run(ls),m))) ->
  Suffix(sp,base,S.bit(Bool.or(a,b)),tail,m,W.exec(either(body,tail),F.flag(a,ls),m)):
  match a:
    case True{}:
      +f : W.Flow = W.Fork{True{},F.flag(True{},ls),W.exec(body,L.run(ls),m)}
      (ls,P.exec(tail,W.leave(f),m,F.flag(True{},ls),{==}),ok)
    case False{}:
      no(sp,base,b,body,tail,m,ls,rest(ok))

def then(+sp: Nat, +base: W.Locals, +answer: Bool, +tail: W.Code, +m: Nat,
         +f: W.Flow, +g: W.Flow, eq: {P.path(f) == P.path(g) : W.Flow},
         proof: Suffix(sp,base,S.bit(answer),tail,m,g)) ->
  Suffix(sp,base,S.bit(answer),tail,m,f):
  (+out,ok,frame) = proof
  (out,Equal.trans(W.Flow,P.path(f),P.path(g),P.path(W.exec(tail,F.flag(answer,out),m)),eq,ok),frame)

def joined(+sp: Nat, +base: W.Locals, +a: Bool, +b: Bool, +body: W.Code, +tail: W.Code, +m: Nat, +f: W.Flow,
           prefix: Suffix(sp,base,S.bit(a),either(body,tail),m,f),
           rest: @+ls:W.Locals -> C.Held(sp,base,ls) -> Suffix(sp,base,S.bit(b),W.End{},m,W.exec(body,L.run(ls),m))) ->
  Suffix(sp,base,S.bit(Bool.or(a,b)),tail,m,f):
  (+ls,eq,ok) = prefix
  then(sp,base,Bool.or(a,b),tail,m,f,W.exec(either(body,tail),F.flag(a,ls),m),eq,
    choose(sp,base,a,b,body,tail,m,ls,ok,rest(ls)))

def append(+sp: Nat, +base: W.Locals, +ok: Bool, +a: Bool, +b: Bool, +body: W.Code, +tail: W.Code,
           +m: Nat, +f: W.Flow, prefix: Suffix(sp,base,S.within(ok,S.bit(a)),either(body,tail),m,f),
           rest: @+ls:W.Locals -> C.Held(sp,base,ls) ->
             Suffix(sp,base,S.within(ok,S.bit(b)),W.End{},m,W.exec(body,L.run(ls),m))) ->
  Suffix(sp,base,S.within(ok,S.bit(Bool.or(a,b))),tail,m,f):
  match ok:
    case False{}: prefix
    case True{}: joined(sp,base,a,b,body,tail,m,f,prefix,rest)

def final() -> W.Code:
  W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}

def restore(sp: Nat) -> W.Code:
  W.Step{W.Get{sp},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}

def saved(+ls: W.Locals, +m: Nat, +b: Bool, +sp: Nat, ok: {W.get(ls,3n+sp) == W.Saved{} : W.Slot}) ->
  {W.exec(restore(3n+sp),L.run(W.SetAt{2n,W.Flag{b},ls}),m) == F.flag(b,W.SetAt{2n,W.Flag{b},ls}) : W.Flow}:
  +out : W.Locals = W.SetAt{2n,W.Flag{b},ls}
  +code : W.Code = W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}
  %Equal.sym(W.Slot,W.get(ls,3n+sp),W.Saved{},ok) :
    {W.exec(code,W.push(_,out,W.EmptyStack{},W.Plain{W.Saved{}}),m) == F.flag(b,out) : W.Flow}
  {==}

def done(+sp: Nat, +base: W.Locals, +answer: Bool, +m: Nat, +f: W.Flow,
         proof: Suffix(3n+sp,base,S.bit(answer),final(),m,f)) ->
  {W.observe(W.exec(restore(3n+sp),W.leave(f),m)) == S.bit(answer) : S.Value}:
  (+ls,eq,frame) = proof
  +out : W.Locals = W.SetAt{2n,W.Flag{answer},ls}
  +exit : W.Flow = W.Jump{0n,out,W.Plain{W.Saved{}}}
  +code = restore(3n+sp)
  P.result(W.exec(code,W.leave(f),m),F.flag(answer,out),
    %saved(ls,m,answer,sp,same(3n+sp,base,ls,2n,frame)) :
      {P.path(W.exec(code,W.leave(f),m)) == P.path(_) : W.Flow}
    P.exec(code,W.leave(f),m,L.run(out),P.leave(f,exit,eq)))

def end(+sp: Nat, +base: W.Locals, +ok: Bool, +answer: Bool, +m: Nat, +f: W.Flow,
        proof: Suffix(3n+sp,base,S.within(ok,S.bit(answer)),final(),m,f)) ->
  {W.observe(W.exec(restore(3n+sp),W.leave(f),m)) == S.within(ok,S.bit(answer)) : S.Value}:
  match ok:
    case False{}:
      +code = restore(3n+sp)
      P.result(W.exec(code,W.leave(f),m),W.Trap{},P.exec(code,W.leave(f),m,W.Trap{},P.leave(f,W.Trap{},proof)))
    case True{}: done(sp,base,answer,m,f,proof)
