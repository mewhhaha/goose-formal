import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Backedge.bend as B
import ./Query.bend as Q
import ./TableWalks.bend as A
import ./Target.bend as T

# The caller contains two copies of one loop. Each copy reads its own
# table and uses its own local for the cursor.
def body(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case W.Step{_,tail}: body(tail)
    case _: W.End{}

def tail(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,t}: t
    case W.Step{_,t}: tail(t)
    case _: W.End{}

def main() -> W.Code:
  body(T.code())

def rest() -> W.Code:
  tail(main())

def run(+code: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.machine(~W.own_budget,code,f,m,10n,10n,W.allowance(T.code()))

def ops(first: Bool) -> W.Code:
  match first:
    case True{}: B.body(body(main()))
    case False{}: B.body(body(tail(rest())))

def visits(+n: Nat, +ops: W.Code, ls: W.Locals, +m: Nat) -> W.Flow:
  W.rounds(n,ops,W.scheduled(n,ops,ls,W.Plain{W.Saved{}},m),m)

def after(first: Bool, f: W.Flow, +m: Nat) -> S.Value:
  match first:
    case True{}:
      W.observe(run(tail(T.code()),W.leave(run(rest(),W.leave(run(tail(body(main())),W.leave(f),m)),m)),m))
    case False{}:
      W.observe(run(tail(T.code()),W.leave(run(tail(tail(rest())),W.leave(run(tail(body(tail(rest()))),W.leave(f),m)),m)),m))

# The locals at the start of a visit. The arguments never change.
def framed(first: Bool, +x: W.Locals, i: Nat, +ls: W.Locals, base: W.Locals) -> W.Locals:
  match first:
    case True{}:
      W.SetAt{10n,W.get(x,0n),W.SetAt{9n,W.Flag{False{}},W.SetAt{8n,W.Saved{},
        W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{i},W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),
        W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(x,2n),W.SetAt{1n,W.get(x,1n),W.SetAt{0n,W.get(x,0n),base}}}}}}}}}}}
    case False{}:
      W.SetAt{10n,W.get(x,1n),W.SetAt{9n,W.Flag{False{}},W.SetAt{8n,W.Saved{},
        W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},
        W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(x,2n),W.SetAt{1n,W.get(x,1n),W.SetAt{0n,W.get(x,0n),base}}}}}}}}}}}

def ready(first: Bool, +x: W.Locals, i: Nat, +ls: W.Locals) -> W.Locals:
  framed(first,x,i,ls,ls)

def ended(f: W.Flow, m: Nat) ->
  {W.machine(~W.own_budget,W.End{},f,m,10n,10n,W.allowance(T.code())) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def start(+x: W.Locals) -> W.Locals:
  W.SetAt{6n,W.get(x,2n),W.SetAt{10n,W.get(x,0n),W.SetAt{9n,W.Flag{False{}},W.SetAt{8n,W.Saved{},x}}}}

def quit(+first: Bool, ls: W.Locals, +m: Nat) -> S.Value:
  after(first,W.Jump{0n,ls,W.Plain{W.Saved{}}},m)

def loop(first: Bool, n: Nat, +x: W.Locals, i: Nat, +ls: W.Locals, +m: Nat) -> S.Value:
  +first = first
  after(first,visits(n,ops(first),ready(first,x,i,ls),m),m)

def slice(record: W.Slot) -> W.Slot:
  match record:
    case W.Record{_,_,W.Cell{_,W.Inline{data},_}}: data
    case _: W.Unknown{}

# One access to a row keeps the record and its array in scratch locals.
def seen(+first: Bool, +x: W.Locals, ls: W.Locals) -> W.Locals:
  +record = W.get(x,Bool.pick(Nat,first,0n,1n))
  W.SetAt{Bool.pick(Nat,first,7n,6n),slice(record),W.SetAt{11n,record,ls}}

def moved(+first: Bool, +x: W.Locals, j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{Bool.pick(Nat,first,6n,4n),W.Long{j},seen(first,x,seen(first,x,ls))}

# A loop ends at its first test or after it has read the row.
def place(far: Bool, +first: Bool, +x: W.Locals, u: Nat, +ls: W.Locals) -> W.Locals:
  match far:
    case True{}: seen(first,x,ready(first,x,u,ls))
    case False{}: ready(first,x,u,ls)

def second(+x: W.Locals, u: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.get(x,1n),W.SetAt{4n,W.Long{u},ls}}

# The resolver reads three globals before every access to the array.
def resolved(+empty: Bool, v: S.Value) -> S.Value:
  S.choose(S.bit(empty),S.choose(S.bit(empty),S.choose(S.bit(empty),v,S.Fault{}),S.Fault{}),S.Fault{})

def one(+empty: Bool, sign: Cmp, +order: Cmp, kind: Bool, below: S.Value, other: S.Value, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),below,resolved(empty,Q.load(1n,order,
    S.choose(S.bit(Bool.not(kind)),other,resolved(empty,Q.load(1n,order,again))))))

def empty(ls: W.Locals) -> Bool:
  W.pages(W.shared(W.shared(ls)))

def turn(empty: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, below: S.Value, other: S.Value, again: S.Value) -> S.Value:
  one(empty,Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.value(xs,i,1n),18n),below,other,again)

def rows(first: Bool, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match first:
    case True{}: xs
    case False{}: ys

def exhausted(+first: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(first,0n,T.inputs(xs,ys,i,p,q,d,e),t,ls,m) == turn(empty(ls),rows(first,xs,ys),t,quit(first,ready(first,T.inputs(xs,ys,i,p,q,d,e),t,ls),m),
    quit(first,seen(first,T.inputs(xs,ys,i,p,q,d,e),ready(first,T.inputs(xs,ys,i,p,q,d,e),t,ls)),m),S.Fault{}) : S.Value}:
  match first:
    case True{}: {==}
    case False{}: {==}

def advance(+first: Bool, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(first,1n+n,T.inputs(xs,ys,i,p,q,d,e),t,ls,m) == turn(empty(ls),rows(first,xs,ys),t,quit(first,ready(first,T.inputs(xs,ys,i,p,q,d,e),t,ls),m),
    quit(first,seen(first,T.inputs(xs,ys,i,p,q,d,e),ready(first,T.inputs(xs,ys,i,p,q,d,e),t,ls)),m),
    loop(first,n,T.inputs(xs,ys,i,p,q,d,e),A.link(rows(first,xs,ys),t),moved(first,T.inputs(xs,ys,i,p,q,d,e),A.link(rows(first,xs,ys),t),ready(first,T.inputs(xs,ys,i,p,q,d,e),t,ls)),m)) : S.Value}:
  match first:
    case True{}: {==}
    case False{}: {==}

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.walk_tables(T.code(),T.inputs(xs,ys,i,p,q,d,e),m) == loop(True{},S.rows(xs),T.inputs(xs,ys,i,p,q,d,e),i,start(T.inputs(xs,ys,i,p,q,d,e)),m) : S.Value}:
  +f = visits(S.rows(xs),ops(True{}),ready(True{},T.inputs(xs,ys,i,p,q,d,e),i,start(T.inputs(xs,ys,i,p,q,d,e))),m)
  %ended(f,m) : {W.walk_tables(T.code(),T.inputs(xs,ys,i,p,q,d,e),m) == after(True{},_,m) : S.Value}
  {==}

# The epilogue reads the arena mark once more. All of these reads
# need the empty page image that the inputs supply.
def paged(ls: W.Locals, v: S.Value) -> S.Value:
  S.choose(S.bit(W.pages(W.shared(ls))),v,S.Fault{})

def left(+far: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +u: Nat, +ls: W.Locals) ->
  {quit(False{},place(far,False{},T.inputs(xs,ys,i,p,q,d,e),u,ls),m) == paged(ls,S.word(u)) : S.Value}:
  match far:
    case True{}: {==}
    case False{}: {==}

def crossed(+far: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +u: Nat, +ls: W.Locals) ->
  {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,ls),m) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare(u,0n))),loop(False{},S.rows(ys),T.inputs(xs,ys,i,p,q,d,e),u,second(T.inputs(xs,ys,i,p,q,d,e),u,place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,ls)),m),
     paged(ls,S.boundary(True{},0n))) : S.Value}:
  match far:
    case True{}:
      %ended(visits(S.rows(ys),ops(False{}),ready(False{},T.inputs(xs,ys,i,p,q,d,e),u,second(T.inputs(xs,ys,i,p,q,d,e),u,place(True{},True{},T.inputs(xs,ys,i,p,q,d,e),u,ls))),m),m) :
        {quit(True{},place(True{},True{},T.inputs(xs,ys,i,p,q,d,e),u,ls),m) == S.choose(S.bit(Cmp.is_ge(Z.compare(u,0n))),after(False{},_,m),paged(ls,S.boundary(True{},0n))) : S.Value}
      {==}
    case False{}:
      %ended(visits(S.rows(ys),ops(False{}),ready(False{},T.inputs(xs,ys,i,p,q,d,e),u,second(T.inputs(xs,ys,i,p,q,d,e),u,place(False{},True{},T.inputs(xs,ys,i,p,q,d,e),u,ls))),m),m) :
        {quit(True{},place(False{},True{},T.inputs(xs,ys,i,p,q,d,e),u,ls),m) == S.choose(S.bit(Cmp.is_ge(Z.compare(u,0n))),after(False{},_,m),paged(ls,S.boundary(True{},0n))) : S.Value}
      {==}

def decided(f: @+u:Nat -> S.Value, +sign: Cmp, +order: Cmp, +kind: Bool, +i: Nat, +w: S.Value, +again: S.Value, ok: {again == A.then(w,f) : S.Value}) ->
  {one(True{},sign,order,kind,f(i),f(i),again) ==
   A.then(Bool.pick(S.Value,Cmp.is_lt(sign),S.word(i),S.within(Cmp.is_lt(order),Bool.pick(S.Value,kind,w,S.word(i)))),f) : S.Value}:
  match sign order kind:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: ok
    case EQ{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} LT{} True{}: ok
    case GT{} LT{} False{}: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def step(+n: Nat, +xs: List<&2,List<&2,Nat>>, +t: Nat, f: @+u:Nat -> S.Value, +below: S.Value, +other: S.Value, +again: S.Value, +empty: Bool,
         clean: {empty == True{} : Bool}, a: {below == f(t) : S.Value}, b: {other == f(t) : S.Value},
         c: {again == A.then(A.walk(n,xs,A.link(xs,t)),f) : S.Value}) ->
  {turn(empty,xs,t,below,other,again) == A.then(A.walk(1n+n,xs,t),f) : S.Value}:
  %Equal.sym(Bool,empty,True{},clean) : {turn(_,xs,t,below,other,again) == A.then(A.walk(1n+n,xs,t),f) : S.Value}
  %Equal.sym(S.Value,below,f(t),a) : {turn(True{},xs,t,_,other,again) == A.then(A.walk(1n+n,xs,t),f) : S.Value}
  %Equal.sym(S.Value,other,f(t),b) : {turn(True{},xs,t,f(t),_,again) == A.then(A.walk(1n+n,xs,t),f) : S.Value}
  decided(f,Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.value(xs,t,1n),18n),t,A.walk(n,xs,A.link(xs,t)),again,c)

# Every pass of a loop writes locals over the same empty page image.
def based(ls: W.Locals) -> W.Locals:
  match ls:
    case W.SetAt{i,v,rest}: W.SetAt{i,v,based(rest)}
    case _: W.EmptyPages{}

def clean(ls: W.Locals) -> {W.shared(based(ls)) == W.EmptyPages{} : W.Locals}:
  match ls:
    case W.SetAt{i,v,rest}: clean(rest)
    case W.EmptyPages{}: {==}
    case W.BaseLocals{}: {==}
    case W.GlobalView{_,_,_,_,_}: {==}
    case W.ImageAt{_,_,_,_,_,_}: {==}
    case W.FlagAt{_,_,_,_,_}: {==}
    case W.VariablesAt{_,_,_}: {==}
    case W.AnswersAt{_,_,_}: {==}

def vacant(+ls: W.Locals) -> {empty(based(ls)) == True{} : Bool}:
  %Equal.sym(W.Locals,W.shared(based(ls)),W.EmptyPages{},clean(ls)) : {W.pages(W.shared(_)) == True{} : Bool}
  {==}

def closed(+ls: W.Locals, +v: S.Value) -> {paged(based(ls),v) == v : S.Value}:
  %Equal.sym(W.Locals,W.shared(based(ls)),W.EmptyPages{},clean(ls)) : {S.choose(S.bit(W.pages(_)),v,S.Fault{}) == v : S.Value}
  {==}

def leaves(+far: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +u: Nat, +ls: W.Locals) ->
  {quit(False{},place(far,False{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == S.word(u) : S.Value}:
  Equal.trans(S.Value,quit(False{},place(far,False{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m),paged(based(ls),S.word(u)),S.word(u),left(far,xs,ys,i,p,q,d,e,m,u,based(ls)),closed(ls,S.word(u)))

def last(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(False{},n,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == A.then(A.walk(1n+n,ys,t),+u => S.word(u)) : S.Value}:
  match n:
    case 0n:
      %step(0n,ys,t,+u => S.word(u),quit(False{},place(False{},False{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),quit(False{},place(True{},False{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),S.Fault{},empty(based(ls)),
          vacant(ls),leaves(False{},xs,ys,i,p,q,d,e,m,t,ls),leaves(True{},xs,ys,i,p,q,d,e,m,t,ls),{==}) :
        {loop(False{},0n,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == _ : S.Value}
      exhausted(False{},xs,ys,i,p,q,d,e,m,t,based(ls))
    case 1n+ +k:
      +j = A.link(ys,t)
      +more = moved(False{},T.inputs(xs,ys,i,p,q,d,e),j,framed(False{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls),ls))
      %step(1n+k,ys,t,+u => S.word(u),quit(False{},place(False{},False{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),quit(False{},place(True{},False{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),loop(False{},k,T.inputs(xs,ys,i,p,q,d,e),j,based(more),m),empty(based(ls)),
          vacant(ls),leaves(False{},xs,ys,i,p,q,d,e,m,t,ls),leaves(True{},xs,ys,i,p,q,d,e,m,t,ls),last(k,xs,ys,i,p,q,d,e,m,j,more)) :
        {loop(False{},1n+k,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == _ : S.Value}
      advance(False{},k,xs,ys,i,p,q,d,e,m,t,based(ls))

def same(+neg: Bool, +inside: Bool, +kind: Bool, +t: Nat, +w: S.Value, ok: {A.then(w,+u => S.word(u)) == w : S.Value}) ->
  {A.then(Bool.pick(S.Value,neg,S.word(t),S.within(inside,Bool.pick(S.Value,kind,w,S.word(t)))),+u => S.word(u)) ==
   Bool.pick(S.Value,neg,S.word(t),S.within(inside,Bool.pick(S.Value,kind,w,S.word(t)))) : S.Value}:
  match neg inside kind:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: ok

# Binding the endpoint and returning it does not change the walk.
def kept(n: Nat, +ys: List<&2,List<&2,Nat>>, +t: Nat) -> {A.then(A.walk(n,ys,t),+u => S.word(u)) == A.walk(n,ys,t) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k: same(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(ys)),Nat.is_eq(D.value(ys,t,1n),18n),t,A.walk(k,ys,A.link(ys,t)),kept(k,ys,A.link(ys,t)))

def signed(+c: Cmp, +x: S.Value, +y: S.Value) -> {S.choose(S.bit(Cmp.is_ge(c)),x,y) == Bool.pick(S.Value,Cmp.is_lt(c),y,x) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def trail(far: Bool, +x: W.Locals, +u: Nat, +ls: W.Locals) -> W.Locals:
  match far:
    case True{}: second(x,u,seen(True{},x,framed(True{},x,u,based(ls),ls)))
    case False{}: second(x,u,framed(True{},x,u,based(ls),ls))

def traced(+far: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +u: Nat, +ls: W.Locals) ->
  {loop(False{},S.rows(ys),T.inputs(xs,ys,i,p,q,d,e),u,second(T.inputs(xs,ys,i,p,q,d,e),u,place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls))),m) == loop(False{},S.rows(ys),T.inputs(xs,ys,i,p,q,d,e),u,based(trail(far,T.inputs(xs,ys,i,p,q,d,e),u,ls)),m) : S.Value}:
  match far:
    case True{}: {==}
    case False{}: {==}

def passes(+far: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +u: Nat, +ls: W.Locals) ->
  {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == A.next(ys,u) : S.Value}:
  +to = trail(far,T.inputs(xs,ys,i,p,q,d,e),u,ls)
  +go = loop(False{},S.rows(ys),T.inputs(xs,ys,i,p,q,d,e),u,based(to),m)
  +no = S.boundary(True{},0n)
  +c = Z.compare(u,0n)
  %kept(1n+S.rows(ys),ys,u) : {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == Bool.pick(S.Value,Cmp.is_lt(c),no,_) : S.Value}
  %last(S.rows(ys),xs,ys,i,p,q,d,e,m,u,to) : {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == Bool.pick(S.Value,Cmp.is_lt(c),no,_) : S.Value}
  %signed(c,go,no) : {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == _ : S.Value}
  %closed(ls,no) : {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == S.choose(S.bit(Cmp.is_ge(c)),go,_) : S.Value}
  %traced(far,xs,ys,i,p,q,d,e,m,u,ls) : {quit(True{},place(far,True{},T.inputs(xs,ys,i,p,q,d,e),u,based(ls)),m) == S.choose(S.bit(Cmp.is_ge(c)),_,paged(based(ls),no)) : S.Value}
  crossed(far,xs,ys,i,p,q,d,e,m,u,based(ls))

def first(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(True{},n,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == A.then(A.walk(1n+n,xs,t),+u => A.next(ys,u)) : S.Value}:
  match n:
    case 0n:
      %step(0n,xs,t,+u => A.next(ys,u),quit(True{},place(False{},True{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),quit(True{},place(True{},True{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),S.Fault{},empty(based(ls)),
          vacant(ls),passes(False{},xs,ys,i,p,q,d,e,m,t,ls),passes(True{},xs,ys,i,p,q,d,e,m,t,ls),{==}) :
        {loop(True{},0n,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == _ : S.Value}
      exhausted(True{},xs,ys,i,p,q,d,e,m,t,based(ls))
    case 1n+ +k:
      +j = A.link(xs,t)
      +more = moved(True{},T.inputs(xs,ys,i,p,q,d,e),j,framed(True{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls),ls))
      %step(1n+k,xs,t,+u => A.next(ys,u),quit(True{},place(False{},True{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),quit(True{},place(True{},True{},T.inputs(xs,ys,i,p,q,d,e),t,based(ls)),m),loop(True{},k,T.inputs(xs,ys,i,p,q,d,e),j,based(more),m),empty(based(ls)),
          vacant(ls),passes(False{},xs,ys,i,p,q,d,e,m,t,ls),passes(True{},xs,ys,i,p,q,d,e,m,t,ls),first(k,xs,ys,i,p,q,d,e,m,j,more)) :
        {loop(True{},1n+k,T.inputs(xs,ys,i,p,q,d,e),t,based(ls),m) == _ : S.Value}
      advance(True{},k,xs,ys,i,p,q,d,e,m,t,based(ls))

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +q: Nat, +d: Nat, +e: Nat, +m: Nat) -> {W.walk_tables(T.code(),T.inputs(xs,ys,i,p,q,d,e),m) == A.result(xs,ys,i) : S.Value}:
  Equal.trans(S.Value,W.walk_tables(T.code(),T.inputs(xs,ys,i,p,q,d,e),m),loop(True{},S.rows(xs),T.inputs(xs,ys,i,p,q,d,e),i,based(start(T.inputs(xs,ys,i,p,q,d,e))),m),A.result(xs,ys,i),
    enter(xs,ys,i,p,q,d,e,m),first(S.rows(xs),xs,ys,i,p,q,d,e,m,i,start(T.inputs(xs,ys,i,p,q,d,e))))
