import Base
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./CacheRound.bend as C
import ./CallPath.bend as Path
import ./Capture.bend as Q
import ./Goose.bend as G
import ./Guard.bend as Guard
import ./HashFrame.bend as F
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./PROOF.bend as Proof
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# The optimizer inlined the hash word at three places: the marker, then
# the two cached halves.
type Place is Data:
  Marked{}
  First{}
  Second{}

def site(p: Place) -> F.Site:
  match p:
    case Marked{}: F.Uses{22n,21n,3n,3n,3n}
    case First{}: F.Uses{22n,4n,4n,9n,3n}
    case Second{}: F.Uses{22n,4n,4n,15n,3n}

def root() -> W.Code:
  A.body(Target.code())

def choice() -> W.Code:
  A.body(root())

def loads() -> W.Code:
  A.after(1n,root())

def reload() -> W.Code:
  A.after(28n,root())

def beyond(c: W.Code) -> W.Code:
  match c:
    case W.IfVoid{trap,rest}: rest
    case _: W.End{}

# Number of instructions before the round inside each inlined word.
def lead(p: Place) -> Nat:
  match p:
    case Marked{}: 23n
    case _: 21n

def content(p: Place) -> W.Code:
  match p:
    case Marked{}: A.body(A.after(9n,choice()))
    case First{}: A.body(A.after(27n,root()))
    case Second{}: A.body(A.after(11n,beyond(A.after(22n,reload()))))

def round(+p: Place) -> W.Code:
  A.body(A.after(lead(p),content(p)))

def close(+p: Place) -> W.Code:
  A.after(1n+lead(p),content(p))

def item(p: Place,x: Nat) -> H.Item:
  match p:
    case Marked{}: L.marker()
    case _: H.Cell{x}

# Every input of the caller. Memory outside the hash stays in the
# parameters, so later table reads do not depend on the first word.
type Entry is Data:
  Inputs{first: List<&2,List<&2,Nat>>, second: List<&2,List<&2,Nat>>, hash: H.State,
    id: Nat, record: Nat, parent: Nat, data: Nat, more: Nat}

def params(e: Entry) -> W.Locals:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v)

def owner(e: Entry) -> Nat:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: p

def cells(e: Entry) -> W.Slot:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: F.cells(h)

def started(e: Entry) -> H.State:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: h

# The hash value is in local three, except that the marker is an
# immediate. The second table pointer briefly uses the same local.
def given(p: Place,x: Nat,+e: Entry,ls: W.Locals) -> W.Locals:
  match p e:
    case Marked{} _: A.address(ls,22n,owner(e),0n,cells(e))
    case First{} _: A.put(A.address(ls,22n,owner(e),0n,cells(e)),3n,x)
    case Second{} Inputs{xs,ys,h,i,r,+p,u,v}:
      A.put(W.SetAt{3n,W.Rows{v,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},ys},A.address(ls,22n,p,0n,F.cells(h))},3n,x)

# The second word runs over the locals left by the first.
def origin(p: Place,+e: Entry,+y: Nat) -> W.Locals:
  match p:
    case Second{}: F.complete(site(First{}),owner(e),cells(e),started(e),H.Cell{y},
      given(First{},y,e,params(e)))
    case _: params(e)

def ready(+p: Place,+e: Entry,+y: Nat,+x: Nat) -> W.Locals:
  given(p,x,e,origin(p,e,y))

def mixed(+p: Place,+e: Entry,+y: Nat,+x: Nat,z: Nat) -> W.Locals:
  F.ready(site(p),owner(e),cells(e),z,ready(p,e,y,x))

def before(+p: Place,+e: Entry,+y: Nat,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,
    +sub: W.Code,+post: W.Code) ->
  {P.path(W.exec(A.take(lead(p),content(p),W.Block{sub,post}),F.flow(ready(p,e,y,x),H.Hash{a,b,c,d,k}),m)) ==
   P.path(I.outside(post,W.exec(sub,F.flow(mixed(p,e,y,x,H.mix(d,item(p,x))),
     H.Hash{a,b,c,H.mix(d,item(p,x)),k}),m),m)) : W.Flow}:
  match p e:
    case Marked{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case First{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case Second{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}

def halved(+p: Place,+e: Entry,+y: Nat,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat,+rest: W.Code) ->
  {P.path(W.exec(A.take(157n,round(p),rest),F.flow(mixed(p,e,y,x,z),H.Hash{a,b,c,d,k}),m)) ==
   P.path(W.exec(rest,F.halfway(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,y,x,z)),m)) : W.Flow}:
  match p e:
    case Marked{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case First{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case Second{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}

def ended(+p: Place,+e: Entry,+y: Nat,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+m: Nat) ->
  {P.path(W.exec(A.after(157n,round(p)),F.halfway(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,y,x,z)),m)) ==
   P.path(F.turned(site(p),owner(e),cells(e),a,b,c,d,k,mixed(p,e,y,x,z))) : W.Flow}:
  match p e:
    case Marked{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case First{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}
    case Second{} Inputs{xs,ys,H.Hash{f,g,h,i,j},n,r,s,u,v}: {==}

# The locals between the round and the closing stores.
def between(+p: Place,+e: Entry,+y: Nat,+x: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat) -> W.Locals:
  F.rounded(site(p),owner(e),cells(e),a,b,c,z,mixed(p,e,y,x,z))

def closing(+p: Place,+e: Entry,+y: Nat,+x: Nat,+z: Nat,+f: Nat,+g: Nat,+h: Nat,+lanes: C.Lanes,+k: Nat,+m: Nat) ->
  {P.path(I.outside(close(p),F.lanes(lanes,k,between(p,e,y,x,z,f,g,h)),m)) ==
   P.path(F.flow(F.finished(site(p),lanes,owner(e),cells(e),k,item(p,x),between(p,e,y,x,z,f,g,h)),
     H.after(lanes,k,item(p,x)))) : W.Flow}:
  match p e lanes:
    case Marked{} Inputs{xs,ys,H.Hash{q,w,o,i,j},n,r,s,u,v} C.Four{a,b,c,d}: {==}
    case First{} Inputs{xs,ys,H.Hash{q,w,o,i,j},n,r,s,u,v} C.Four{a,b,c,d}: {==}
    case Second{} Inputs{xs,ys,H.Hash{q,w,o,i,j},n,r,s,u,v} C.Four{a,b,c,d}: {==}

def middle(+p: Place) -> W.Code:
  A.take(157n,round(p),A.after(157n,round(p)))

def exact(+p: Place) -> {A.take(lead(p),content(p),W.Block{middle(p),close(p)}) == content(p) : W.Code}:
  match p:
    case Marked{}: {==}
    case First{}: {==}
    case Second{}: {==}

def inner(+p: Place,+e: Entry,+y: Nat,+x: Nat,+a: Nat,+b: Nat,+c: Nat,+z: Nat,+k: Nat,+m: Nat) ->
  {P.path(W.exec(middle(p),F.flow(mixed(p,e,y,x,z),H.Hash{a,b,c,z,k}),m)) ==
   P.path(F.turned(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,y,x,z))) : W.Flow}:
  Equal.trans(W.Flow,P.path(W.exec(middle(p),F.flow(mixed(p,e,y,x,z),H.Hash{a,b,c,z,k}),m)),
    P.path(W.exec(A.after(157n,round(p)),F.halfway(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,y,x,z)),m)),
    P.path(F.turned(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,y,x,z))),
    halved(p,e,y,x,z,a,b,c,z,k,m,A.after(157n,round(p))),ended(p,e,y,x,z,a,b,c,z,k,m))

def done(+p: Place,+e: Entry,+y: Nat,+x: Nat,+h: H.State) -> W.Flow:
  F.done(site(p),owner(e),cells(e),h,item(p,x),ready(p,e,y,x))

# One inlined call performs exactly one hash step.
def word(+p: Place,+e: Entry,+y: Nat,+x: Nat,h: H.State,+m: Nat) ->
  {P.path(W.exec(content(p),F.flow(ready(p,e,y,x),h),m)) == P.path(done(p,e,y,x,h)) : W.Flow}:
  match h:
    case H.Hash{+a,+b,+c,+d,+k}:
      +z = H.mix(d,item(p,x))
      +start = F.flow(ready(p,e,y,x),H.Hash{a,b,c,d,k})
      +body = W.exec(middle(p),F.flow(mixed(p,e,y,x,z),H.Hash{a,b,c,z,k}),m)
      +turned = F.turned(site(p),owner(e),cells(e),a,b,c,z,k,mixed(p,e,y,x,z))
      %exact(p) : {P.path(W.exec(_,start,m)) == P.path(done(p,e,y,x,H.Hash{a,b,c,d,k})) : W.Flow}
      Equal.trans(W.Flow,P.path(W.exec(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),start,m)),
        P.path(I.outside(close(p),turned,m)),P.path(done(p,e,y,x,H.Hash{a,b,c,d,k})),
        I.glue(close(p),W.exec(A.take(lead(p),content(p),W.Block{middle(p),close(p)}),start,m),body,turned,m,
          before(p,e,y,x,a,b,c,d,k,m,middle(p),close(p)),inner(p,e,y,x,a,b,c,z,k,m)),
        closing(p,e,y,x,z,a,b,c,C.round(a,b,c,z),k,m))

def start(e: Entry) -> W.Flow:
  match e:
    case Inputs{xs,ys,+h,i,r,p,u,v}: F.flow(params(Inputs{xs,ys,h,i,r,p,u,v}),h)

def test() -> W.Code:
  A.body(choice())

def mark() -> W.Code:
  A.after(1n,choice())

def ends() -> W.Code:
  W.Step{W.Br{1n},W.End{}}

def marking() -> W.Code:
  A.take(8n,mark(),W.Block{content(Marked{}),ends()})

def loading() -> W.Code:
  A.take(26n,loads(),W.Block{content(First{}),reload()})

def failure(c: W.Code) -> W.Code:
  match c:
    case W.IfVoid{trap,rest}: trap
    case _: W.End{}

def reopen(rest: W.Code) -> W.Code:
  A.take(22n,reload(),W.IfVoid{failure(A.after(22n,reload())),A.take(11n,beyond(A.after(22n,reload())),rest)})

def whole() -> W.Code:
  W.Block{W.Block{W.Block{test(),marking()},loading()},W.End{}}

def again() -> W.Code:
  reopen(W.Block{content(Second{}),W.End{}})

def same_reload() -> {again() == reload() : W.Code}:
  {==}

def same_code() -> {whole() == Target.code() : W.Code}:
  {==}

def stopped(n: Nat,ls: W.Locals,h: H.State) -> W.Flow:
  W.Jump{n,ls,W.Editing{W.Saved{},F.cells(h)}}

def left(n: Nat,e: Entry) -> W.Flow:
  match e:
    case Inputs{xs,ys,+h,i,r,p,u,v}: stopped(n,params(Inputs{xs,ys,h,i,r,p,u,v}),h)

# The signed range test selects the marker or the two table entries.
def routed(lo: Cmp,hi: Cmp,+e: Entry) -> W.Flow:
  W.Fork{Cmp.is_lt(lo),left(0n,e),W.Fork{Cmp.is_lt(hi),left(1n,e),start(e)}}

def order(e: Entry) -> Cmp:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: Z.compare(i,0n)

def limit(e: Entry) -> Cmp:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: Z.compare(i,S.rows(xs))

def tested(+e: Entry,+m: Nat) ->
  {P.path(W.exec(test(),start(e),m)) == P.path(routed(order(e),limit(e),e)) : W.Flow}:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: {==}

def addressed(+e: Entry,+m: Nat,+rest: W.Code) ->
  {P.path(W.exec(A.take(8n,mark(),rest),start(e),m)) ==
   P.path(W.exec(rest,F.flow(ready(Marked{},e,0n,0n),started(e)),m)) : W.Flow}:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: {==}

def value(e: Entry) -> Nat:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: S.cell(S.row_at(xs,i),0n)

def other(e: Entry) -> Nat:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: S.cell(S.row_at(ys,i),0n)

def present(e: Entry) -> Bool:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: Nat.is_lt(i,S.rows(xs))

def second_order(e: Entry) -> Cmp:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: Nat.cmp(i,S.rows(ys))

def loaded(+e: Entry,+m: Nat,+rest: W.Code) ->
  {P.path(W.exec(A.take(26n,loads(),rest),start(e),m)) ==
   Bool.pick(W.Flow,present(e),P.path(W.exec(rest,F.flow(ready(First{},e,0n,value(e)),started(e)),m)),W.Trap{}) : W.Flow}:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: {==}

def gate(+c: Cmp,f: W.Flow) -> W.Flow:
  W.Fork{Cmp.is_ge(c),W.Trap{},W.Fork{Cmp.is_lt(c),f,W.Trap{}}}

# The state is arbitrary: only the two parameter records are read.
def reloaded(+e: Entry,+h: H.State,+m: Nat,+rest: W.Code) ->
  {P.path(W.exec(reopen(rest),F.flow(origin(Second{},e,value(e)),h),m)) ==
   P.path(gate(second_order(e),W.exec(rest,F.flow(ready(Second{},e,value(e),other(e)),h),m))) : W.Flow}:
  match e h:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v} H.Hash{f,g,l,n,o}: {==}

def enclosed(x: W.Flow,+m: Nat) -> W.Flow:
  I.outside(W.End{},I.outside(loading(),I.outside(marking(),x,m),m),m)

def entered(+e: Entry,+m: Nat) ->
  {W.observe(W.exec(whole(),start(e),m)) == W.observe(enclosed(W.exec(test(),start(e),m),m)) : S.Value}:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: {==}

# Replace the tests by their selected path through all three blocks.
def selected(+e: Entry,+m: Nat) ->
  {W.observe(W.exec(whole(),start(e),m)) == W.observe(enclosed(routed(order(e),limit(e),e),m)) : S.Value}:
  +a = W.exec(test(),start(e),m)
  +b = routed(order(e),limit(e),e)
  Equal.trans(S.Value,W.observe(W.exec(whole(),start(e),m)),W.observe(enclosed(a,m)),W.observe(enclosed(b,m)),
    entered(e,m),Path.result(W.End{},I.outside(loading(),I.outside(marking(),a,m),m),I.outside(loading(),I.outside(marking(),b,m),m),m,
    Path.block(loading(),I.outside(marking(),a,m),I.outside(marking(),b,m),m,
      Path.block(marking(),a,b,m,tested(e,m)))))

def marked_done(+e: Entry) -> W.Flow:
  done(Marked{},e,0n,0n,started(e))

def marked(+e: Entry,+m: Nat) ->
  {P.path(W.exec(marking(),start(e),m)) == P.path(I.outside(ends(),marked_done(e),m)) : W.Flow}:
  +ls = F.flow(ready(Marked{},e,0n,0n),started(e))
  Equal.trans(W.Flow,P.path(W.exec(marking(),start(e),m)),
    P.path(I.outside(ends(),W.exec(content(Marked{}),ls,m),m)),P.path(I.outside(ends(),marked_done(e),m)),
    addressed(e,m,W.Block{content(Marked{}),ends()}),
    Path.block(ends(),W.exec(content(Marked{}),ls,m),marked_done(e),m,word(Marked{},e,0n,0n,started(e),m)))

def leaves(ls: W.Locals,h: H.State,+m: Nat) ->
  {W.observe(I.outside(W.End{},I.outside(loading(),I.outside(ends(),F.flow(ls,h),m),m),m)) ==
    S.Good{H.atom(h)} : S.Value}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

def absent(+e: Entry,+x: W.Flow,+m: Nat,ok: {P.path(W.leave(x)) == P.path(start(e)) : W.Flow}) ->
  {W.observe(enclosed(x,m)) == S.Good{H.atom(H.absorb(started(e),L.marker()))} : S.Value}:
  +a = I.outside(marking(),x,m)
  +b = I.outside(ends(),marked_done(e),m)
  +ls = F.complete(site(Marked{}),owner(e),cells(e),started(e),L.marker(),ready(Marked{},e,0n,0n))
  Equal.trans(S.Value,W.observe(enclosed(x,m)),W.observe(I.outside(W.End{},I.outside(loading(),b,m),m)),
    S.Good{H.atom(H.absorb(started(e),L.marker()))},
    Path.result(W.End{},I.outside(loading(),a,m),I.outside(loading(),b,m),m,
      Path.block(loading(),a,b,m,Equal.trans(W.Flow,P.path(a),P.path(W.exec(marking(),start(e),m)),P.path(b),
        Path.continue(marking(),W.leave(x),start(e),m,ok),marked(e,m)))),
    leaves(ls,H.absorb(started(e),L.marker()),m))

def first_done(+e: Entry) -> W.Flow:
  done(First{},e,0n,value(e),started(e))

def after_first(+e: Entry) -> H.State:
  H.absorb(started(e),H.Cell{value(e)})

def second_done(+e: Entry) -> W.Flow:
  done(Second{},e,value(e),other(e),after_first(e))

def finished(ls: W.Locals,h: H.State,+m: Nat) ->
  {W.observe(I.outside(W.End{},I.outside(W.End{},F.flow(ls,h),m),m)) == S.Good{H.atom(h)} : S.Value}:
  match h:
    case H.Hash{a,b,c,d,k}: {==}

def tail_block(+e: Entry,+m: Nat) -> W.Flow:
  W.exec(W.Block{content(Second{}),W.End{}},F.flow(ready(Second{},e,value(e),other(e)),after_first(e)),m)

# Both words have run and the outer block falls through.
def concluded(+e: Entry,+m: Nat) ->
  {W.observe(W.exec(W.End{},W.leave(tail_block(e,m)),m)) == S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))} : S.Value}:
  +ls = F.flow(ready(Second{},e,value(e),other(e)),after_first(e))
  +a = W.exec(content(Second{}),ls,m)
  +b = second_done(e)
  Equal.trans(S.Value,W.observe(I.outside(W.End{},I.outside(W.End{},a,m),m)),
    W.observe(I.outside(W.End{},I.outside(W.End{},b,m),m)),
    S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))},
    Path.result(W.End{},I.outside(W.End{},a,m),I.outside(W.End{},b,m),m,
      Path.block(W.End{},a,b,m,word(Second{},e,value(e),other(e),after_first(e),m))),
    finished(F.complete(site(Second{}),owner(e),cells(e),after_first(e),H.Cell{other(e)},ready(Second{},e,value(e),other(e))),
      H.absorb(after_first(e),H.Cell{other(e)}),m))

def decided(c: Cmp,+f: W.Flow,+out: S.Value,+m: Nat,ok: {W.observe(W.exec(W.End{},W.leave(f),m)) == out : S.Value}) ->
  {W.observe(W.exec(W.End{},W.leave(gate(c,f)),m)) == S.within(Cmp.is_lt(c),out) : S.Value}:
  match c:
    case LT{}:
      %P.end_in(W.leave(f),m,W.scratch()) : {W.observe(_) == out : S.Value}
      ok
    case EQ{}: {==}
    case GT{}: {==}

def second_part(+e: Entry,+m: Nat) ->
  {W.observe(I.outside(W.End{},W.exec(reload(),F.flow(origin(Second{},e,value(e)),after_first(e)),m),m)) ==
   S.within(Cmp.is_lt(second_order(e)),S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))}) : S.Value}:
  +out : S.Value = S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))}
  +from = F.flow(origin(Second{},e,value(e)),after_first(e))
  %same_reload() : {W.observe(I.outside(W.End{},W.exec(_,from,m),m)) == S.within(Cmp.is_lt(second_order(e)),out) : S.Value}
  Equal.trans(S.Value,W.observe(I.outside(W.End{},W.exec(again(),from,m),m)),
    W.observe(I.outside(W.End{},gate(second_order(e),tail_block(e,m)),m)),S.within(Cmp.is_lt(second_order(e)),out),
    Path.result(W.End{},W.exec(again(),from,m),gate(second_order(e),tail_block(e,m)),m,
      reloaded(e,after_first(e),m,W.Block{content(Second{}),W.End{}})),
    decided(second_order(e),tail_block(e,m),out,m,concluded(e,m)))

def resumed(+e: Entry,+m: Nat) ->
  {P.path(I.outside(reload(),first_done(e),m)) ==
   P.path(W.exec(reload(),F.flow(origin(Second{},e,value(e)),after_first(e)),m)) : W.Flow}:
  {==}

# The unsigned load check follows from the preceding signed guard.
def passed(inside: Bool,+f: W.Flow,ok: {inside == True{} : Bool}) ->
  {Bool.pick(W.Flow,inside,P.path(f),W.Trap{}) == P.path(f) : W.Flow}:
  %Equal.sym(Bool,inside,True{},ok) : {Bool.pick(W.Flow,_,P.path(f),W.Trap{}) == P.path(f) : W.Flow}
  {==}

def skipped(+e: Entry,+m: Nat) ->
  {P.path(I.outside(loading(),I.outside(marking(),W.Fork{False{},left(0n,e),W.Fork{True{},left(1n,e),start(e)}},m),m)) ==
   P.path(W.exec(loading(),start(e),m)) : W.Flow}:
  match e:
    case Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}: {==}

def first_part(+e: Entry,+m: Nat,inside: {present(e) == True{} : Bool}) ->
  {P.path(W.exec(loading(),start(e),m)) ==
   P.path(W.exec(reload(),F.flow(origin(Second{},e,value(e)),after_first(e)),m)) : W.Flow}:
  +ls = F.flow(ready(First{},e,0n,value(e)),started(e))
  +a = W.exec(content(First{}),ls,m)
  +body = W.exec(W.Block{content(First{}),reload()},ls,m)
  +last = P.path(W.exec(reload(),F.flow(origin(Second{},e,value(e)),after_first(e)),m))
  Equal.trans(W.Flow,P.path(W.exec(loading(),start(e),m)),P.path(body),last,
    Equal.trans(W.Flow,P.path(W.exec(loading(),start(e),m)),Bool.pick(W.Flow,present(e),P.path(body),W.Trap{}),P.path(body),
      loaded(e,m,W.Block{content(First{}),reload()}),passed(present(e),body,inside)),
    Equal.trans(W.Flow,P.path(I.outside(reload(),a,m)),P.path(I.outside(reload(),first_done(e),m)),last,
      Path.block(reload(),a,first_done(e),m,word(First{},e,0n,value(e),started(e),m)),resumed(e,m)))

def valid(+e: Entry,+m: Nat,inside: {present(e) == True{} : Bool}) ->
  {W.observe(enclosed(W.Fork{False{},left(0n,e),W.Fork{True{},left(1n,e),start(e)}},m)) ==
   S.within(Cmp.is_lt(second_order(e)),S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))}) : S.Value}:
  +x : W.Flow = W.Fork{False{},left(0n,e),W.Fork{True{},left(1n,e),start(e)}}
  +a = I.outside(loading(),I.outside(marking(),x,m),m)
  +b = W.exec(reload(),F.flow(origin(Second{},e,value(e)),after_first(e)),m)
  Equal.trans(S.Value,W.observe(enclosed(x,m)),W.observe(I.outside(W.End{},b,m)),
    S.within(Cmp.is_lt(second_order(e)),S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))}),
    Path.result(W.End{},a,b,m,Equal.trans(W.Flow,P.path(a),P.path(W.exec(loading(),start(e),m)),P.path(b),
      skipped(e,m),first_part(e,m,inside))),second_part(e,m))

def back(+e: Entry,x: W.Flow) ->
  {P.path(W.leave(W.Fork{True{},left(0n,e),x})) == P.path(start(e)) : W.Flow}:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: {==}

def forward(+e: Entry) -> {P.path(W.leave(start(e))) == P.path(start(e)) : W.Flow}:
  match e:
    case Inputs{xs,ys,h,i,r,p,u,v}: {==}

def machine_value(gone: Bool,+e: Entry) -> S.Value:
  Bool.pick(S.Value,gone,S.Good{H.atom(H.absorb(started(e),L.marker()))},
    S.within(Cmp.is_lt(second_order(e)),S.Good{H.atom(H.absorb(after_first(e),H.Cell{other(e)}))}))

def inside(b: Bool,covered: Guard.Covered(b,GT{},LT{})) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      match covered:

def chosen(lo: Cmp,hi: Cmp,+e: Entry,+m: Nat,covered: Guard.Covered(present(e),lo,hi)) ->
  {W.observe(enclosed(routed(lo,hi,e),m)) == machine_value(Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi)),e) : S.Value}:
  match lo hi:
    case LT{} LT{}: absent(e,routed(LT{},LT{},e),m,back(e,W.Fork{Cmp.is_lt(LT{}),left(1n,e),start(e)}))
    case LT{} EQ{}: absent(e,routed(LT{},EQ{},e),m,back(e,W.Fork{Cmp.is_lt(EQ{}),left(1n,e),start(e)}))
    case LT{} GT{}: absent(e,routed(LT{},GT{},e),m,back(e,W.Fork{Cmp.is_lt(GT{}),left(1n,e),start(e)}))
    case EQ{} LT{}: valid(e,m,inside(present(e),Proof.positive(present(e),covered)))
    case GT{} LT{}: valid(e,m,inside(present(e),covered))
    case EQ{} EQ{}: absent(e,routed(EQ{},EQ{},e),m,forward(e))
    case GT{} EQ{}: absent(e,routed(GT{},EQ{},e),m,forward(e))
    case EQ{} GT{}: absent(e,routed(EQ{},GT{},e),m,forward(e))
    case GT{} GT{}: absent(e,routed(GT{},GT{},e),m,forward(e))

def covered(e: Entry) -> Guard.Covered(present(e),order(e),limit(e)):
  match e:
    case Inputs{xs,ys,h,+i,r,p,u,v}: Guard.covered(i,S.rows(xs))

def machine(+e: Entry,+m: Nat) ->
  {W.observe(W.exec(whole(),start(e),m)) ==
   machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e) : S.Value}:
  Equal.trans(S.Value,W.observe(W.exec(whole(),start(e),m)),W.observe(enclosed(routed(order(e),limit(e),e),m)),
    machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e),
    selected(e,m),chosen(order(e),limit(e),e,m,covered(e)))

def wrapped(+gone: Bool,also: Bool,+h: H.State,+x: Nat,+y: Nat) ->
  {S.put(0n,Bool.pick(S.Value,gone,S.Good{H.atom(H.absorb(h,L.marker()))},
      S.within(also,S.Good{H.atom(H.absorb(H.absorb(h,H.Cell{x}),H.Cell{y}))})),S.blank()) ==
    Proof.outcome(gone,also,h,x,y) : S.Value}:
  match gone also:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# Enter with opaque instructions, so the body does not run here.
def launched(+body: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,
    +r: Nat,+p: Nat,+u: Nat,+v: Nat,+m: Nat,
    room: {W.allowance(body) == W.scratch() : Nat}) ->
  {W.run(body,Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m) ==
   W.observe(W.exec(body,start(Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}),m)) : S.Value}:
  +e : Entry = Inputs{xs,ys,H.Hash{a,b,c,d,k},i,r,p,u,v}
  %Equal.sym(Nat,W.allowance(body),W.scratch(),room) :
    {W.observe(W.limited_in(body,start(e),m,10n,_)) == W.observe(W.exec(body,start(e),m)) : S.Value}
  {==}

def packed(+e: Entry,+h: H.State,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Nat,+p: Nat,+u: Nat,+v: Nat,
    same: {Inputs{xs,ys,h,i,r,p,u,v} == e : Entry}) ->
  {S.put(0n,machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e),S.blank()) == Proof.result(xs,ys,h,i) : S.Value}:
  %same : {S.put(0n,machine_value(Bool.or(Cmp.is_lt(order(_)),Cmp.is_ge(limit(_))),_),S.blank()) == Proof.result(xs,ys,h,i) : S.Value}
  wrapped(L.missing(i,S.rows(xs)),Nat.is_lt(i,S.rows(ys)),h,S.cell(S.row_at(xs,i),0n),S.cell(S.row_at(ys,i),0n))

def returned(+run: S.Value,+e: Entry,+out: S.Value,
    ran: {run == machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e) : S.Value},
    result: {S.put(0n,machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e),S.blank()) == out : S.Value}) ->
  {S.put(0n,run,S.blank()) == out : S.Value}:
  %Equal.sym(S.Value,run,machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e),ran) :
    {S.put(0n,_,S.blank()) == out : S.Value}
  result

def compiled(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,
    +r: Nat,+p: Nat,+u: Nat,+v: Nat,+m: Nat) ->
  {S.put(0n,W.run(Target.code(),Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m),S.blank()) ==
   Proof.result(xs,ys,H.Hash{a,b,c,d,k},i) : S.Value}:
  +h : H.State = H.Hash{a,b,c,d,k}
  +e : Entry = Inputs{xs,ys,h,i,r,p,u,v}
  %same_code() : {S.put(0n,W.run(_,Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m),S.blank()) == Proof.result(xs,ys,h,i) : S.Value}
  returned(W.run(whole(),Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m),e,Proof.result(xs,ys,h,i),
    Equal.trans(S.Value,W.run(whole(),Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m),W.observe(W.exec(whole(),start(e),m)),
      machine_value(Bool.or(Cmp.is_lt(order(e)),Cmp.is_ge(limit(e))),e),
      launched(whole(),xs,ys,a,b,c,d,k,i,r,p,u,v,m,{==}),machine(e,m)),
    packed(e,h,xs,ys,i,r,p,u,v,{==}))

def Target.execution(first,second,a,b,c,d,k,i,record,owner,data,more,m):
  +xs = first
  +ys = second
  +a = a
  +b = b
  +c = c
  +d = d
  +k = k
  +i = i
  +m = m
  +r = record
  +p = owner
  +u = data
  +v = more
  +code = G.eval(Q.tree(),Q.inputs(xs,ys,a,b,c,d,k,i),S.Modulo{m})
  +out = Proof.result(xs,ys,H.Hash{a,b,c,d,k},i)
  Equal.trans(S.Value,S.put(0n,W.run(Target.code(),Target.inputs(xs,ys,a,b,c,d,k,i,r,p,u,v),m),S.blank()),out,code,
    compiled(xs,ys,a,b,c,d,k,i,r,p,u,v,m),Equal.sym(S.Value,code,out,Proof.source(xs,ys,a,b,c,d,k,i,S.Modulo{m})))
