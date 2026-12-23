import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Backedge.bend as B
import ./ChildFrame.bend as P
import ./Iteration.bend as I
import ./Query.bend as Q
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./IndexKeyChoice.bend as H
import ./ArrayPath.bend as A
import ./ArrayPathChoice.bend as R
import ./Target.bend as T

# The caller runs one unwrapping loop twice. The first call is at the
# start. The second is found by its sign-extended argument.
def callee(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Step{_,W.Step{_,W.Call{_,_,body,_}}},_}: body
    case _: W.End{}

def rest(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Step{_,W.Step{_,W.Call{_,_,_,tail}}},_}: tail
    case _: W.End{}

def done(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,tail}: tail
    case _: W.End{}

def calls(code: W.Code) -> Bool:
  match code:
    case W.Step{W.ExtendS32{},W.Call{_,2n,_,_}}: True{}
    case W.Step{_,tail}: calls(tail)
    case W.Call{_,_,_,tail}: calls(tail)
    case W.Block{body,tail}: Bool.or(calls(body),calls(tail))
    case W.IfVoid{_,tail}: calls(tail)
    case W.If32{_,_,tail}: calls(tail)
    case W.If64{_,_,tail}: calls(tail)
    case _: False{}

def run(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,W.allowance(T.code()))

# Resume after the second call, then leave each enclosing block.
def continue(code: W.Code, +f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  match code:
    case W.Step{W.ExtendS32{},W.Call{_,2n,_,tail}}: run(tail,f,m,limit)
    case W.Step{_,tail}: continue(tail,f,m,limit)
    case W.Call{_,_,_,tail}: continue(tail,f,m,limit)
    case W.Block{+inner,+tail}:
      Bool.pick(W.Flow,calls(inner),run(tail,W.leave(continue(inner,f,m,limit)),m,limit),continue(tail,f,m,limit))
    case W.IfVoid{_,tail}: continue(tail,f,m,limit)
    case W.If32{_,_,tail}: continue(tail,f,m,limit)
    case W.If64{_,_,tail}: continue(tail,f,m,limit)
    case _: W.Trap{}

def ops() -> W.Code:
  B.body(callee(T.code()))

def visits(+n: Nat, +ops: W.Code, ls: W.Locals, st: W.State, +m: Nat) -> W.Flow:
  first = W.scheduled(n,ops,ls,st,m)
  W.rounds(n,ops,first,m)

def leave(f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  out : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  run(out,W.leave(run(no,W.leave(f),m,limit)),m,limit)

# The caller has loaded the kind, symbol and left link of node j.
def frame(+xs: List<&2,List<&2,Nat>>, +j: Nat, +x: W.Locals) -> W.Locals:
  +r = W.get(x,0n)
  +head = P.header(r)
  +data = P.rows(r)
  W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{11n,W.Long{j},W.SetAt{10n,data,W.SetAt{5n,head,
    W.SetAt{6n,W.Full32{D.value(xs,j,11n)},W.SetAt{11n,W.Long{j},W.SetAt{10n,data,W.SetAt{6n,head,
      W.SetAt{5n,W.Full32{D.value(xs,j,2n)},W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{9n,W.Long{j},x}}}}}}}}}}}}}

# Which of the two walks returns to the caller.
type Phase is Data:
  First{}
  Second{j: Nat}

def after(ph: Phase, f: W.Flow, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  match ph:
    case First{}:
      W.observe_answer(run(done(T.code()),W.leave(run(rest(T.code()),W.resume(f,x),m,limit)),m,limit))
    case Second{j}:
      W.observe_answer(run(done(T.code()),W.leave(continue(rest(T.code()),W.resume(f,frame(xs,j,x)),m,limit)),m,limit))

def output(s: W.Slot) -> W.State:
  match s:
    case W.Mutable{_,_,fields}: W.Editing{W.Saved{},fields}
    case _: W.Plain{W.Saved{}}

def ready(p: W.Slot, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def entry(r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{i},W.SetAt{5n,W.Saved{},W.SetAt{0n,r,W.SetAt{1n,W.Long{i},W.shared(ls)}}}}

def loop(ph: Phase, +limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  after(ph,leave(visits(n,ops(),ready(W.get(x,0n),i,ls),output(W.get(x,2n)),m),m,limit),xs,x,m,limit)

def post(ph: Phase, i: Nat, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, m: Nat, limit: Nat) -> S.Value:
  after(ph,W.Run{W.BaseLocals{},W.Push{W.Long{i},W.EmptyStack{}},output(W.get(x,2n))},xs,x,m,limit)

def one(+xs: List<&2,List<&2,Nat>>, +t: Nat, +stop: S.Value, again: S.Value) -> S.Value:
  H.visit(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),Nat.is_eq(D.value(xs,t,0n),23n),stop,again)

def next(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, +t: Nat, ls: W.Locals) -> W.Locals:
  +data = P.rows(r)
  +head = P.header(r)
  W.SetAt{3n,W.Long{L.link(xs,t)},W.SetAt{4n,data,W.SetAt{6n,head,W.SetAt{4n,data,W.SetAt{6n,head,
    W.SetAt{4n,data,W.SetAt{6n,head,ready(r,t,ls)}}}}}}}

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +k: Nat) ->
  {W.answer_in(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) == loop(First{},1n+k,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),i,entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),i,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)),m) : S.Value}:
  +x = T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)
  +f = visits(k,ops(),ready(W.get(x,0n),i,entry(W.get(x,0n),i,x)),output(W.get(x,2n)),m)
  %I.ended_in(f,m,1n+k,W.allowance(T.code())) :
    {W.answer_in(T.code(),x,m,1n+k) == after(First{},leave(_,m,1n+k),xs,x,m,1n+k) : S.Value}
  {==}

def exhausted(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +ph: Phase, +t: Nat, +ls: W.Locals) ->
  {loop(ph,limit,0n,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == one(xs,t,post(ph,t,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),S.Fault{}) : S.Value}:
  match ph:
    case First{}: {==}
    case Second{j}: {==}

def advance(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +ph: Phase, +t: Nat, +n: Nat, +ls: W.Locals) ->
  {loop(ph,limit,1n+n,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == one(xs,t,post(ph,t,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),
    loop(ph,limit,n,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),L.link(xs,t),next(xs,W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,ls),m)) : S.Value}:
  match ph:
    case First{}: {==}
    case Second{j}: {==}

def step(+xs: List<&2,List<&2,Nat>>, +t: Nat, +n: Nat, +v: S.Value, f: @+u:Nat -> S.Value, ok: {v == K.then(K.unwrap(n,xs,L.link(xs,t)),f) : S.Value}) ->
  {one(xs,t,f(t),v) == K.then(K.unwrap(1n+n,xs,t),f) : S.Value}:
  H.moved(f,Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),Nat.is_eq(D.value(xs,t,0n),23n),t,v,K.unwrap(n,xs,L.link(xs,t)),ok)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +ph: Phase, +t: Nat, +ls: W.Locals) ->
  {loop(ph,limit,n,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == K.then(K.unwrap(1n+n,xs,t),+u => post(ph,u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)) : S.Value}:
  match n:
    case 0n:
      %step(xs,t,0n,S.Fault{},+u => post(ph,u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),{==}) : {loop(ph,limit,0n,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == _ : S.Value}
      exhausted(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,ph,t,ls)
    case 1n+ +k:
      +after = next(xs,W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,ls)
      +link = L.link(xs,t)
      %step(xs,t,1n+k,loop(ph,limit,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),link,after,m),+u => post(ph,u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),simulate(k,limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,ph,link,after)) :
        {loop(ph,limit,1n+k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == _ : S.Value}
      advance(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,ph,t,k,ls)

def other(+xs: List<&2,List<&2,Nat>>, +j: Nat, go: S.Value, no: S.Value) -> S.Value:
  R.base(Nat.cmp(j,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n),
    Z.compare32(D.value(xs,j,7n),0n),go,no)

def name(+ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat) -> S.Value:
  +u = D.value(zs,s,1n)
  R.name(Nat.cmp(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),10n),Z.compare(u,0n),Nat.cmp(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),6n),
    Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),s)

def inspected(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat, +go: S.Value) -> S.Value:
  +sym = D.value(xs,j,11n)
  H.node(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Z.compare32(sym,0n),
    name(ys,zs,fs,D.wide(sym)),other(xs,j,go,A.miss(b,c)),A.miss(b,c))

def reached(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +k: Nat) ->
  {post(First{},j,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) ==
   inspected(xs,ys,zs,fs,b,c,j,loop(Second{j},1n+k,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),L.link(xs,j),entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)),m)) : S.Value}:
  +f = visits(k,ops(),ready(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3))),output(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),2n)),m)
  %I.ended_in(f,m,1n+k,W.allowance(T.code())) :
    {post(First{},j,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) == inspected(xs,ys,zs,fs,b,c,j,after(Second{j},leave(_,m,1n+k),xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k)) : S.Value}
  {==}

def field(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +f: Nat, +t: Nat) -> S.Value:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +no = A.miss(b,c)
  H.root(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(sym,0n),
    R.owner(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),Nat.cmp(s,S.rows(zs)),
      K.clear(64n,D.value(zs,s,5n),2n),Z.compare(D.value(zs,s,1n),0n),A.hit(s,S.word(f),False{}),no),no)

def published(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat) ->
  {post(Second{j},t,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit) == field(xs,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t) : S.Value}:
  {==}

def based(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +f: Nat, +t: Nat) ->
  {field(xs,zs,fs,b,c,f,t) == A.base(xs,zs,fs,f,b,c,t) : S.Value}:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +no = A.miss(b,c)
  +name = Nat.is_eq(D.wide(D.value(xs,t,2n)),17n)
  %R.rooted(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),name,Z.compare32(sym,0n),A.symbol(zs,fs,s,f,b,c),no) :
    {field(xs,zs,fs,b,c,f,t) == _ : S.Value}
  %R.owned(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),Nat.cmp(s,S.rows(zs)),
      K.clear(64n,D.value(zs,s,5n),2n),Z.compare(D.value(zs,s,1n),0n),s,f,b,c) :
    {field(xs,zs,fs,b,c,f,t) == H.root(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),name,Z.compare32(sym,0n),_,no) : S.Value}
  {==}

def pathed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat, +go: S.Value,
           ok: {go == K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,D.wide(D.value(xs,j,11n)),b,c,t)) : S.Value}) ->
  {inspected(xs,ys,zs,fs,b,c,j,go) == A.path(xs,ys,zs,fs,b,c,j) : S.Value}:
  +sym = Z.compare32(D.value(xs,j,11n),0n)
  +s = D.wide(D.value(xs,j,11n))
  +u = D.value(zs,s,1n)
  +kind = D.wide(D.value(xs,j,2n))
  +left = Z.compare32(D.value(xs,j,7n),0n)
  +no = A.miss(b,c)
  %ok : {inspected(xs,ys,zs,fs,b,c,j,go) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(j,0n)),no,S.within(Nat.is_lt(j,S.rows(xs)),
    Bool.pick(S.Value,A.named(Nat.is_eq(kind,17n),sym),A.name(ys,zs,fs,s),Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(kind,21n),sym),Bool.not(Cmp.is_lt(left))),_,no)))) : S.Value}
  %R.selected(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(kind,17n),sym,Nat.is_eq(kind,21n),left,A.name(ys,zs,fs,s),go,no) :
    {inspected(xs,ys,zs,fs,b,c,j,go) == _ : S.Value}
  %R.typed(Nat.cmp(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),10n),Z.compare(u,0n),Nat.cmp(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),6n),
      Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),s) :
    {inspected(xs,ys,zs,fs,b,c,j,go) == H.node(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(kind,17n),sym,_,other(xs,j,go,no),no) : S.Value}
  {==}

# Replace the continuation at the endpoint of a walk.
def same(f: @+i:Nat -> S.Value, g: @+i:Nat -> S.Value, ok: @+i:Nat -> {f(i) == g(i) : S.Value}, v: S.Value) ->
  {K.then(v,f) == K.then(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{i}}: ok(i)
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def visited(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat) ->
  {post(First{},j,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+S.rows(xs)) == A.path(xs,ys,zs,fs,b,c,j) : S.Value}:
  +k = S.rows(xs)
  +t = L.link(xs,j)
  +f = D.wide(D.value(xs,j,11n))
  +ls = entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3))
  +go = loop(Second{j},1n+k,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m)
  +mid = K.then(K.unwrap(1n+k,xs,t),+u => post(Second{j},u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k))
  +out = K.then(K.unwrap(1n+k,xs,t),+u => A.base(xs,zs,fs,f,b,c,u))
  Equal.trans(S.Value,post(First{},j,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k),inspected(xs,ys,zs,fs,b,c,j,go),A.path(xs,ys,zs,fs,b,c,j),
    reached(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,k),pathed(xs,ys,zs,fs,b,c,j,go,Equal.trans(S.Value,go,mid,out,simulate(k,1n+k,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,Second{j},t,ls),
      same(+u => post(Second{j},u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k),+u => A.base(xs,zs,fs,f,b,c,u),
        +u => Equal.trans(S.Value,post(Second{j},u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k),field(xs,zs,fs,b,c,f,u),A.base(xs,zs,fs,f,b,c,u),
          published(1n+k,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,u),based(xs,zs,fs,b,c,f,u)),K.unwrap(1n+k,xs,t)))))

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat) ->
  {W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +k = S.rows(xs)
  +v = K.unwrap(1n+k,xs,i)
  +ls = entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),i,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3))
  +mid = K.then(v,+u => post(First{},u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k))
  Equal.trans(S.Value,W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs),loop(First{},1n+k,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),i,ls,m),A.result(xs,ys,zs,fs,b,c,i),enter(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,k),
    Equal.trans(S.Value,loop(First{},1n+k,k,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),i,ls,m),mid,A.result(xs,ys,zs,fs,b,c,i),simulate(k,1n+k,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,First{},i,ls),
      same(+u => post(First{},u,xs,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k),+u => A.path(xs,ys,zs,fs,b,c,u),+u => visited(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,u),v)))
