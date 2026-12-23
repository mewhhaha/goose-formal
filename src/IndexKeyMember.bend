import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Backedge.bend as B
import ./ChildFrame.bend as P
import ./Iteration.bend as I
import ./Query.bend as Q
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./IndexKeyMachine.bend as M
import ./IndexKeyChoice.bend as H
import ./Guard.bend as G
import ./Target.bend as T

# Locate the second unwrapping call below the enclosing blocks.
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

def body(code: W.Code) -> W.Code:
  match code:
    case W.Step{W.ExtendS32{},W.Call{_,2n,callee,_}}: callee
    case W.Step{_,tail}: body(tail)
    case W.Call{_,_,_,tail}: body(tail)
    case W.Block{+inner,tail}: Bool.pick(W.Code,calls(inner),body(inner),body(tail))
    case W.IfVoid{_,tail}: body(tail)
    case W.If32{_,_,tail}: body(tail)
    case W.If64{_,_,tail}: body(tail)
    case _: W.End{}

# Resume after that call, then leave each enclosing block in turn.
def continue(code: W.Code, +f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  match code:
    case W.Step{W.ExtendS32{},W.Call{_,2n,_,tail}}: M.run(tail,f,m,limit)
    case W.Step{_,tail}: continue(tail,f,m,limit)
    case W.Call{_,_,_,tail}: continue(tail,f,m,limit)
    case W.Block{+inner,+tail}:
      Bool.pick(W.Flow,calls(inner),M.run(tail,W.leave(continue(inner,f,m,limit)),m,limit),continue(tail,f,m,limit))
    case W.IfVoid{_,tail}: continue(tail,f,m,limit)
    case W.If32{_,_,tail}: continue(tail,f,m,limit)
    case W.If64{_,_,tail}: continue(tail,f,m,limit)
    case _: W.Trap{}

def after(f: W.Flow, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  W.observe_answer(M.run(M.done(T.code()),W.leave(continue(M.rest(T.code()),W.resume(f,ls),m,limit)),m,limit))

def ops() -> W.Code:
  B.body(body(T.code()))

# The caller has loaded the kind and symbol of node j.
def frame(+xs: List<&2,List<&2,Nat>>, +j: Nat, +x: W.Locals) -> W.Locals:
  +r = W.get(x,0n)
  +head = P.header(r)
  +data = P.rows(r)
  W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{10n,data,W.SetAt{5n,head,
    W.SetAt{6n,W.Full32{D.value(xs,j,11n)},W.SetAt{11n,W.Long{j},W.SetAt{10n,data,W.SetAt{6n,head,
      W.SetAt{5n,W.Full32{D.value(xs,j,2n)},W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{9n,W.Long{j},x}}}}}}}}}}}}

def ready(p: W.Slot, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def entry(r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{i},W.SetAt{5n,W.Saved{},W.SetAt{0n,r,W.SetAt{1n,W.Long{i},W.shared(ls)}}}}

def loop(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: W.Locals, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  after(M.leave(M.visits(n,ops(),ready(W.get(x,0n),i,ls),M.output(W.get(x,2n)),m),5n,m,limit),frame(xs,j,x),m,limit)

def safe(+zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat, yes: S.Value, no: S.Value) -> S.Value:
  H.stable(Cmp.is_lt(Z.compare(s,0n)),Cmp.is_ge(Z.compare(s,S.rows(zs))),Nat.cmp(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),130n),
    Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),4n),yes,no)

def other(+xs: List<&2,List<&2,Nat>>, +j: Nat, go: S.Value, no: S.Value) -> S.Value:
  H.member(Nat.cmp(j,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n),
    Z.compare32(D.value(xs,j,7n),0n),go,no)

def inspected(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat, +go: S.Value) -> S.Value:
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +next = other(xs,j,go,K.miss(b,c))
  H.node(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Z.compare32(sym,0n),
    safe(zs,fs,s,K.hit(s,S.boundary(True{},0n),S.bit(False{})),next),next,K.miss(b,c))

def reached(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +k: Nat) ->
  {M.post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) ==
   inspected(xs,zs,fs,b,c,j,loop(1n+k,k,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),L.link(xs,j),entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)),m)) : S.Value}:
  +f = M.visits(k,ops(),ready(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),L.link(xs,j),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3))),M.output(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),2n)),m)
  %I.ended_in(f,m,1n+k,W.allowance(T.code())) :
    {M.post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) == inspected(xs,zs,fs,b,c,j,after(M.leave(_,5n,m,1n+k),frame(xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)),m,1n+k)) : S.Value}
  {==}

def post(t: Nat, +xs: List<&2,List<&2,Nat>>, +j: Nat, +x: W.Locals, m: Nat, limit: Nat) -> S.Value:
  after(W.Run{W.BaseLocals{},W.Push{W.Long{t},W.EmptyStack{}},M.output(W.get(x,2n))},frame(xs,j,x),m,limit)

def one(+xs: List<&2,List<&2,Nat>>, +t: Nat, +stop: S.Value, again: S.Value) -> S.Value:
  H.visit(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),Nat.is_eq(D.value(xs,t,0n),23n),stop,again)

def next(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, +t: Nat, ls: W.Locals) -> W.Locals:
  +data = P.rows(r)
  +head = P.header(r)
  W.SetAt{3n,W.Long{L.link(xs,t)},W.SetAt{4n,data,W.SetAt{6n,head,W.SetAt{4n,data,W.SetAt{6n,head,
    W.SetAt{4n,data,W.SetAt{6n,head,ready(r,t,ls)}}}}}}}

def exhausted(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(limit,0n,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == one(xs,t,post(t,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),S.Fault{}) : S.Value}:
  {==}

def advance(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat, +n: Nat, +ls: W.Locals) ->
  {loop(limit,1n+n,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == one(xs,t,post(t,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),
    loop(limit,n,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),L.link(xs,t),next(xs,W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,ls),m)) : S.Value}:
  {==}

def field(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +b: Nat, +c: Bool, +f: Nat, +t: Nat) -> S.Value:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +no = K.miss(b,c)
  +u = D.value(zs,s,1n)
  kind = H.kind(Z.compare(u,0n),Nat.cmp(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),7n),s,f)
  own = K.clear(32n,D.value(fs,s,0n),2n)
  H.root(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(sym,0n),
    safe(zs,fs,s,H.direct(Nat.cmp(s,S.rows(fs)),Nat.cmp(s,S.rows(zs)),own,kind,no),no),no)

def published(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat) ->
  {post(t,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit) == field(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t) : S.Value}:
  {==}

# Relate each decision to the table specification.
def based(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +b: Nat, +c: Bool, +f: Nat, +t: Nat) ->
  {field(xs,ys,zs,fs,b,c,f,t) == K.base(xs,ys,zs,fs,b,c,f,t) : S.Value}:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +no = K.miss(b,c)
  +u = D.value(zs,s,1n)
  +sign = Z.compare(u,0n)
  +order = Nat.cmp(u,S.rows(ys))
  +ref = Nat.is_eq(D.value(ys,u,0n),7n)
  +own = K.clear(32n,D.value(fs,s,0n),2n)
  +name = Nat.is_eq(D.wide(D.value(xs,t,2n)),17n)
  +in_facts = Nat.cmp(s,S.rows(fs))
  +in_syms = Nat.cmp(s,S.rows(zs))
  +found = K.typed(ys,u,s,f)
  %H.typed(sign,order,ref,s,f) :
    {field(xs,ys,zs,fs,b,c,f,t) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(t,0n)),no,S.within(Nat.is_lt(t,S.rows(xs)),
      Bool.pick(S.Value,Bool.and(Bool.and(name,Bool.not(Cmp.is_lt(Z.compare32(sym,0n)))),Bool.and(K.safe(zs,fs,s),own)),_,no))) : S.Value}
  +raw = H.kind(sign,order,ref,s,f)
  %H.rooted(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),name,Z.compare32(sym,0n),Bool.and(K.safe(zs,fs,s),own),raw,no) :
    {field(xs,ys,zs,fs,b,c,f,t) == _ : S.Value}
  %H.owner(Z.compare(s,0n),Z.compare(s,S.rows(zs)),in_syms,K.clear(64n,D.value(zs,s,5n),130n),
      Z.compare(s,S.rows(fs)),in_facts,K.clear(32n,D.value(fs,s,0n),4n),own,raw,no,G.covered(s,S.rows(zs)),G.covered(s,S.rows(fs))) :
    {field(xs,ys,zs,fs,b,c,f,t) == H.root(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),name,Z.compare32(sym,0n),_,no) : S.Value}
  {==}

def keyed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +b: Nat, +c: Bool, +j: Nat, +go: S.Value,
          ok: {go == K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t)) : S.Value}) ->
  {inspected(xs,zs,fs,b,c,j,go) == K.key(xs,ys,zs,fs,b,c,j) : S.Value}:
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +kind = D.wide(D.value(xs,j,2n))
  +hit = K.hit(s,S.boundary(True{},0n),S.bit(False{}))
  +no = K.miss(b,c)
  +next = other(xs,j,go,no)
  +out = Bool.pick(S.Value,Cmp.is_lt(Z.compare(j,0n)),no,S.within(Nat.is_lt(j,S.rows(xs)),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,17n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),K.safe(zs,fs,s))),hit,
      Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,21n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),
        Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n))))),go,no))))
  %ok : {inspected(xs,zs,fs,b,c,j,go) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(j,0n)),no,S.within(Nat.is_lt(j,S.rows(xs)),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,17n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),K.safe(zs,fs,s))),hit,
      Bool.pick(S.Value,Bool.and(Nat.is_eq(kind,21n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),
        Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n))))),_,no)))) : S.Value}
  %H.selected(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(kind,17n),Z.compare32(sym,0n),K.safe(zs,fs,s),
      Nat.is_eq(kind,21n),Z.compare32(D.value(xs,j,7n),0n),hit,go,no) :
    {inspected(xs,zs,fs,b,c,j,go) == _ : S.Value}
  %H.symbol(Z.compare(s,0n),Z.compare(s,S.rows(zs)),Nat.cmp(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),130n),
      Z.compare(s,S.rows(fs)),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),4n),hit,next,G.covered(s,S.rows(zs)),G.covered(s,S.rows(fs))) :
    {inspected(xs,zs,fs,b,c,j,go) == H.node(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(kind,17n),Z.compare32(sym,0n),_,next,no) : S.Value}
  {==}

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat, +n: Nat, +limit: Nat, +v: S.Value,
         ok: {v == K.then(K.unwrap(n,xs,L.link(xs,t)),+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)) : S.Value}) ->
  {one(xs,t,post(t,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),v) == K.then(K.unwrap(1n+n,xs,t),+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)) : S.Value}:
  H.moved((+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)),Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),
    Nat.is_eq(D.value(xs,t,0n),23n),t,v,K.unwrap(n,xs,L.link(xs,t)),ok)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +t: Nat, +ls: W.Locals) ->
  {loop(limit,n,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == K.then(K.unwrap(1n+n,xs,t),+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,t,0n,limit,S.Fault{},{==}) : {loop(limit,0n,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == _ : S.Value}
      exhausted(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,t,ls)
    case 1n+ +k:
      +after = next(xs,W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,ls)
      +link = L.link(xs,t)
      %step(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,t,1n+k,limit,loop(limit,k,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),link,after,m),simulate(k,limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,link,after)) :
        {loop(limit,1n+k,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m) == _ : S.Value}
      advance(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,t,k,ls)

# Replace the continuation at the endpoint of either walk.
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

# The two walks and the code following each of them.
def finished(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +v: S.Value) ->
  {K.then(v,+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit)) == K.then(v,+u => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u)) : S.Value}:
  same(+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),+u => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u),
    +u => Equal.trans(S.Value,post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),field(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u),
      K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u),published(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,u),
      based(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u)),v)

def visited(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat) ->
  {M.post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+S.rows(xs)) == K.key(xs,ys,zs,fs,b,c,j) : S.Value}:
  +k = S.rows(xs)
  +t = L.link(xs,j)
  +ls = entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),t,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3))
  +go = loop(1n+k,k,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),t,ls,m)
  +mid = K.then(K.unwrap(1n+k,xs,t),+u => post(u,xs,j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k))
  +out = K.then(K.unwrap(1n+k,xs,t),+u => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),u))
  Equal.trans(S.Value,M.post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k),inspected(xs,zs,fs,b,c,j,go),K.key(xs,ys,zs,fs,b,c,j),
    reached(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,k),keyed(xs,ys,zs,fs,b,c,j,go,
      Equal.trans(S.Value,go,mid,out,simulate(k,1n+k,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,t,ls),finished(1n+k,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,K.unwrap(1n+k,xs,t)))))

def continued(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, v: S.Value) ->
  {M.resume(v,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+S.rows(xs)) == K.then(v,+j => K.key(xs,ys,zs,fs,b,c,j)) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{j}}: visited(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j)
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

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat) ->
  {W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  Equal.trans(S.Value,W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs),M.resume(L.result(xs,ys,i),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+S.rows(xs)),
    K.result(xs,ys,zs,fs,b,c,i),M.walked(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m),continued(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,L.result(xs,ys,i)))
