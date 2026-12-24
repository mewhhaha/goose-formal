import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Backedge.bend as B
import ./Iteration.bend as I
import ./Query.bend as Q
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./IndexKeyChoice.bend as H
import ./ArrayPath.bend as A
import ./ArrayPathChoice.bend as R
import ./Target.bend as T

def either(a: W.Code, b: W.Code) -> W.Code:
  match a:
    case W.End{}: b
    case other: other

# The function as its own entry, or as the body that another compiled
# function calls with four arguments.
def called(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,tail}: called(tail)
    case W.Call{_,4n,body,_}: body
    case W.Call{_,_,_,tail}: called(tail)
    case W.Block{body,tail}: either(called(body),called(tail))
    case W.IfVoid{_,tail}: called(tail)
    case W.If32{_,_,tail}: called(tail)
    case W.If64{_,_,tail}: called(tail)
    case _: W.End{}

def code() -> W.Code:
  either(called(T.code()),T.code())

# A caller passes the whole program record and keeps its static images.
type Place is Data:
  Entry{p: Nat, q: Nat, r: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, d3: Nat}
  Nested{p: Nat, q: Nat, r: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, d3: Nat,
         text: List<&2,Nat>, tokens: List<&2,List<&2,Nat>>, dt: Nat, ht: Nat, dk: Nat, hk: Nat, image: Nat}

def output_record(+r: Nat, a: Nat, b: Nat, c: Bool) -> W.Slot:
  W.Mutable{r,0n,W.Entry{229n,36n,W.Long{a},W.Entry{237n,37n,W.Long{b},W.Entry{245n,38n,W.Flag{c},W.Unknown{}}}}}

def facts(q: Nat, d3: Nat, fs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Record{q,0n,W.Cell{0n,W.Rows{d3,16n,W.Column{0n,0n,W.Dword{},W.Unknown{}},fs},W.Unknown{}}}

def program(p: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, +text: List<&2,Nat>, tokens: List<&2,List<&2,Nat>>,
            dt: Nat, ht: Nat, dk: Nat, hk: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> W.Slot:
  node : W.Slot = W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{20n,3n,W.Dword{},W.Column{24n,4n,W.Dword{},
    W.Column{32n,6n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}}}
  symbol : W.Slot = W.Column{8n,1n,W.Word{},W.Column{40n,5n,W.Word{},W.Column{72n,9n,W.Word{},W.Unknown{}}}}
  token : W.Slot = W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}}
  W.Record{p,0n,W.Cell{0n,W.Header{ht,W.Packed{dt,S.count(text),text}},W.Cell{12n,W.Header{hk,W.Rows{dk,32n,token,tokens}},
    W.Cell{16n,W.Header{h0,W.Rows{d0,64n,node,xs}},W.Cell{20n,W.Header{h1,W.Rows{d1,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},ys}},
    W.Cell{48n,W.Header{h2,W.Rows{d2,112n,symbol,zs}},W.Unknown{}}}}}}}

def inputs(w: Place, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, fs: List<&2,List<&2,Nat>>, a: Nat, b: Nat, c: Bool, i: Nat) -> W.Locals:
  match w:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3}:
      nodes : W.Slot = W.Rows{d0,64n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}},xs}
      types : W.Slot = W.Rows{d1,180n,W.Column{0n,0n,W.Word{},W.Unknown{}},ys}
      symbols : W.Slot = W.Rows{d2,112n,W.Column{8n,1n,W.Word{},W.Column{40n,5n,W.Word{},W.Unknown{}}},zs}
      record : W.Slot = W.Record{p,0n,W.Cell{16n,W.Header{h0,nodes},W.Cell{20n,W.Header{h1,types},W.Cell{48n,W.Header{h2,symbols},W.Unknown{}}}}}
      W.SetAt{3n,W.Long{i},W.SetAt{2n,output_record(r,a,b,c),W.SetAt{1n,facts(q,d3,fs),W.SetAt{0n,record,W.BaseLocals{}}}}}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image}:
      W.SetAt{0n,program(p,d0,h0,d1,h1,d2,h2,text,tokens,dt,ht,dk,hk,xs,ys,zs),W.SetAt{1n,facts(q,d3,fs),W.SetAt{2n,output_record(r,a,b,c),
        W.SetAt{3n,W.Long{i},W.ImageAt{47n,82n,2n,image,[108n,101n,110n],W.BaseLocals{}}}}}}

# A caller also needs to know that every path leaves one Boolean on the
# stack. Any other path has a value that no query can return.
def marker() -> S.Value:
  S.Good{S.Table{Nil{}}}

def flag(top: W.Slot, state: W.State) -> S.Value:
  match top state:
    case W.Flag{b} W.Editing{W.Saved{},fields}: S.apply(~S.pair,S.bit(b),W.snapshot(fields))
    case _ _: marker()

def alone(rest: W.Stack, v: S.Value) -> S.Value:
  match rest:
    case W.EmptyStack{}: v
    case _: marker()

def leaf(stack: W.Stack, state: W.State) -> S.Value:
  match stack:
    case W.Push{top,rest}: alone(rest,flag(top,state))
    case _: marker()

def strict(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,stack,state}: leaf(stack,state)
    case W.Fork{b,yes,no}: S.choose(S.bit(b),strict(yes),strict(no))
    case W.Trap{}: S.Fault{}
    case _: marker()

def seen(w: Place, f: W.Flow) -> S.Value:
  match w:
    case Entry{_,_,_,_,_,_,_,_,_,_}: W.observe_answer(f)
    case Nested{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: strict(f)

# The code runs one unwrapping loop twice. The first call is at the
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
  W.limited_in(code,f,m,limit,W.scratch())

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
  B.body(callee(code()))

def visits(+n: Nat, +ops: W.Code, ls: W.Locals, st: W.State, +m: Nat) -> W.Flow:
  first = W.scheduled(n,ops,ls,st,m)
  W.rounds(n,ops,first,m)

def leave(f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  out : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  run(out,W.leave(run(no,W.leave(f),m,limit)),m,limit)

# The node table is not the first field of a whole program record.
def nodes(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{_,_,W.Cell{16n,h,_}}: h
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{16n,h,_}}}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,rows}: rows
    case _: W.Unknown{}

# The caller has loaded the kind, symbol and left link of node j.
def frame(+xs: List<&2,List<&2,Nat>>, +j: Nat, +x: W.Locals) -> W.Locals:
  +r = W.get(x,0n)
  +head = nodes(r)
  +data = table(nodes(r))
  W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{11n,W.Long{j},W.SetAt{10n,data,W.SetAt{5n,head,
    W.SetAt{6n,W.Full32{D.value(xs,j,11n)},W.SetAt{11n,W.Long{j},W.SetAt{10n,data,W.SetAt{6n,head,
      W.SetAt{5n,W.Full32{D.value(xs,j,2n)},W.SetAt{10n,data,W.SetAt{5n,head,W.SetAt{9n,W.Long{j},x}}}}}}}}}}}}}

# Which of the two walks returns to the caller.
type Phase is Data:
  First{}
  Second{j: Nat}

def after(w: Place, ph: Phase, f: W.Flow, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  match ph:
    case First{}:
      seen(w,run(done(code()),W.leave(run(rest(code()),W.resume(f,x),m,limit)),m,limit))
    case Second{j}:
      seen(w,run(done(code()),W.leave(continue(rest(code()),W.resume(f,frame(xs,j,x)),m,limit)),m,limit))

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

def loop(w: Place, ph: Phase, +limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, i: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  after(w,ph,leave(visits(n,ops(),ready(W.get(x,0n),i,ls),output(W.get(x,2n)),m),m,limit),xs,x,m,limit)

def post(w: Place, ph: Phase, i: Nat, +xs: List<&2,List<&2,Nat>>, +x: W.Locals, m: Nat, limit: Nat) -> S.Value:
  after(w,ph,W.Run{W.BaseLocals{},W.Push{W.Long{i},W.EmptyStack{}},output(W.get(x,2n))},xs,x,m,limit)

def one(+xs: List<&2,List<&2,Nat>>, +t: Nat, +stop: S.Value, again: S.Value) -> S.Value:
  H.visit(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),Nat.is_eq(D.value(xs,t,0n),23n),stop,again)

def next(+xs: List<&2,List<&2,Nat>>, +r: W.Slot, +t: Nat, ls: W.Locals) -> W.Locals:
  +data = table(nodes(r))
  +head = nodes(r)
  W.SetAt{3n,W.Long{L.link(xs,t)},W.SetAt{4n,data,W.SetAt{6n,head,W.SetAt{4n,data,W.SetAt{6n,head,
    W.SetAt{4n,data,W.SetAt{6n,head,ready(r,t,ls)}}}}}}}

def start(+x: W.Locals) -> W.Flow:
  W.Run{x,W.EmptyStack{},output(W.get(x,2n))}

# The flag and the output record after the whole body.
def whole(+w: Place, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, fs: List<&2,List<&2,Nat>>,
          a: Nat, b: Nat, c: Bool, i: Nat, m: Nat, limit: Nat) -> S.Value:
  seen(w,run(code(),start(inputs(w,xs,ys,zs,fs,a,b,c,i)),m,limit))

def first(+w: Place, +i: Nat, +x: W.Locals, +m: Nat, +k: Nat) -> W.Flow:
  visits(k,ops(),ready(W.get(x,0n),i,entry(W.get(x,0n),i,x)),output(W.get(x,2n)),m)

def entered(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +k: Nat) ->
  {whole(w,xs,ys,zs,fs,a,b,c,i,m,1n+k) == after(w,First{},leave(run(W.End{},first(w,i,inputs(w,xs,ys,zs,fs,a,b,c,i),m,k),m,1n+k),m,1n+k),xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k) : S.Value}:
  match w:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image}: {==}

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +k: Nat) ->
  {whole(w,xs,ys,zs,fs,a,b,c,i,m,1n+k) == loop(w,First{},1n+k,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),i,entry(W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),i,inputs(w,xs,ys,zs,fs,a,b,c,i)),m) : S.Value}:
  %I.ended_in(first(w,i,inputs(w,xs,ys,zs,fs,a,b,c,i),m,k),m,1n+k,W.scratch()) :
    {whole(w,xs,ys,zs,fs,a,b,c,i,m,1n+k) == after(w,First{},leave(_,m,1n+k),xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k) : S.Value}
  entered(xs,ys,zs,fs,a,b,c,i,w,m,k)

def exhausted(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +ph: Phase, +t: Nat, +ls: W.Locals) ->
  {loop(w,ph,limit,0n,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m) == one(xs,t,post(w,ph,t,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit),S.Fault{}) : S.Value}:
  match w ph:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3} First{}: {==}
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3} Second{j}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image} First{}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image} Second{j}: {==}

def advance(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +ph: Phase, +t: Nat, +n: Nat, +ls: W.Locals) ->
  {loop(w,ph,limit,1n+n,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m) == one(xs,t,post(w,ph,t,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit),
    loop(w,ph,limit,n,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),L.link(xs,t),next(xs,W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),t,ls),m)) : S.Value}:
  match w ph:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3} First{}: {==}
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3} Second{j}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image} First{}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image} Second{j}: {==}

def step(+xs: List<&2,List<&2,Nat>>, +t: Nat, +n: Nat, +v: S.Value, f: @+u:Nat -> S.Value, ok: {v == K.then(K.unwrap(n,xs,L.link(xs,t)),f) : S.Value}) ->
  {one(xs,t,f(t),v) == K.then(K.unwrap(1n+n,xs,t),f) : S.Value}:
  H.moved(f,Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),18n),Nat.is_eq(D.value(xs,t,0n),23n),t,v,K.unwrap(n,xs,L.link(xs,t)),ok)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +ph: Phase, +t: Nat, +ls: W.Locals) ->
  {loop(w,ph,limit,n,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m) == K.then(K.unwrap(1n+n,xs,t),+u => post(w,ph,u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit)) : S.Value}:
  match n:
    case 0n:
      %step(xs,t,0n,S.Fault{},+u => post(w,ph,u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit),{==}) : {loop(w,ph,limit,0n,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m) == _ : S.Value}
      exhausted(limit,xs,ys,zs,fs,a,b,c,i,w,m,ph,t,ls)
    case 1n+ +k:
      +after = next(xs,W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),t,ls)
      +link = L.link(xs,t)
      %step(xs,t,1n+k,loop(w,ph,limit,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),link,after,m),+u => post(w,ph,u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit),simulate(k,limit,xs,ys,zs,fs,a,b,c,i,w,m,ph,link,after)) :
        {loop(w,ph,limit,1n+k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m) == _ : S.Value}
      advance(limit,xs,ys,zs,fs,a,b,c,i,w,m,ph,t,k,ls)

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

def opened(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +j: Nat, +k: Nat) ->
  {post(w,First{},j,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k) == inspected(xs,ys,zs,fs,b,c,j,after(w,Second{j},leave(run(W.End{},first(w,L.link(xs,j),inputs(w,xs,ys,zs,fs,a,b,c,i),m,k),m,1n+k),m,1n+k),xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k)) : S.Value}:
  match w:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image}: {==}

def reached(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +j: Nat, +k: Nat) ->
  {post(w,First{},j,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k) ==
   inspected(xs,ys,zs,fs,b,c,j,loop(w,Second{j},1n+k,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),L.link(xs,j),entry(W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),L.link(xs,j),inputs(w,xs,ys,zs,fs,a,b,c,i)),m)) : S.Value}:
  %I.ended_in(first(w,L.link(xs,j),inputs(w,xs,ys,zs,fs,a,b,c,i),m,k),m,1n+k,W.scratch()) :
    {post(w,First{},j,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k) == inspected(xs,ys,zs,fs,b,c,j,after(w,Second{j},leave(_,m,1n+k),xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k)) : S.Value}
  opened(xs,ys,zs,fs,a,b,c,i,w,m,j,k)

def field(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +f: Nat, +t: Nat) -> S.Value:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +no = A.miss(b,c)
  H.root(Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(sym,0n),
    R.owner(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.cmp(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),Nat.cmp(s,S.rows(zs)),
      K.clear(64n,D.value(zs,s,5n),2n),Z.compare(D.value(zs,s,1n),0n),A.hit(s,S.word(f),False{}),no),no)

def published(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +j: Nat, +t: Nat) ->
  {post(w,Second{j},t,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,limit) == field(xs,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t) : S.Value}:
  match w:
    case Entry{p,q,r,d0,h0,d1,h1,d2,h2,d3}: {==}
    case Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image}: {==}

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
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat, +j: Nat) ->
  {post(w,First{},j,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+S.rows(xs)) == A.path(xs,ys,zs,fs,b,c,j) : S.Value}:
  +k = S.rows(xs)
  +t = L.link(xs,j)
  +f = D.wide(D.value(xs,j,11n))
  +ls = entry(W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),t,inputs(w,xs,ys,zs,fs,a,b,c,i))
  +go = loop(w,Second{j},1n+k,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),t,ls,m)
  +mid = K.then(K.unwrap(1n+k,xs,t),+u => post(w,Second{j},u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k))
  +out = K.then(K.unwrap(1n+k,xs,t),+u => A.base(xs,zs,fs,f,b,c,u))
  Equal.trans(S.Value,post(w,First{},j,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k),inspected(xs,ys,zs,fs,b,c,j,go),A.path(xs,ys,zs,fs,b,c,j),
    reached(xs,ys,zs,fs,a,b,c,i,w,m,j,k),pathed(xs,ys,zs,fs,b,c,j,go,Equal.trans(S.Value,go,mid,out,simulate(k,1n+k,xs,ys,zs,fs,a,b,c,i,w,m,Second{j},t,ls),
      same(+u => post(w,Second{j},u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k),+u => A.base(xs,zs,fs,f,b,c,u),
        +u => Equal.trans(S.Value,post(w,Second{j},u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k),field(xs,zs,fs,b,c,f,u),A.base(xs,zs,fs,f,b,c,u),
          published(1n+k,xs,ys,zs,fs,a,b,c,i,w,m,j,u),based(xs,zs,fs,b,c,f,u)),K.unwrap(1n+k,xs,t)))))

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +w: Place, +m: Nat) ->
  {whole(w,xs,ys,zs,fs,a,b,c,i,m,1n+S.rows(xs)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +k = S.rows(xs)
  +v = K.unwrap(1n+k,xs,i)
  +ls = entry(W.get(inputs(w,xs,ys,zs,fs,a,b,c,i),0n),i,inputs(w,xs,ys,zs,fs,a,b,c,i))
  +mid = K.then(v,+u => post(w,First{},u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k))
  Equal.trans(S.Value,whole(w,xs,ys,zs,fs,a,b,c,i,m,1n+S.rows(xs)),loop(w,First{},1n+k,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),i,ls,m),A.result(xs,ys,zs,fs,b,c,i),enter(xs,ys,zs,fs,a,b,c,i,w,m,k),
    Equal.trans(S.Value,loop(w,First{},1n+k,k,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),i,ls,m),mid,A.result(xs,ys,zs,fs,b,c,i),simulate(k,1n+k,xs,ys,zs,fs,a,b,c,i,w,m,First{},i,ls),
      same(+u => post(w,First{},u,xs,inputs(w,xs,ys,zs,fs,a,b,c,i),m,1n+k),+u => A.path(xs,ys,zs,fs,b,c,u),+u => visited(xs,ys,zs,fs,a,b,c,i,w,m,u),v)))
