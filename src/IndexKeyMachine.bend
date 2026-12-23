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
import ./Target.bend as T

# The caller of the two unwrapping loops. first/last split it at the
# first call. The other call is found by its sign-extended argument.
def cast(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Step{_,W.Step{_,W.Call{_,_,callee,_}}},_}: callee
    case _: W.End{}

def rest(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Step{_,W.Step{_,W.Call{_,_,_,tail}}},_}: tail
    case _: W.End{}

def done(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,tail}: tail
    case _: W.End{}

def run(+code: W.Code, f: W.Flow, +m: Nat, +limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,W.allowance(T.code()))

def ops() -> W.Code:
  B.body(cast(T.code()))

# One activation of a walk, with an arbitrary record under construction.
def visits(+n: Nat, +ops: W.Code, ls: W.Locals, st: W.State, +m: Nat) -> W.Flow:
  first = W.scheduled(n,ops,ls,st,m)
  W.rounds(n,ops,first,m)

def leave(f: W.Flow, sp: Nat, +m: Nat, +limit: Nat) -> W.Flow:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  out : W.Code = W.Step{W.Get{sp},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  run(out,W.leave(run(no,W.leave(f),m,limit)),m,limit)

# Continue the caller after the outer cast walk.
def after(f: W.Flow, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  W.observe_answer(run(done(T.code()),W.leave(run(rest(T.code()),W.resume(f,ls),m,limit)),m,limit))

def Tables() -> Type:
  List<&2,List<&2,Nat>>

type Input is Data:
  Input{xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, fs: List<&2,List<&2,Nat>>,
        a: Nat, b: Nat, c: Bool, i: Nat, p: Nat, q: Nat, r: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, d3: Nat}

def nodes(x: Input) -> List<&2,List<&2,Nat>>:
  match x:
    case Input{xs,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}: xs

def locals(x: Input) -> W.Locals:
  match x:
    case Input{xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3}: T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)

def output(s: W.Slot) -> W.State:
  match s:
    case W.Mutable{_,_,fields}: W.Editing{W.Saved{},fields}
    case _: W.Plain{W.Saved{}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{j},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def entry(r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{3n,W.Long{i},W.SetAt{7n,W.Saved{},W.SetAt{0n,r,W.SetAt{1n,W.Long{i},W.shared(ls)}}}}}

def loop(+limit: Nat, n: Nat, +x: W.Locals, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  after(leave(visits(n,ops(),ready(W.get(x,0n),j,ls),output(W.get(x,2n)),m),7n,m,limit),x,m,limit)

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +k: Nat) ->
  {W.answer_in(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+k) ==
   loop(1n+k,k,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),i,
     entry(W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),i,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)),m) : S.Value}:
  +x = T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)
  +r = W.get(x,0n)
  +f = visits(k,ops(),ready(r,i,entry(r,i,x)),output(W.get(x,2n)),m)
  %I.ended_in(f,m,1n+k,W.allowance(T.code())) :
    {W.answer_in(T.code(),x,m,1n+k) == after(leave(_,7n,m,1n+k),x,m,1n+k) : S.Value}
  {==}

# The caller has only the unwrapped node left to inspect.
def post(j: Nat, +x: W.Locals, m: Nat, limit: Nat) -> S.Value:
  after(W.Run{W.BaseLocals{},W.Push{W.Long{j},W.EmptyStack{}},output(W.get(x,2n))},x,m,limit)

def compare(+su: Bool, +du: Bool, +order: Cmp, +stop: S.Value, +go: S.Value) -> S.Value:
  +diff = Bool.pick(Bool,su,Bool.not(du),du)
  +extra = S.choose(S.bit(Bool.not(su)),stop,S.choose(S.bit(du),stop,
    S.choose(S.bit(Cmp.is_le(order)),stop,go)))
  S.choose(S.bit(diff),extra,S.choose(S.bit(Cmp.is_ge(order)),go,extra))

def check(dn: Bool, sn: Bool, +d: Cmp, +s: Cmp, dint: Bool, sint: Bool, +stop: S.Value, v: S.Value) -> S.Value:
  fields = Q.load(1n,s,Q.load(1n,d,Q.load(0n,s,Q.load(0n,d,v))))
  src = Q.load(1n,s,S.choose(S.bit(Bool.not(Bool.not(sint))),fields,stop))
  dst = Q.load(1n,d,S.choose(S.bit(Bool.not(dint)),stop,src))
  S.choose(S.bit(dn),stop,S.choose(S.bit(sn),stop,dst))

def types(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +stop: S.Value, v: S.Value) -> S.Value:
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,L.link(xs,i),10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  check(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.cmp(d,S.rows(ys)),Nat.cmp(s,S.rows(ys)),
    Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),stop,
    compare(L.unsigned(D.value(ys,s,5n)),L.unsigned(D.value(ys,d,5n)),Z.compare(D.value(ys,d,2n),D.value(ys,s,2n)),
      stop,v))

def enters(sign: Cmp, +order: Cmp, cast: Bool, left: Cmp, child: Cmp, +stop: S.Value, v: S.Value) -> S.Value:
  go = Q.load(1n,order,Q.load(0n,order,Q.load(1n,child,v)))
  test = Q.load(1n,order,S.choose(S.bit(Bool.not(Cmp.is_ge(left))),stop,go))
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(cast),test,stop)),stop)

def one(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +stop: S.Value, v: S.Value) -> S.Value:
  enters(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),
    Z.compare32(D.value(xs,i,7n),0n),Nat.cmp(L.link(xs,i),S.rows(xs)),stop,types(xs,ys,i,stop,Q.load(0n,Nat.cmp(i,S.rows(xs)),v)))

def exhausted(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +ls: W.Locals) ->
  {loop(limit,0n,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),j,ls,m) ==
   one(xs,ys,j,post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),S.Fault{}) : S.Value}:
  {==}

def node(+r: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,P.rows(r),W.SetAt{9n,P.header(r),ls}}

def probe(+r: W.Slot, reg: Nat, id: Nat, ls: W.Locals) -> W.Locals:
  +head = P.second(r)
  W.SetAt{5n,W.Long{id},W.SetAt{4n,P.data(head),W.SetAt{reg,head,ls}}}

def back(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: W.Slot, +i: Nat, ls: W.Locals) -> W.Locals:
  +j = L.link(xs,i)
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,j,10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  +head = P.header(r)
  +base = P.rows(r)
  +ty = P.second(r)
  start = node(r,node(r,node(r,ready(r,i,ls))))
  dest : W.Locals = W.SetAt{4n,base,W.SetAt{10n,head,W.SetAt{9n,W.Full32{dst},start}}}
  child : W.Locals = W.SetAt{5n,W.Long{j},W.SetAt{6n,W.Long{i},W.SetAt{5n,base,W.SetAt{10n,head,dest}}}}
  read : W.Locals = W.SetAt{10n,W.Full32{src},child}
  kinds = probe(r,11n,s,probe(r,11n,d,read))
  su : W.Locals = W.SetAt{11n,W.Flag{L.unsigned(D.value(ys,s,5n))},probe(r,11n,s,kinds)}
  du : W.Locals = W.SetAt{12n,W.Flag{L.unsigned(D.value(ys,d,5n))},probe(r,12n,d,su)}
  sb : W.Locals = W.SetAt{4n,W.Long{D.value(ys,s,2n)},probe(r,13n,s,du)}
  db : W.Locals = W.SetAt{5n,W.Long{D.value(ys,d,2n)},W.SetAt{6n,W.Long{d},W.SetAt{5n,P.data(ty),W.SetAt{10n,ty,sb}}}}
  W.SetAt{3n,W.Long{j},W.SetAt{5n,W.Long{i},node(r,db)}}

def advance(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +n: Nat, +ls: W.Locals) ->
  {loop(limit,1n+n,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),j,ls,m) ==
   one(xs,ys,j,post(j,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit),
     loop(limit,n,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),L.link(xs,j),back(xs,ys,W.get(T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),0n),j,ls),m)) : S.Value}:
  {==}

# Continue with the unwrapped node, or propagate a failed walk.
def resume(v: S.Value, x: W.Locals, m: Nat, limit: Nat) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: post(i,x,m,limit)
    case _: S.Fault{}

def widen(+su: Bool, +du: Bool, +order: Cmp, +i: Nat, +v: S.Value, +x: W.Locals, +m: Nat, +limit: Nat) ->
  {compare(su,du,order,post(i,x,m,limit),resume(v,x,m,limit)) ==
   resume(Bool.pick(S.Value,L.widening(su,du,order),v,S.word(i)),x,m,limit) : S.Value}:
  match su du order:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def decide(+dn: Bool, +sn: Bool, +d: Cmp, +s: Cmp, +a: Bool, +b: Bool, +wide: Bool, +i: Nat, +v: S.Value,
           +go: S.Value, +x: W.Locals, +m: Nat, +limit: Nat,
           ok: {go == resume(Bool.pick(S.Value,wide,v,S.word(i)),x,m,limit) : S.Value}) ->
  {check(dn,sn,d,s,a,b,post(i,x,m,limit),go) ==
   resume(L.decide(dn,sn,Cmp.is_lt(d),Cmp.is_lt(s),a,b,wide,i,v),x,m,limit) : S.Value}:
  match dn sn d s a b:
    case True{} _ _ _ _ _: {==}
    case False{} True{} _ _ _ _: {==}
    case False{} False{} EQ{} _ _ _: {==}
    case False{} False{} GT{} _ _ _: {==}
    case False{} False{} LT{} _ False{} _: {==}
    case False{} False{} LT{} EQ{} True{} _: {==}
    case False{} False{} LT{} GT{} True{} _: {==}
    case False{} False{} LT{} LT{} True{} False{}: {==}
    case False{} False{} LT{} LT{} True{} True{}: ok

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value, +x: W.Locals, +m: Nat, +limit: Nat) ->
  {types(xs,ys,i,post(i,x,m,limit),resume(v,x,m,limit)) ==
   resume(L.types(ys,D.value(xs,i,10n),D.value(xs,L.link(xs,i),10n),i,v),x,m,limit) : S.Value}:
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,L.link(xs,i),10n)
  +d = D.wide(dst)
  +s = D.wide(src)
  +su = L.unsigned(D.value(ys,s,5n))
  +du = L.unsigned(D.value(ys,d,5n))
  +order = Z.compare(D.value(ys,d,2n),D.value(ys,s,2n))
  decide(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.cmp(d,S.rows(ys)),Nat.cmp(s,S.rows(ys)),
    Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),L.cast(ys,d,s),i,v,
    compare(su,du,order,post(i,x,m,limit),resume(v,x,m,limit)),x,m,limit,widen(su,du,order,i,v,x,m,limit))

def terminal(+order: Cmp, +v: S.Value, +out: S.Value, +x: W.Locals, +m: Nat, +limit: Nat, ok: {v == resume(out,x,m,limit) : S.Value}) ->
  {Q.load(1n,order,v) == resume(S.within(Cmp.is_lt(order),out),x,m,limit) : S.Value}:
  match order:
    case LT{}: ok
    case EQ{}: {==}
    case GT{}: {==}

def start(+sign: Cmp, +order: Cmp, +cast: Bool, +left: Cmp, +child: Cmp, +i: Nat, +v: S.Value,
          f: @+x:S.Value -> S.Value, +out: S.Value, +x: W.Locals, +m: Nat, +limit: Nat, ok: {f(v) == resume(out,x,m,limit) : S.Value}) ->
  {enters(sign,order,cast,left,child,post(i,x,m,limit),f(Q.load(0n,order,v))) ==
   resume(L.step(Cmp.is_lt(sign),Cmp.is_lt(order),cast,Cmp.is_lt(left),Cmp.is_lt(child),i,out),x,m,limit) : S.Value}:
  match sign order cast left:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case EQ{} LT{} False{} _: {==}
    case EQ{} LT{} True{} LT{}: {==}
    case EQ{} LT{} True{} EQ{}: terminal(child,f(v),out,x,m,limit,ok)
    case EQ{} LT{} True{} GT{}: terminal(child,f(v),out,x,m,limit,ok)
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case GT{} LT{} False{} _: {==}
    case GT{} LT{} True{} LT{}: {==}
    case GT{} LT{} True{} EQ{}: terminal(child,f(v),out,x,m,limit,ok)
    case GT{} LT{} True{} GT{}: terminal(child,f(v),out,x,m,limit,ok)

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +n: Nat, +v: S.Value, +x: W.Locals, +m: Nat, +limit: Nat,
         ok: {v == resume(L.scan(n,xs,ys,L.link(xs,i)),x,m,limit) : S.Value}) ->
  {one(xs,ys,i,post(i,x,m,limit),v) == resume(L.scan(1n+n,xs,ys,i),x,m,limit) : S.Value}:
  +j = L.link(xs,i)
  +out = L.scan(n,xs,ys,j)
  +stop = post(i,x,m,limit)
  %Equal.sym(S.Value,v,resume(out,x,m,limit),ok) : {one(xs,ys,i,stop,_) == resume(L.scan(1n+n,xs,ys,i),x,m,limit) : S.Value}
  start(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),
    Z.compare32(D.value(xs,i,7n),0n),Nat.cmp(j,S.rows(xs)),i,resume(out,x,m,limit),+w => types(xs,ys,i,stop,w),
    L.types(ys,D.value(xs,i,10n),D.value(xs,j,10n),i,out),x,m,limit,checked(xs,ys,i,out,x,m,limit))

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat, +j: Nat, +ls: W.Locals) ->
  {loop(limit,n,T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),j,ls,m) == resume(L.scan(1n+n,xs,ys,j),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,limit) : S.Value}:
  match n:
    case 0n:
      +x = T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)
      %step(xs,ys,j,0n,S.Fault{},x,m,limit,{==}) : {loop(limit,0n,x,j,ls,m) == _ : S.Value}
      exhausted(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,ls)
    case 1n+ +k:
      +x = T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)
      +direct = back(xs,ys,W.get(x,0n),j,ls)
      +link = L.link(xs,j)
      +v = loop(limit,k,x,link,direct,m)
      %step(xs,ys,j,1n+k,v,x,m,limit,simulate(k,limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,link,direct)) :
        {loop(limit,1n+k,x,j,ls,m) == _ : S.Value}
      advance(limit,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,j,k,ls)

def walked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +d3: Nat, +m: Nat) ->
  {W.walk_answer(T.code(),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,xs) == resume(L.result(xs,ys,i),T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3),m,1n+S.rows(xs)) : S.Value}:
  +x = T.inputs(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3)
  +n = S.rows(xs)
  %simulate(n,1n+n,xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,i,entry(W.get(x,0n),i,x)) :
    {W.walk_answer(T.code(),x,m,xs) == _ : S.Value}
  enter(xs,ys,zs,fs,a,b,c,i,p,q,r,d0,h0,d1,h1,d2,h2,d3,m,n)
