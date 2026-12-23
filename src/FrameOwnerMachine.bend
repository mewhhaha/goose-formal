import Base
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as E
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as X
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./FrameOwnerCode.bend as O
import ./FrameOwnerLast.bend as L
import ./FrameOwnerTurn.bend as V
import ./RoundFlow.bend as R
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Wasm.bend as W

def picked(-q: W.Flow -> S.Value,+c: Bool,+yes: W.Flow,+no: W.Flow,+next: S.Value,+last: S.Value,
           go: {q(yes) == next : S.Value},end: {q(no) == last : S.Value}) ->
  {q(Bool.pick(W.Flow,Bool.not(c),no,yes)) == S.choose(S.bit(c),next,last) : S.Value}:
  match c:
    case True{}: go
    case False{}: end

# Follow the tests of one visit, given the value of each exit.
def sorted(-q: W.Flow -> S.Value,+negative: Bool,+past: Bool,+inside: Bool,+k: Nat,+below: W.Flow,+above: W.Flow,
           +yes: W.Flow,+no: W.Flow,+next: S.Value,+last: S.Value,trap: {q(W.Trap{}) == S.Fault{} : S.Value},
           low: {q(below) == last : S.Value},high: {q(above) == last : S.Value},go: {q(yes) == next : S.Value},
           end: {q(no) == last : S.Value}) ->
  {q(V.kind(negative,past,inside,Nat.is_eq(k,8n),below,above,yes,no)) ==
   S.choose(S.binary(S.Eq{},S.Exact{},K.lookup(negative,past,inside,k),S.word(8n)),next,last) : S.Value}:
  match negative past inside:
    case True{} _ _: low
    case False{} True{} _: high
    case False{} False{} False{}: trap
    case False{} False{} True{}: picked(q,Nat.is_eq(k,8n),yes,no,next,last,go,end)

def carried(-q: W.Flow -> S.Value,+c: Bool,+o: Cmp,+sign: Cmp,+t: Cmp,+held: W.Flow,+ended: W.Flow,+next: W.Flow,
            +stop: S.Value,+v: S.Value,trap: {q(W.Trap{}) == S.Fault{} : S.Value},yes: {q(held) == stop : S.Value},
            end: {q(ended) == stop : S.Value},go: {q(next) == v : S.Value}) ->
  {q(V.choice(c,o,Cmp.is_lt(sign),t,held,ended,next)) == M.step(c,Cmp.is_lt(o),sign,Cmp.is_lt(t),stop,v) : S.Value}:
  match c o sign t:
    case True{} _ _ _: yes
    case False{} EQ{} _ _: trap
    case False{} GT{} _ _: trap
    case False{} LT{} LT{} _: end
    case False{} LT{} EQ{} LT{}: go
    case False{} LT{} EQ{} EQ{}: trap
    case False{} LT{} EQ{} GT{}: trap
    case False{} LT{} GT{} LT{}: go
    case False{} LT{} GT{} EQ{}: trap
    case False{} LT{} GT{} GT{}: trap

def joined(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(R.inner(code,f,m)) == G.path(R.inner(code,g,m)) : W.Flow}:
  %Equal.sym(W.Flow,G.path(R.inner(code,g,m)),G.path(R.inner(code,G.path(g),m)),R.through(code,g,m)) :
    {G.path(R.inner(code,f,m)) == _ : W.Flow}
  R.exec(code,f,m,G.path(g),ok)

# The callee returns through the caller's frame. Its answer replaces
# the suspended call.
def replaced(+b: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == g : W.Flow}) ->
  {G.path(V.resumed(b,f,m)) == G.path(V.resumed(b,g,m)) : W.Flow}:
  +ask = A.after(3n,O.asking(b))
  +tail = A.after(13n,O.ops(b))
  +x = R.inner(ask,f,m)
  +y = R.inner(ask,g,m)
  joined(tail,W.leave(x),W.leave(y),m,O.left(x,y,R.exec(ask,f,m,g,ok)))

# Only the selected path of a visit matters to the later ones.
def lifted(+n: Nat,+b: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,+key: Nat,+record: S.Value,
           ok: {G.path(f) == g : W.Flow}) ->
  {V.closed(n,b,f,m,limit,budget,key,record) == V.closed(n,b,g,m,limit,budget,key,record) : S.Value}:
  +x = W.rounds(n,O.ops(b),f,m)
  +y = W.rounds(n,O.ops(b),g,m)
  %Equal.sym(S.Value,O.value(y,m,limit,budget,key,record),O.value(G.path(y),m,limit,budget,key,record),
    O.through(y,m,limit,budget,key,record)) : {O.value(x,m,limit,budget,key,record) == _ : S.Value}
  %R.rounds(n,O.ops(b),f,m,g,ok) : {O.value(x,m,limit,budget,key,record) == O.value(_,m,limit,budget,key,record) : S.Value}
  O.through(x,m,limit,budget,key,record)

def trapped(n: Nat,+b: W.Code,+m: Nat,+limit: Nat,+budget: Nat,+key: Nat,+record: S.Value) ->
  {V.closed(n,b,W.Trap{},m,limit,budget,key,record) == S.Fault{} : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def rule(m: Nat) -> M.Rule:
  M.Plain{S.Modulo{m}}

def query(xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.whole(W.unroll(1n+S.rows(xs),C.ops()))

def reply(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat) -> H.Reply:
  M.reply(M.call(rule(m),xs,ys,j,f))

def observed(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+ls: W.Locals,+m: Nat,
             +length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},flag: {W.shared(ls) == T.policy(f) : W.Locals}) ->
  {C.observe(xs,V.called(query(xs),a,xs,ys,j,ls,m)) == H.value(xs,reply(xs,ys,j,f,m)) : S.Value}:
  +v = M.call(rule(m),xs,ys,j,f)
  +args : W.Stack = W.Push{W.Long{j},W.Push{T.owner(a,xs),W.EmptyStack{}}}
  %Equal.sym(W.Locals,W.shared(ls),T.policy(f),flag) :
    {C.observe(xs,R.inner(query(xs),W.enter(2n,args,_,C.state(ys)),m)) == H.value(xs,M.reply(v)) : S.Value}
  %M.answered(xs,S.rows(ys),v,M.proper(rule(m),xs,ys,j,f)) :
    {C.observe(xs,R.inner(query(xs),W.enter(2n,args,T.policy(f),C.state(ys)),m)) == _ : S.Value}
  E.execution(a,xs,ys,j,f,m,C.Round{},length)

def value(+n: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) -> S.Value:
  V.closed(n,query(xs),f,m,limit,budget,5n,V.tables(xs,T.initial(a)))

def answered(+n: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: H.Reply,+j: Nat,+f: Bool,+ls: W.Locals,
             +m: Nat,+limit: Nat,+budget: Nat,fits: H.Sized(S.rows(T.initial(a)),r),
             next: @+zs: List<&2,List<&2,Nat>> -> {S.rows(zs) == S.rows(T.initial(a)) : Nat} ->
               {value(n,a,xs,W.Jump{0n,V.onward(a,xs,zs,j,V.known(T.owner(a,xs),j,D.cell(ys,j,0n),ls)),C.state(zs)},m,limit,budget) ==
                M.walk(n,rule(m),xs,zs,M.after(xs,zs,j),f) : S.Value}) ->
  {value(n,a,xs,V.resumed(query(xs),F.shut(r,V.known(T.owner(a,xs),j,D.cell(ys,j,0n),ls)),m),m,limit,budget) ==
   M.turn(r,xs,j,+zs => M.walk(n,rule(m),xs,zs,M.after(xs,zs,j),f)) : S.Value}:
  match r:
    case H.Failed{}: trapped(n,query(xs),m,limit,budget,5n,V.tables(xs,T.initial(a)))
    case H.Flagged{+c,+zs}:
      +fits : {S.rows(zs) == S.rows(T.initial(a)) : Nat} = fits
      +b = query(xs)
      +k = D.cell(ys,j,0n)
      +p = T.owner(a,xs)
      +regs = V.known(p,j,k,ls)
      +size = S.rows(T.initial(a))
      +t = M.tail(zs,j)
      +record = V.tables(xs,T.initial(a))
      +held : W.Flow = W.Jump{2n,V.halted(False{},a,xs,j,k,ls),C.state(zs)}
      +ended : W.Flow = W.Jump{2n,V.halted(True{},a,xs,j,k,ls),C.state(zs)}
      +on : W.Flow = W.Jump{0n,V.onward(a,xs,zs,j,regs),C.state(zs)}
      +v = M.walk(n,rule(m),xs,zs,M.after(xs,zs,j),f)
      +g = V.choice(c,Nat.cmp(j,size),Cmp.is_lt(Z.compare(t,0n)),Nat.cmp(t,S.rows(xs)),held,ended,on)
      +start = V.resumed(b,F.shut(H.Flagged{c,zs},regs),m)
      %Equal.sym(S.Value,value(n,a,xs,start,m,limit,budget),value(n,a,xs,g,m,limit,budget),
        lifted(n,b,start,g,m,limit,budget,5n,record,V.answer(b,a,xs,ys,zs,c,j,ls,m))) :
        {_ == M.step(c,Nat.is_lt(j,S.rows(zs)),Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),M.no(xs,zs),v) : S.Value}
      %Equal.sym(Nat,S.rows(zs),size,fits) :
        {value(n,a,xs,g,m,limit,budget) == M.step(c,Nat.is_lt(j,_),Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),M.no(xs,zs),v) : S.Value}
      carried(w => V.closed(n,b,w,m,limit,budget,5n,record),c,Nat.cmp(j,size),Z.compare(t,0n),Nat.cmp(t,S.rows(xs)),held,ended,on,
        M.no(xs,zs),v,trapped(n,b,m,limit,budget,5n,record),V.stopped(n,b,a,xs,zs,j,k,False{},ls,m,limit,budget),
        V.stopped(n,b,a,xs,zs,j,k,True{},ls,m,limit,budget),next(zs,fits))
