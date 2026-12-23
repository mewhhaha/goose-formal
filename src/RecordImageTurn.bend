import Base
import ./ByteCallCode.bend as C
import ./ByteCallEntry.bend as N
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteGuard.bend as Y
import ./ByteShape.bend as H
import ./ByteTests.bend as B
import ./CodeSplit.bend as A
import ./FrameOwner.bend as M
import ./ImageMemo.bend as I
import ./Memo.bend as P
import ./RecordImage.bend as X
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageDeep.bend as J
import ./RecordImageHead.bend as E
import ./RecordImageMachine.bend as V
import ./RecordImageRound.bend as R
import ./RecordImageStore.bend as K
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as Q
import ./Wasm.bend as W

def rule(+m: Nat) -> M.Rule:
  V.rule(m)

# The tests in front of the byte-record call.
def refused(-q: W.Flow -> S.Value,+b: Bool,+yes: W.Flow,+other: W.Flow,+stop: S.Value,+v: S.Value,
            y: {q(yes) == v : S.Value},n: {q(other) == stop : S.Value}) ->
  {q(Bool.pick(W.Flow,Bool.not(b),other,yes)) == S.choose(S.bit(Bool.not(b)),stop,v) : S.Value}:
  match b:
    case True{}: y
    case False{}: n

def tests(-q: W.Flow -> S.Value,+early: Bool,+negative: Bool,+past: Bool,+inside: Bool,+k: Nat,+first: W.Flow,+below: W.Flow,
          +above: W.Flow,+yes: W.Flow,+other: W.Flow,+stop: S.Value,+v: S.Value,trap: {q(W.Trap{}) == S.Fault{} : S.Value},
          a: {q(first) == stop : S.Value},b: {q(below) == stop : S.Value},c: {q(above) == stop : S.Value},
          y: {q(yes) == v : S.Value},n: {q(other) == stop : S.Value}) ->
  {q(E.tests(early,negative,past,inside,Nat.is_eq(k,8n),first,below,above,yes,other)) ==
   S.choose(S.choose(S.bit(early),S.bit(True{}),S.binary(S.Ne{},S.Exact{},Q.lookup(negative,past,inside,k),S.word(8n))),stop,v) : S.Value}:
  match early negative past inside:
    case True{} _ _ _: a
    case False{} True{} _ _: b
    case False{} False{} True{} _: c
    case False{} False{} False{} False{}: trap
    case False{} False{} False{} True{}: refused(q,Nat.is_eq(k,8n),yes,other,stop,v,y,n)

def carried(-q: W.Flow -> S.Value,+c: Bool,+o: Cmp,+tail: Bool,+held: W.Flow,+on: W.Flow,+ended: W.Flow,+stop: S.Value,+v: S.Value,
            trap: {q(W.Trap{}) == S.Fault{} : S.Value},a: {q(held) == stop : S.Value},
            b: {q(on) == S.within(Cmp.is_lt(o),v) : S.Value},e: {q(ended) == stop : S.Value}) ->
  {q(E.choice(c,o,tail,held,on,ended)) ==
   S.choose(S.bit(c),stop,S.within(Cmp.is_lt(o),S.choose(S.bit(tail),stop,v))) : S.Value}:
  match c o tail:
    case True{} _ _: a
    case False{} EQ{} _: trap
    case False{} GT{} _: trap
    case False{} LT{} True{}: e
    case False{} LT{} False{}: b

# The row is present once its tail has been read, so the later tests of
# the same index change nothing.
def prior(+record: S.Atom,+o: Cmp,+old: Nat,+tag: Nat,+v: S.Value) ->
  {S.within(Cmp.is_lt(o),Y.prior(record,P.decode(S.choose(S.bit(Bool.not(Nat.is_eq(S.signed_shift(old,16n),tag))),S.word(0n),
     S.word(P.extract(old,4n)))),S.within(Cmp.is_lt(o),v))) ==
   S.within(Cmp.is_lt(o),X.prior(record,B.guarded(S.bit(True{}),P.read(S.within(Cmp.is_lt(o),S.word(old)),S.word(tag),S.word(4n))),v)) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def deep(d: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat) -> S.Value:
  X.look(d,rule(m),xs,zs,M.after(xs,zs,j),f)

def later(+d: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat,+zs: List<&2,List<&2,Nat>>) -> S.Value:
  R.deeper(xs,zs,j,f,m,deep(d,xs,zs,j,f,m))

def shaped(+d: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+m: Nat,+fits: {S.rows(zs) == n : Nat}) ->
  H.Proper(xs,n,deep(d,xs,zs,j,f,m)):
  X.moved(xs,S.rows(zs),n,deep(d,xs,zs,j,f,m),fits,X.proper(d,rule(m),xs,zs,M.after(xs,zs,j),f))

# The rest of the level, for each reply of the byte-record query.
def answered(+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,+f: Bool,+m: Nat,
             +c: W.Code,+d: Nat,+r: H.Reply,fits: H.Sized(S.rows(T.initial(a)),r),
             child: @+zs: List<&2,List<&2,Nat>> -> {S.rows(zs) == S.rows(T.initial(a)) : Nat} ->
               {C.observe(xs,K.called(c,T.owner(a,xs),zs,M.after(xs,zs,j),f,m)) == deep(d,xs,zs,j,f,m) : S.Value}) ->
  {O.cached(xs,O.setter(),c,E.resumed(F.shut(r,E.known(T.owner(a,xs),j,k,E.args(root,T.owner(a,xs),j,f))),m),m) ==
   X.turn(rule(m),r,xs,j,+zs => later(d,xs,j,f,m,zs)) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{+b,+zs}:
      +fits : {S.rows(zs) == S.rows(T.initial(a)) : Nat} = fits
      +s = O.setter()
      +p = T.owner(a,xs)
      +n = S.rows(T.initial(a))
      +o = Nat.cmp(j,n)
      +t = M.tail(zs,j)
      +regs = E.known(p,j,k,E.args(root,p,j,f))
      +open = E.open(root,p,j,k,f)
      +value = deep(d,xs,zs,j,f,m)
      +next = S.within(Nat.is_lt(t,S.rows(xs)),later(d,xs,j,f,m,zs))
      +record = D.record(xs,zs)
      +old = D.cell(zs,j,23n)
      +tag = S.sum(64n,j,1n)
      +v = X.prior(record,B.guarded(S.bit(True{}),P.read(S.within(Nat.is_lt(j,n),S.word(old)),S.word(tag),S.word(4n))),next)
      +held = E.no(regs,zs)
      +on = C.start(open,zs)
      +ended = E.no(open,zs)
      +flow = E.resumed(F.shut(H.Flagged{b,zs},regs),m)
      +tree = E.choice(b,o,Cmp.is_lt(Z.compare(t,0n)),held,on,ended)
      +decoded = P.decode(S.choose(S.bit(Bool.not(Nat.is_eq(S.signed_shift(old,16n),tag))),S.word(0n),S.word(L.bits(zs,j))))
      %Equal.sym(S.Value,O.cached(xs,s,c,flow,m),O.cached(xs,s,c,tree,m),
        O.caching(xs,s,c,flow,tree,m,V.again(flow,tree,E.answer(root,a,b,xs,ys,zs,j,k,f,m)))) :
        {_ == X.turn(rule(m),H.Flagged{b,zs},xs,j,+us => later(d,xs,j,f,m,us)) : S.Value}
      %Equal.sym(Nat,S.rows(zs),n,fits) :
        {O.cached(xs,s,c,tree,m) ==
         S.choose(S.bit(b),M.no(xs,zs),S.within(Nat.is_lt(j,_),S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),M.no(xs,zs),
           X.prior(record,B.guarded(S.bit(True{}),P.read(S.within(Nat.is_lt(j,_),S.word(old)),S.word(tag),S.word(4n))),next)))) : S.Value}
      carried(e => O.cached(xs,s,c,e,m),b,o,Cmp.is_lt(Z.compare(t,0n)),held,on,ended,M.no(xs,zs),v,{==},{==},
        Equal.trans(S.Value,O.cached(xs,s,c,on,m),S.within(Nat.is_lt(j,n),Y.prior(record,decoded,S.within(Nat.is_lt(j,n),next))),
          S.within(Nat.is_lt(j,n),v),
          R.cached(root,a,xs,zs,j,k,f,m,c,value,fits,M.answered(xs,n,value,shaped(d,xs,zs,n,j,f,m,fits)),
            J.sized(n,M.reply(value),M.sized(xs,n,value,shaped(d,xs,zs,n,j,f,m,fits))),child(zs,fits)),
          prior(record,o,old,tag,next)),{==})

def resuming(+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(E.resumed(f,m)) == G.path(E.resumed(g,m)) : W.Flow}:
  +tail = A.after(5n,O.early())
  +x = W.leave(W.exec(W.End{},f,m))
  +y = W.leave(W.exec(W.End{},g,m))
  O.left(W.exec(tail,x,m),W.exec(tail,y,m),O.joined(tail,x,y,m,
    O.left(W.exec(W.End{},f,m),W.exec(W.End{},g,m),O.joined(W.End{},f,g,m,ok))))

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat) -> S.Value:
  M.call(rule(m),xs,ys,j,f)

def sizes(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+size: Nat,+v: S.Value,length: {S.rows(ys) == size : Nat},
          fits: H.Sized(S.rows(ys),M.reply(v))) -> H.Sized(size,M.reply(v)):
  %length : H.Sized(_,M.reply(v))
  fits

# One level of the program is one step of the rule, when the next
# level agrees with it.
def level(+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat,
          +c: W.Code,+d: Nat,+length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
          child: @+zs: List<&2,List<&2,Nat>> -> {S.rows(zs) == S.rows(T.initial(a)) : Nat} ->
            {C.observe(xs,K.called(c,T.owner(a,xs),zs,M.after(xs,zs,j),f,m)) == deep(d,xs,zs,j,f,m) : S.Value}) ->
  {C.observe(xs,W.exec(O.level(O.query(xs),O.setter(),c),C.start(E.args(root,T.owner(a,xs),j,f),ys),m)) ==
   X.look(1n+d,rule(m),xs,ys,j,f) : S.Value}:
  +s = O.setter()
  +b = O.query(xs)
  +p = T.owner(a,xs)
  +n = S.rows(T.initial(a))
  +k = D.cell(ys,j,0n)
  +args = E.args(root,p,j,f)
  +regs = E.known(p,j,k,args)
  +old = call(xs,ys,j,f,m)
  +r = M.reply(old)
  +flow = E.called(b,p,ys,j,f,m)
  +back = W.resume(flow,regs)
  +shut = F.shut(r,regs)
  +shape : {old == H.value(xs,r) : S.Value} = M.answered(xs,S.rows(ys),old,M.proper(rule(m),xs,ys,j,f))
  +same = V.again(back,shut,F.resumed(flow,xs,regs,r,
    Equal.trans(S.Value,C.observe(xs,flow),old,H.value(xs,r),N.execution(a,xs,ys,j,f,m,C.Top{10n},length),shape)))
  +turn = X.turn(rule(m),r,xs,j,+zs => later(d,xs,j,f,m,zs))
  +yes = G.path(E.resumed(back,m))
  +done = E.resumed(shut,m)
  +neg = Cmp.is_lt(Z.compare(j,0n))
  +stop = M.no(xs,ys)
  +first = E.no(args,ys)
  +low = E.no(E.below(p,j,args),ys)
  +high = E.no(E.above(p,j,args),ys)
  +other = E.no(regs,ys)
  +x = E.round(b,args,ys,m)
  +tree = E.tests(D.early(j),neg,Cmp.is_ge(Z.compare(j,n)),Nat.is_lt(j,n),Nat.is_eq(k,8n),first,low,high,yes,other)
  %Equal.sym(S.Value,C.observe(xs,W.exec(O.level(b,s,c),C.start(args,ys),m)),O.cached(xs,s,c,x,m),
    O.split(xs,b,s,c,args,C.state(ys),m)) : {_ == X.look(1n+d,rule(m),xs,ys,j,f) : S.Value}
  %Equal.sym(S.Value,O.cached(xs,s,c,x,m),O.cached(xs,s,c,tree,m),
    O.caching(xs,s,c,x,tree,m,V.again(x,tree,E.visit(b,root,a,xs,ys,j,f,m)))) :
    {_ == X.look(1n+d,rule(m),xs,ys,j,f) : S.Value}
  %Equal.sym(Nat,S.rows(ys),n,length) :
    {O.cached(xs,s,c,tree,m) ==
     S.choose(S.choose(S.bit(D.early(j)),S.bit(True{}),
       S.binary(S.Ne{},S.Exact{},Q.lookup(neg,Cmp.is_ge(Z.compare(j,_)),Nat.is_lt(j,_),k),S.word(8n))),stop,turn) : S.Value}
  tests(e => O.cached(xs,s,c,e,m),D.early(j),neg,Cmp.is_ge(Z.compare(j,n)),Nat.is_lt(j,n),k,first,low,high,yes,other,stop,turn,
    {==},{==},{==},{==},
    Equal.trans(S.Value,O.cached(xs,s,c,yes,m),O.cached(xs,s,c,done,m),turn,
      O.caching(xs,s,c,yes,done,m,Equal.trans(W.Flow,G.path(yes),yes,G.path(done),V.twice(E.resumed(back,m)),resuming(back,shut,m,same))),
      answered(root,a,xs,ys,j,k,f,m,c,d,r,sizes(xs,ys,n,old,length,M.sized(xs,S.rows(ys),old,M.proper(rule(m),xs,ys,j,f))),child)),{==})
