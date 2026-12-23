import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferCode.bend as C
import ./DeferFrame.bend as P
import ./DeferInner.bend as V

def within(+inside: Cmp, go: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),go,W.Trap{}))

def route(more: Cmp, +inside: Cmp, +there: Cmp, kind: Cmp, low: W.Flow, skip: W.Flow, open: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(more),low,within(inside,within(there,Bool.pick(W.Flow,Bool.not(Bool.not(Cmp.is_eq(kind))),open,skip))))

def node(t: P.Tables, i: Nat) -> Nat:
  S.cell(P.entry(t,i),0n)

def kind(+t: P.Tables, i: Nat) -> Nat:
  D.wide(S.cell(S.row_at(P.nodes(t),node(t,i)),2n))

# The loop goes on with the entry below, in locals that `ls` gave.
def onward(+t: P.Tables, +i: Nat, +ls: W.Locals, +next: W.Code, +m: Nat) -> W.Flow:
  F.path(P.go(next,P.run(P.outer(P.outer_again(ls),t,Q.previous(i)),P.held(t,i)),m))

# One visit, up to the inner loop. The loop is not opened.
def visit(+t: P.Tables, +s: P.Outer, +visits: Nat, +i: Nat, +h: W.Slot, +next: W.Code, +m: Nat) ->
  {F.path(P.go(W.Block{C.linked(C.turn(),visits),W.Loop{W.End{},next}},P.run(P.outer(s,t,i),h),m)) ==
   route(Z.compare(i,0n),Nat.cmp(i,S.rows(P.stack(t))),Nat.cmp(node(t,i),S.rows(P.nodes(t))),Nat.cmp(kind(t,i),59n),
     P.left(0n,P.outer(s,t,i),h),onward(t,i,P.looked(t,i,P.outer(s,t,i)),next,m),
     F.path(P.finish(visits,P.go(W.unroll(visits,C.linked(C.step(),0n)),P.run(P.inner(P.Enter{s},t,i,P.start(t)),P.held(t,i)),m),next,m))) : W.Flow}:
  match t s:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} P.First{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}: {==}

def settled(+visits: Nat, +f: W.Flow, +next: W.Code, +m: Nat) ->
  {F.path(P.finish(visits,f,next,m)) == F.path(P.finish(visits,F.path(f),next,m)) : W.Flow}:
  +g = F.path(f)
  +a = P.go(W.End{},W.leave(f),m)
  +b = P.go(W.End{},W.leave(g),m)
  +rest = A.after(63n,C.linked(C.turn(),visits))
  +a1 = P.go(rest,W.leave(a),m)
  +b1 = P.go(rest,W.leave(b),m)
  N.exec_in(W.Loop{W.End{},next},W.leave(a1),W.leave(b1),m,P.frame(),N.leave(a1,b1,
    N.exec_in(rest,W.leave(a),W.leave(b),m,P.frame(),N.leave(a,b,N.exec_in(W.End{},W.leave(f),W.leave(g),m,P.frame(),F.leaving(f))))))

# What an entry does with the answer of its inner walk.
def closing(r: E.Answer(), +found: W.Flow, go: W.Flow) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{True{}}: found
    case Some{False{}}: go

def met(+t: P.Tables, +i: Nat, +v: P.Inner, +at: Nat) -> W.Flow:
  P.left(1n,P.yes(P.inner(v,t,i,at)),P.held(t,i))

def closed(+t: P.Tables, +r: E.Answer(), +v: P.Inner, +visits: Nat, +i: Nat, +at: Nat, +k: P.Stop, +next: W.Code, +m: Nat) ->
  {F.path(P.finish(visits,P.ended(r,t,i,v,at,k),next,m)) == closing(r,met(t,i,v,at),onward(t,i,P.stopped(k,t,at,P.inner(v,t,i,at)),next,m)) : W.Flow}:
  match t r v k:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} None{} _ _: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{True{}} _ _: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Back{s2,s8,s11,s12,s13,s14,s15,base} P.Low{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.First{}} P.Low{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}} P.Low{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Back{s2,s8,s11,s12,s13,s14,s15,base} P.Other{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.First{}} P.Other{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}} P.Other{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Back{s2,s8,s11,s12,s13,s14,s15,base} P.Nameless{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.First{}} P.Nameless{}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Enter{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}} P.Nameless{}: {==}

# The outer loop ends in some visit, in the way its walk answers.
def Ends(+f: W.Flow, +r: E.Answer(), +t: P.Tables) -> Type:
  (&l:P.Last -> {f == P.over(r,t,l) : W.Flow})

def failed(+t: P.Tables) -> Ends(W.Trap{},None{},t):
  (P.Last{P.First{},0n,W.Unknown{},P.Enter{P.First{}},0n,0n},{==})

def inside(there: Cmp, +f: W.Flow, +r: E.Answer(), +t: P.Tables, ok: Ends(f,r,t)) -> Ends(within(there,f),E.need(Cmp.is_lt(there),r),t):
  match there:
    case LT{}: ok
    case EQ{}: failed(t)
    case GT{}: failed(t)

def chosen(kind: Cmp, +skip: W.Flow, +open: W.Flow, +w: E.Answer(), +q: E.Answer(), +t: P.Tables, a: Ends(skip,q,t), b: Ends(open,E.either(w,q),t)) ->
  Ends(Bool.pick(W.Flow,Bool.not(Bool.not(Cmp.is_eq(kind))),open,skip),Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(kind)),q,E.either(w,q)),t):
  match kind:
    case LT{}: a
    case EQ{}: b
    case GT{}: a

# Both rows are in range before the kind of the entry is looked at.
def read(+there: Cmp, +found: Cmp, +kind: Cmp, +skip: W.Flow, +open: W.Flow, +w: E.Answer(), +q: E.Answer(), +t: P.Tables, a: Ends(skip,q,t), b: Ends(open,E.either(w,q),t)) ->
  Ends(within(there,within(found,Bool.pick(W.Flow,Bool.not(Bool.not(Cmp.is_eq(kind))),open,skip))),
    E.need(Cmp.is_lt(there),E.need(Cmp.is_lt(found),Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(kind)),q,E.either(w,q)))),t):
  +f = Bool.pick(W.Flow,Bool.not(Bool.not(Cmp.is_eq(kind))),open,skip)
  +r = Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(kind)),q,E.either(w,q))
  inside(there,within(found,f),E.need(Cmp.is_lt(found),r),t,inside(found,f,r,t,chosen(kind,skip,open,w,q,t,a,b)))

def routed(more: Cmp, +there: Cmp, +found: Cmp, +kind: Cmp, +s: P.Outer, +i: Nat, +h: W.Slot, +skip: W.Flow, +open: W.Flow, +w: E.Answer(), +q: E.Answer(), +t: P.Tables,
           a: Ends(skip,q,t), b: Ends(open,E.either(w,q),t)) ->
  Ends(route(more,there,found,kind,P.left(0n,P.outer(s,t,i),h),skip,open),Bool.pick(E.Answer(),Cmp.is_ge(more),
    E.need(Cmp.is_lt(there),E.need(Cmp.is_lt(found),Bool.pick(E.Answer(),Bool.not(Cmp.is_eq(kind)),q,E.either(w,q)))),Some{False{}}),t):
  match more:
    case LT{}: (P.Last{s,i,h,P.Enter{s},0n,0n},{==})
    case EQ{}: read(there,found,kind,skip,open,w,q,t,a,b)
    case GT{}: read(there,found,kind,skip,open,w,q,t,a,b)

def same(+f: W.Flow, +g: W.Flow, +r: E.Answer(), +t: P.Tables, eq: {f == g : W.Flow}, go: Ends(g,r,t)) -> Ends(f,r,t):
  %Equal.sym(W.Flow,f,g,eq) : Ends(_,r,t)
  go

def finished(w: E.Answer(), +t: P.Tables, +i: Nat, +v: P.Inner, +at: Nat, +f: W.Flow, +q: E.Answer(), go: Ends(f,q,t)) ->
  Ends(closing(w,met(t,i,v,at),f),E.either(w,q),t):
  match w:
    case None{}: failed(t)
    case Some{True{}}: (P.Last{P.First{},0n,W.Unknown{},v,i,at},{==})
    case Some{False{}}: go

def located(+visits: Nat, +f: W.Flow, +w: E.Answer(), +t: P.Tables, +i: Nat, +next: W.Code, +m: Nat, +q: E.Answer(), +v: P.Inner, +at: Nat, +k: P.Stop,
            ok: {F.path(f) == P.ended(w,t,i,v,at,k) : W.Flow}, go: @s: P.Outer -> Ends(F.path(P.go(next,P.run(P.outer(s,t,Q.previous(i)),P.held(t,i)),m)),q,t)) ->
  Ends(F.path(P.finish(visits,f,next,m)),E.either(w,q),t):
  +e = P.ended(w,t,i,v,at,k)
  +ls = P.stopped(k,t,at,P.inner(v,t,i,at))
  +whole = F.path(P.finish(visits,f,next,m))
  +g = closing(w,met(t,i,v,at),onward(t,i,ls,next,m))
  same(whole,g,E.either(w,q),t,
    Equal.trans(W.Flow,whole,F.path(P.finish(visits,e,next,m)),g,
      (%ok : {whole == F.path(P.finish(visits,_,next,m)) : W.Flow} settled(visits,f,next,m)),closed(t,w,v,visits,i,at,k,next,m)),
    finished(w,t,i,v,at,onward(t,i,ls,next,m),q,go(P.outer_again(ls))))

# The answer of the inner walk, whichever visit gave it.
def nested(+visits: Nat, +f: W.Flow, +w: E.Answer(), +t: P.Tables, +i: Nat, +next: W.Code, +m: Nat, +q: E.Answer(), inner: V.Ends(F.path(f),w,t,i),
           go: @s: P.Outer -> Ends(F.path(P.go(next,P.run(P.outer(s,t,Q.previous(i)),P.held(t,i)),m)),q,t)) ->
  Ends(F.path(P.finish(visits,f,next,m)),E.either(w,q),t):
  (v,rest) = inner
  (at,more) = rest
  (k,ok) = more
  located(visits,f,w,t,i,next,m,q,v,at,k,ok,go)

def walked(k: Nat, +visits: Nat, +t: P.Tables, +i: Nat, +m: Nat) -> E.Answer():
  Q.entries(k,visits,S.Modulo{m},P.nodes(t),P.symbols(t),P.stack(t),P.start(t),i)

def entries(k: Nat, +t: P.Tables, +s: P.Outer, +visits: Nat, +i: Nat, +h: W.Slot, +m: Nat) ->
  Ends(F.path(P.go(W.restarts(k,C.linked(C.turn(),visits)),P.run(P.outer(s,t,i),h),m)),walked(k,visits,t,i,m),t):
  match k:
    case 0n: failed(t)
    case 1n+ +j:
      +code = C.linked(C.turn(),visits)
      +next = W.restarts(j,code)
      +ls = P.outer(s,t,i)
      +q = walked(j,visits,t,Q.previous(i),m)
      +w = Q.owners(visits,P.nodes(t),P.symbols(t),S.cell(P.entry(t,i),2n),P.start(t))
      +f = P.go(W.unroll(visits,C.linked(C.step(),0n)),P.run(P.inner(P.Enter{s},t,i,P.start(t)),P.held(t,i)),m)
      +more = Z.compare(i,0n)
      +there = Nat.cmp(i,S.rows(P.stack(t)))
      +found = Nat.cmp(node(t,i),S.rows(P.nodes(t)))
      +defer = Nat.cmp(kind(t,i),59n)
      +skip = onward(t,i,P.looked(t,i,ls),next,m)
      +open = F.path(P.finish(visits,f,next,m))
      same(F.path(P.go(W.Block{code,W.Loop{W.End{},next}},P.run(ls,h),m)),route(more,there,found,defer,P.left(0n,ls,h),skip,open),walked(1n+j,visits,t,i,m),t,
        visit(t,s,visits,i,h,next,m),
        routed(more,there,found,defer,s,i,h,skip,open,w,q,t,entries(j,t,P.outer_again(P.looked(t,i,ls)),visits,Q.previous(i),P.held(t,i),m),
          nested(visits,f,w,t,i,next,m,q,V.owners(visits,t,P.Enter{s},i,P.start(t),m),+s2 => entries(j,t,s2,visits,Q.previous(i),P.held(t,i),m))))
