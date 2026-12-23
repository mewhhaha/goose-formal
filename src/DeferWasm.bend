import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./Target.bend as T
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferCode.bend as C
import ./DeferFrame.bend as P
import ./DeferInner.bend as V
import ./DeferOuter.bend as O

def params(+t: P.Tables) -> W.Locals:
  W.SetAt{1n,P.checker(0n,t),W.SetAt{0n,P.program(0n,t),W.BaseLocals{}}}

def code(+k: Nat, +visits: Nat) -> W.Code:
  W.budgeted(T.code(),k,visits,[])

def initial(+t: P.Tables) -> W.Flow:
  W.Run{params(t),W.EmptyStack{},W.prepare(params(t),W.initial(W.get(params(t),0n)))}

def whole(+k: Nat, +visits: Nat, +t: P.Tables, +m: Nat) -> W.Flow:
  P.go(code(k,visits),initial(t),m)

# The function after its outer loop.
def closed(+k: Nat, +visits: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  P.go(A.after(25n,code(k,visits)),W.leave(P.go(W.budgeted(A.after(16n,C.main()),k,visits,[]),W.leave(f),m)),m)

def settled(+k: Nat, +visits: Nat, +f: W.Flow, +m: Nat) ->
  {F.path(closed(k,visits,f,m)) == F.path(closed(k,visits,F.path(f),m)) : W.Flow}:
  +g = F.path(f)
  +t = W.budgeted(A.after(16n,C.main()),k,visits,[])
  +a = P.go(t,W.leave(f),m)
  +b = P.go(t,W.leave(g),m)
  N.exec_in(A.after(25n,code(k,visits)),W.leave(a),W.leave(b),m,P.frame(),N.leave(a,b,N.exec_in(t,W.leave(f),W.leave(g),m,P.frame(),F.leaving(f))))

def walked(+k: Nat, +visits: Nat, +t: P.Tables, +m: Nat) -> W.Flow:
  P.go(W.restarts(k,C.linked(C.turn(),visits)),P.run(P.outer(P.First{},t,Q.previous(P.count(t))),W.Unknown{}),m)

def entered(+k: Nat, +visits: Nat, +t: P.Tables, +m: Nat) ->
  {F.path(whole(k,visits,t,m)) == F.path(closed(k,visits,walked(k,visits,t,m),m)) : W.Flow}:
  match t:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: {==}

def shown(+k: Nat, +visits: Nat, +t: P.Tables, +r: E.Answer(), +l: P.Last, +m: Nat) ->
  {W.observe(F.path(closed(k,visits,P.over(r,t,l),m))) == E.value(r) : S.Value}:
  match t r l:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} None{} _: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{True{}} P.Last{s,i,h,P.Back{s2,s8,s11,s12,s13,s14,s15,base},j,at}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{True{}} P.Last{s,i,h,P.Enter{P.First{}},j,at}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{True{}} P.Last{s,i,h,P.Enter{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}},j,at}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Last{P.First{},i,h,v,j,at}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} Some{False{}} P.Last{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base},i,h,v,j,at}: {==}

def located(+k: Nat, +visits: Nat, +t: P.Tables, +f: W.Flow, +r: E.Answer(), +m: Nat, +l: P.Last, eq: {F.path(f) == P.over(r,t,l) : W.Flow}) ->
  {W.observe(F.path(closed(k,visits,f,m))) == E.value(r) : S.Value}:
  +whole = W.observe(F.path(closed(k,visits,f,m)))
  %shown(k,visits,t,r,l,m) : {whole == _ : S.Value}
  %eq : {whole == W.observe(F.path(closed(k,visits,_,m))) : S.Value}
  %settled(k,visits,f,m) : {whole == W.observe(_) : S.Value}
  {==}

def ending(+k: Nat, +visits: Nat, +t: P.Tables, +f: W.Flow, +r: E.Answer(), +m: Nat, ok: O.Ends(F.path(f),r,t)) ->
  {W.observe(F.path(closed(k,visits,f,m))) == E.value(r) : S.Value}:
  (l,eq) = ok
  located(k,visits,t,f,r,m,l,eq)

def answers(+k: Nat, +visits: Nat, +t: P.Tables, +m: Nat) ->
  {W.observe(whole(k,visits,t,m)) == E.value(O.walked(k,visits,t,Q.previous(P.count(t)),m)) : S.Value}:
  +w = whole(k,visits,t,m)
  +f = walked(k,visits,t,m)
  %ending(k,visits,t,f,O.walked(k,visits,t,Q.previous(P.count(t)),m),m,
      O.entries(k,t,P.First{},visits,Q.previous(P.count(t)),W.Unknown{},m)) : {W.observe(w) == _ : S.Value}
  %entered(k,visits,t,m) : {W.observe(w) == W.observe(_) : S.Value}
  F.observe(w)
