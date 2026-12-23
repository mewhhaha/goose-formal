import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./NestFlow.bend as N
import ./Target.bend as T
import ./BINDINGS.bend as B
import ./EffectSpec.bend as E
import ./EffectCode.bend as C
import ./EffectFrame.bend as P
import ./EffectOuter.bend as O

def params(c: P.Tables, place: Nat, frame: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{frame},W.SetAt{1n,W.Long{place},W.SetAt{0n,P.record(0n,c),W.BaseLocals{}}}}

def code(+k: Nat, +visits: Nat, +search: W.Code) -> W.Code:
  C.paced(T.code(),k,visits,search)

def whole(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat) -> W.Flow:
  W.nested_exec(code(k,visits,search),P.run(params(c,place,frame)),m)

# The function after its outer loop.
def closed(+k: Nat, +visits: Nat, +search: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(A.after(3n,code(k,visits,search)),
    W.leave(W.nested_exec(C.paced(A.after(36n,C.main()),k,visits,search),W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)),m)

def settled(+k: Nat, +visits: Nat, +search: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(closed(k,visits,search,f,m)) == F.path(closed(k,visits,search,F.path(f),m)) : W.Flow}:
  +g = F.path(f)
  +a = W.nested_exec(W.End{},W.leave(f),m)
  +b = W.nested_exec(W.End{},W.leave(g),m)
  +t = C.paced(A.after(36n,C.main()),k,visits,search)
  +a1 = W.nested_exec(t,W.leave(a),m)
  +b1 = W.nested_exec(t,W.leave(b),m)
  N.exec(A.after(3n,code(k,visits,search)),W.leave(a1),W.leave(b1),m,N.leave(a1,b1,
    N.exec(t,W.leave(a),W.leave(b),m,N.leave(a,b,N.exec(W.End{},W.leave(f),W.leave(g),m,F.leaving(f))))))

# The slots the entry leaves beside the parameters.
def entry(c: P.Tables, place: Nat) -> P.Outer:
  match c:
    case P.Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      P.First{W.Rows{d1,37n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}},sets},
        P.record(160n,P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),W.Long{place}}

def first(c: P.Tables, place: Nat) -> Nat:
  S.cell(S.row_at(P.sets(c),place),0n)

def walked(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat) -> W.Flow:
  W.nested_exec(W.unroll(k,C.paced(C.turn(),visits,0n,search)),P.run(P.outer(entry(c,place),P.record(0n,c),frame,first(c,place))),m)

def entered(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat) ->
  {F.path(whole(k,visits,search,c,place,frame,m)) ==
   O.within(Nat.cmp(place,S.rows(P.sets(c))),F.path(closed(k,visits,search,walked(k,visits,search,c,place,frame,m),m))) : W.Flow}:
  match c:
    case P.Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: {==}

def shown(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +r: E.Answer(), +l: P.Last, +frame: Nat, +m: Nat) ->
  {W.observe(F.path(closed(k,visits,search,P.over(r,c,frame,l),m))) == E.value(r) : S.Value}:
  match c r l:
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} None{} _: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{True{}} P.Last{s,i,P.Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base},q,root,j}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{True{}} P.Last{s,i,P.Enter{P.First{s8,t5,s1}},q,root,j}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{True{}} P.Last{s,i,P.Enter{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}},q,root,j}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{False{}} P.Last{P.First{s8,t5,s1},i,t,q,root,j}: {==}
    case P.Tables{r0,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames} Some{False{}} P.Last{P.Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base},i,t,q,root,j}: {==}

def located(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +f: W.Flow, +r: E.Answer(), +frame: Nat, +m: Nat, +l: P.Last, eq: {F.path(f) == P.over(r,c,frame,l) : W.Flow}) ->
  {W.observe(F.path(closed(k,visits,search,f,m))) == E.value(r) : S.Value}:
  +whole = W.observe(F.path(closed(k,visits,search,f,m)))
  %shown(k,visits,search,c,r,l,frame,m) : {whole == _ : S.Value}
  %eq : {whole == W.observe(F.path(closed(k,visits,search,_,m))) : S.Value}
  %settled(k,visits,search,f,m) : {whole == W.observe(_) : S.Value}
  {==}

def ending(+k: Nat, +visits: Nat, +search: W.Code, +c: P.Tables, +f: W.Flow, +r: E.Answer(), +frame: Nat, +m: Nat, ok: O.Ends(F.path(f),r,c,frame)) ->
  {W.observe(F.path(closed(k,visits,search,f,m))) == E.value(r) : S.Value}:
  (l,eq) = ok
  located(k,visits,search,c,f,r,frame,m,l,eq)

def picked(inside: Cmp, +f: W.Flow, +r: E.Answer(), ok: {W.observe(f) == E.value(r) : S.Value}) ->
  {W.observe(O.within(inside,f)) == E.value(E.need(Cmp.is_lt(inside),r)) : S.Value}:
  match inside:
    case LT{}: ok
    case EQ{}: {==}
    case GT{}: {==}

def answers(+k: Nat, +visits: Nat, +n: Nat, +c: P.Tables, +place: Nat, +frame: Nat, +m: Nat) ->
  {W.observe(whole(k,visits,W.budgeted(B.quote(),n,0n,[]),c,place,frame,m)) ==
   E.value(E.walk(k,visits,n,S.Modulo{m},P.roots(c),P.sets(c),P.alternatives(c),P.cells(c),P.frames(c),place,frame)) : S.Value}:
  +search = W.budgeted(B.quote(),n,0n,[])
  +w = whole(k,visits,search,c,place,frame,m)
  +f = walked(k,visits,search,c,place,frame,m)
  +r = O.walked(k,c,visits,n,frame,first(c,place),m)
  %picked(Nat.cmp(place,S.rows(P.sets(c))),F.path(closed(k,visits,search,f,m)),r,
      ending(k,visits,search,c,f,r,frame,m,O.alternatives(k,c,entry(c,place),visits,n,frame,first(c,place),m))) : {W.observe(w) == _ : S.Value}
  %entered(k,visits,search,c,place,frame,m) : {W.observe(w) == W.observe(_) : S.Value}
  F.observe(w)
