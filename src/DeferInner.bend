import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as F
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferCode.bend as C
import ./DeferFrame.bend as P

def unnamed(+none: Cmp, +inside: Cmp, +there: Cmp, stop: W.Flow, next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(inside),Bool.pick(W.Flow,Bool.not(Cmp.is_lt(none)),Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Cmp.is_ge(there),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(there),next,W.Trap{})),W.Trap{}),stop),W.Trap{})

def climb(more: Cmp, here: Cmp, +inside: Cmp, kind: Cmp, none: Cmp, there: Cmp, low: W.Flow, hit: W.Flow, other: W.Flow, stop: W.Flow, next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(more),low,Bool.pick(W.Flow,Bool.not(Cmp.is_eq(here)),Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,Bool.not(Cmp.is_eq(kind)),other,unnamed(none,inside,there,stop,next)),W.Trap{})),hit))

def cursor(t: P.Tables, at: Nat) -> List<&2,Nat>:
  S.row_at(P.nodes(t),at)

def beyond(+t: P.Tables, +at: Nat, ls: W.Locals) -> P.Inner:
  P.inner_again(P.climbed(t,at,ls))

def result(k: P.Stop, +t: P.Tables, +i: Nat, +s: P.Inner, +at: Nat) -> W.Flow:
  P.ended(Some{False{}},t,i,s,at,k)

# One visit of the inner loop, for any rest of the copies.
def visit(+t: P.Tables, +s: P.Inner, +i: Nat, +at: Nat, +next: W.Code, +m: Nat) ->
  {F.path(P.go(W.rewind(C.linked(C.step(),0n),next),P.run(P.inner(s,t,i,at),P.held(t,i)),m)) ==
   climb(Z.compare(at,0n),Nat.cmp(S.cell(P.entry(t,i),2n),at),Nat.cmp(at,S.rows(P.nodes(t))),Nat.cmp(D.wide(S.cell(cursor(t,at),2n)),43n),
     Z.compare32(S.cell(cursor(t,at),11n),0n),Nat.cmp(P.symbol(t,at),S.rows(P.symbols(t))),
     result(P.Low{},t,i,s,at),P.ended(Some{True{}},t,i,s,at,P.Low{}),result(P.Other{},t,i,s,at),result(P.Nameless{},t,i,s,at),
     F.path(P.go(next,P.run(P.inner(beyond(t,at,P.inner(s,t,i,at)),t,i,P.owner(t,at)),P.held(t,i)),m))) : W.Flow}:
  match t s:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} P.Back{s2,s8,s11,s12,s13,s14,s15,base}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} P.Enter{P.First{}}: {==}
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count} P.Enter{P.Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}}: {==}

# The inner loop ends in some visit, in the way its walk answers.
def Ends(+f: W.Flow, +r: E.Answer(), +t: P.Tables, +i: Nat) -> Type:
  (&s:P.Inner -> (&at:Nat -> (&k:P.Stop -> {f == P.ended(r,t,i,s,at,k) : W.Flow})))

def failed(+t: P.Tables, +i: Nat) -> Ends(W.Trap{},None{},t,i):
  (P.Enter{P.First{}},(0n,(P.Low{},{==})))

def stops(+t: P.Tables, +i: Nat, +s: P.Inner, +at: Nat, +k: P.Stop) -> Ends(result(k,t,i,s,at),Some{False{}},t,i):
  (s,(at,(k,{==})))

def bounded(there: Cmp, +next: W.Flow, +q: E.Answer(), +t: P.Tables, +i: Nat, ok: Ends(next,q,t,i)) ->
  Ends(Bool.pick(W.Flow,Cmp.is_ge(there),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(there),next,W.Trap{})),E.need(Cmp.is_lt(there),q),t,i):
  match there:
    case LT{}: ok
    case EQ{}: failed(t,i)
    case GT{}: failed(t,i)

def judged(kind: Cmp, none: Cmp, +there: Cmp, +next: W.Flow, +q: E.Answer(), +t: P.Tables, +i: Nat, +s: P.Inner, +at: Nat, ok: Ends(next,q,t,i)) ->
  Ends(Bool.pick(W.Flow,Bool.not(Cmp.is_eq(kind)),result(P.Other{},t,i,s,at),unnamed(none,LT{},there,result(P.Nameless{},t,i,s,at),next)),
    Bool.pick(E.Answer(),Bool.or(Bool.not(Cmp.is_eq(kind)),Cmp.is_lt(none)),Some{False{}},E.need(Cmp.is_lt(there),q)),t,i):
  match kind none:
    case LT{} _: stops(t,i,s,at,P.Other{})
    case GT{} _: stops(t,i,s,at,P.Other{})
    case EQ{} LT{}: stops(t,i,s,at,P.Nameless{})
    case EQ{} EQ{}: bounded(there,next,q,t,i,ok)
    case EQ{} GT{}: bounded(there,next,q,t,i,ok)

def found(more: Cmp, here: Cmp, inside: Cmp, +kind: Cmp, +none: Cmp, +there: Cmp, +next: W.Flow, +q: E.Answer(), +t: P.Tables, +i: Nat, +s: P.Inner, +at: Nat, ok: Ends(next,q,t,i)) ->
  Ends(climb(more,here,inside,kind,none,there,result(P.Low{},t,i,s,at),P.ended(Some{True{}},t,i,s,at,P.Low{}),result(P.Other{},t,i,s,at),result(P.Nameless{},t,i,s,at),next),
    Bool.pick(E.Answer(),Cmp.is_ge(more),Bool.pick(E.Answer(),Cmp.is_eq(here),Some{True{}},E.need(Cmp.is_lt(inside),Bool.pick(E.Answer(),
      Bool.or(Bool.not(Cmp.is_eq(kind)),Cmp.is_lt(none)),Some{False{}},E.need(Cmp.is_lt(there),q)))),Some{False{}}),t,i):
  match more here inside:
    case LT{} _ _: stops(t,i,s,at,P.Low{})
    case EQ{} EQ{} _: (s,(at,(P.Low{},{==})))
    case GT{} EQ{} _: (s,(at,(P.Low{},{==})))
    case EQ{} LT{} LT{}: judged(kind,none,there,next,q,t,i,s,at,ok)
    case EQ{} GT{} LT{}: judged(kind,none,there,next,q,t,i,s,at,ok)
    case GT{} LT{} LT{}: judged(kind,none,there,next,q,t,i,s,at,ok)
    case GT{} GT{} LT{}: judged(kind,none,there,next,q,t,i,s,at,ok)
    case EQ{} LT{} EQ{}: failed(t,i)
    case EQ{} LT{} GT{}: failed(t,i)
    case EQ{} GT{} EQ{}: failed(t,i)
    case EQ{} GT{} GT{}: failed(t,i)
    case GT{} LT{} EQ{}: failed(t,i)
    case GT{} LT{} GT{}: failed(t,i)
    case GT{} GT{} EQ{}: failed(t,i)
    case GT{} GT{} GT{}: failed(t,i)

def same(+f: W.Flow, +g: W.Flow, +r: E.Answer(), +t: P.Tables, +i: Nat, eq: {f == g : W.Flow}, go: Ends(g,r,t,i)) -> Ends(f,r,t,i):
  %Equal.sym(W.Flow,f,g,eq) : Ends(_,r,t,i)
  go

def walked(k: Nat, t: P.Tables, wanted: Nat, at: Nat) -> E.Answer():
  match t:
    case P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: Q.owners(k,nodes,symbols,wanted,at)

def owners(k: Nat, +t: P.Tables, +s: P.Inner, +i: Nat, +at: Nat, +m: Nat) ->
  Ends(F.path(P.go(W.unroll(k,C.linked(C.step(),0n)),P.run(P.inner(s,t,i,at),P.held(t,i)),m)),Q.owners(k,P.nodes(t),P.symbols(t),S.cell(P.entry(t,i),2n),at),t,i):
  match k:
    case 0n: failed(t,i)
    case 1n+ +j:
      +code = C.linked(C.step(),0n)
      +next = W.unroll(j,code)
      +ls = P.inner(s,t,i,at)
      +s2 = beyond(t,at,ls)
      +to = P.owner(t,at)
      +wanted = S.cell(P.entry(t,i),2n)
      +rest = F.path(P.go(next,P.run(P.inner(s2,t,i,to),P.held(t,i)),m))
      +q = Q.owners(j,P.nodes(t),P.symbols(t),wanted,to)
      +more = Z.compare(at,0n)
      +here = Nat.cmp(wanted,at)
      +inside = Nat.cmp(at,S.rows(P.nodes(t)))
      +kind = Nat.cmp(D.wide(S.cell(cursor(t,at),2n)),43n)
      +none = Z.compare32(S.cell(cursor(t,at),11n),0n)
      +there = Nat.cmp(P.symbol(t,at),S.rows(P.symbols(t)))
      same(F.path(P.go(W.rewind(code,next),P.run(ls,P.held(t,i)),m)),climb(more,here,inside,kind,none,there,result(P.Low{},t,i,s,at),P.ended(Some{True{}},t,i,s,at,P.Low{}),
          result(P.Other{},t,i,s,at),result(P.Nameless{},t,i,s,at),rest),Q.owners(1n+j,P.nodes(t),P.symbols(t),wanted,at),t,i,visit(t,s,i,at,next,m),
        found(more,here,inside,kind,none,there,rest,q,t,i,s,at,owners(j,t,s2,i,to,m)))
