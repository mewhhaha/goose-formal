import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./LAWS.bend as L
import ./Iteration.bend as I
import ./RowRange.bend as D
import ./SpanInput.bend as F
import ./SpanFlow.bend as Fl
import ./SpanAgreement.bend as V
import ./SpanState.bend as St
import ./SpanMachine.bend as E

def loop(n: Nat, task: F.Task, i: Nat, m: Nat) -> S.Value:
  F.run(1n+n,F.input(task),S.word(i),S.Modulo{m})

def walk(+n: Nat, +pair: L.Slices, +at: Nat, +i: Nat, +p: Nat, +q: Nat, +ls: W.Locals, +m: Nat) ->
  {Fl.attempt(n,L.task(pair,at),i,p,q,ls,m) == loop(n,L.task(pair,at),i,m) : S.Value}:
  match n:
    case 0n:
      +task = L.task(pair,at)
      %V.agree(task,i,m,S.Fault{}) : {Fl.attempt(0n,task,i,p,q,ls,m) == _ : S.Value}
      E.stop(pair,at,i,p,q,ls,m)
    case 1n+ +k:
      +task = L.task(pair,at)
      ready = St.ready(task,i,p,q,ls)
      ih = walk(k,pair,at,D.next(i),p,q,St.advance(task,i,ready),m)
      +tail = Fl.after(k,task,i,p,q,ls,m)
      %ih : {Fl.attempt(1n+k,task,i,p,q,ls,m) ==
             F.decide(F.input(task),S.word(i),S.Modulo{m},_) : S.Value}
      %V.agree(task,i,m,tail) : {Fl.attempt(1n+k,task,i,p,q,ls,m) == _ : S.Value}
      E.step(k,pair,at,i,p,q,ls,m)

def flow(+task: F.Task,+p: Nat,+q: Nat,to: Nat,m: Nat) -> W.Flow:
  init = St.initial(task,p,q,to)
  I.run(F.size(task),Fl.ops(),St.ready(task,0n,p,q,init),m)

def run(+task: F.Task,+p: Nat,+q: Nat,to: Nat,+m: Nat) -> S.Value:
  Fl.finish(1n+F.size(task),W.limited(W.End{},flow(task,p,q,to,m),m,1n+F.size(task)),m)

def result(+task: F.Task,m: Nat) -> S.Value:
  loop(F.size(task),task,0n,m)

def entry(+pair: L.Slices,+at: Nat,+p: Nat,+q: Nat,+to: Nat,+m: Nat) ->
  {run(L.task(pair,at),p,q,to,m) == result(L.task(pair,at),m) : S.Value}:
  +task = L.task(pair,at)
  +n = F.size(task)
  %Equal.sym(W.Flow,W.limited(W.End{},flow(task,p,q,to,m),m,1n+n),flow(task,p,q,to,m),
    I.ended_with(flow(task,p,q,to,m),m,1n+n)) :
    {Fl.finish(1n+n,_,m) == result(task,m) : S.Value}
  walk(n,pair,at,0n,p,q,St.initial(task,p,q,to),m)
