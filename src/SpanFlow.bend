import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L
import ./Backedge.bend as Edge
import ./Iteration.bend as I
import ./RowRange.bend as D
import ./SpanInput.bend as F
import ./SpanState.bend as St

def ops() -> W.Code:
  Edge.body(T.code())

def finish(+total: Nat, f: W.Flow, +m: Nat) -> S.Value:
  +out = L.answer()
  yes : W.Code = W.Step{W.True32{},W.Step{W.Set{out},W.Step{W.Br{0n},W.End{}}}}
  exit : W.Code = W.Step{W.Get{1n+out},W.Step{W.WriteSP{},W.Step{W.Get{out},W.End{}}}}
  W.observe(W.limited(exit,W.leave(W.limited(yes,W.leave(f),m,total)),m,total))

def attempt(n: Nat, +task: F.Task, i: Nat, p: Nat, q: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  ready = St.ready(task,i,p,q,ls)
  finish(1n+F.size(task),I.run(n,ops(),ready,m),m)

def after(k: Nat, +task: F.Task, +i: Nat, +p: Nat, +q: Nat, ls: W.Locals, m: Nat) -> S.Value:
  ready = St.ready(task,i,p,q,ls)
  attempt(k,task,D.next(i),p,q,St.advance(task,i,ready),m)

def loads(left: Bool,right: Bool,x: Nat,y: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(left),S.choose(S.bit(right),
    S.choose(S.bit(Nat.is_eq(x,y)),tail,S.bit(False{})),S.Fault{}),S.Fault{})

def read(task: F.Task, +i: Nat, tail: S.Value) -> S.Value:
  match task:
    case F.Specs{+a,+b}:
      loads(Nat.is_lt(i,S.rows(a)),Nat.is_lt(i,S.rows(b)),F.field(a,i),F.field(b,i),tail)
    case F.Pattern{+buf,at,+pat}:
      +j = S.sum(64n,at,i)
      +len = S.count(buf)
      S.choose(S.bit(Nat.is_ge(j,len)),S.Fault{},
        loads(Nat.is_lt(j,len),Nat.is_lt(i,S.count(pat)),W.byte(buf,j),W.byte(pat,i),tail))

def branch(+task: F.Task,+i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,F.size(task)))),S.bit(True{}),read(task,i,tail))
