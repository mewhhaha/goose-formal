import Base
import ./Backedge.bend as Edge
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The reader's own code, called with a reference to the cursor.
def after(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: after(tail)
    case W.Call{i,arity,callee,tail}: after(tail)
    case W.Block{W.Block{W.Loop{a,b},c},d}: d
    case W.Block{W.Loop{a,b},c}: c
    case W.Block{a,b}: after(a)
    case _: W.End{}

def last(code: W.Code) -> W.Code:
  match code:
    case W.Block{a,b}: b
    case _: W.End{}

def finish(f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.observe(W.limited(last(T.code()),W.leave(W.limited(after(T.code()),W.leave(f),m,limit)),m,limit))

def attempt(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +home: E.Home, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +ops = Edge.body(T.code())
  finish(W.rounds(k,ops,W.scheduled(k,ops,E.ready(xs,ptr,home,start,n,ls),E.holding(home,v),m),m),m,limit)

def trip(+xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, tail: S.Value) -> S.Value:
  E.branch(S.count(xs),S.count(xs),W.byte(xs,v),v,n,A.exits(start,v,n),E.out(0n,False{},v),tail)

def stop(+xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(0n,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) == trip(xs,start,v,n,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(1n+k,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) == trip(xs,start,v,n,
    attempt(k,xs,ptr,E.Shared{record,old},start,E.moved(v),E.grown(n,E.digit(W.byte(xs,v))),
      E.advance(xs,ptr,E.Shared{record,old},start,v,n,ls),m,limit)) : S.Value}:
  {==}

# Rebind the locals after each trip. Only the older temporaries differ.
def walk(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(k,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) ==
    D.trip(1n+k,S.Modulo{m},S.view(xs),S.word(start),S.word(v),S.word(n)) : S.Value}:
  match k:
    case 0n:
      %A.agree(0n,S.count(xs),xs,start,v,n,m) : {attempt(0n,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) == _ : S.Value}
      stop(xs,ptr,record,old,start,v,n,ls,m,limit)
    case 1n+ +i:
      %A.agree(1n+i,S.count(xs),xs,start,v,n,m) : {attempt(1n+i,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) == _ : S.Value}
      %walk(i,xs,ptr,record,old,start,E.moved(v),E.grown(n,E.digit(W.byte(xs,v))),E.advance(xs,ptr,E.Shared{record,old},start,v,n,ls),m,limit) :
        {attempt(1n+i,xs,ptr,E.Shared{record,old},start,v,n,ls,m,limit) == trip(xs,start,v,n,_) : S.Value}
      step(i,xs,ptr,record,old,start,v,n,ls,m,limit)
