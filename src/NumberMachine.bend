import Base
import ./Backedge.bend as Edge
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./NumberTrip.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def reader() -> W.Code:
  P.callee(P.call(P.inside(P.region(T.code()))))

def rest() -> W.Code:
  P.following(P.call(P.inside(P.region(T.code()))))

def waiting(+xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{0n},W.SetAt{6n,W.Frame{0n},W.SetAt{5n,W.Frame{0n},W.SetAt{5n,W.Frame{8n},
    W.SetAt{4n,W.Frame{0n},W.SetAt{0n,W.DirectSlice{ptr,S.count(xs),xs},
      W.SetAt{0n,W.Packed{ptr,S.count(xs),xs},W.BaseLocals{}}}}}}}}

def finish(f: W.Flow, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat, +limit: Nat) -> S.Value:
  back = W.limited(P.last(reader()),W.leave(W.limited(P.after(reader()),W.leave(f),m,limit)),m,limit)
  W.observe(W.limited(P.last(P.region(T.code())),
    W.leave(W.limited(rest(),W.resume(back,waiting(xs,ptr)),m,limit)),m,limit))

def attempt(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +ops = Edge.body(reader())
  finish(W.rounds(k,ops,W.scheduled(k,ops,E.ready(xs,ptr,E.Lent{},start,n,ls),E.holding(E.Lent{},v),m),m),xs,ptr,m,limit)

def stop(+xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == P.trip(S.count(xs),xs,start,v,n,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(1n+k,xs,ptr,start,v,n,ls,m,limit) == P.trip(S.count(xs),xs,start,v,n,
    attempt(k,xs,ptr,start,E.moved(v),E.grown(n,E.digit(W.byte(xs,v))),E.advance(xs,ptr,E.Lent{},start,v,n,ls),m,limit)) : S.Value}:
  {==}

def walk(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(k,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),
    D.trip(1n+k,S.Modulo{m},S.view(xs),S.word(start),S.word(v),S.word(n))) : S.Value}:
  match k:
    case 0n:
      %A.agree(0n,S.count(xs),xs,start,v,n,m) :
        {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),_) : S.Value}
      %P.closed(S.count(xs),xs,start,v,n,m,S.Fault{}) : {attempt(0n,xs,ptr,start,v,n,ls,m,limit) == _ : S.Value}
      stop(xs,ptr,start,v,n,ls,m,limit)
    case 1n+ +i:
      +b = W.byte(xs,v)
      +tail = A.next(1n+i,S.view(xs),start,v,n,b,m)
      %A.agree(1n+i,S.count(xs),xs,start,v,n,m) :
        {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == D.close(S.Modulo{m},S.word(S.count(xs)),_) : S.Value}
      %P.closed(S.count(xs),xs,start,v,n,m,tail) : {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == _ : S.Value}
      %walk(i,xs,ptr,start,E.moved(v),E.grown(n,E.digit(b)),E.advance(xs,ptr,E.Lent{},start,v,n,ls),m,limit) :
        {attempt(1n+i,xs,ptr,start,v,n,ls,m,limit) == P.trip(S.count(xs),xs,start,v,n,_) : S.Value}
      step(i,xs,ptr,start,v,n,ls,m,limit)
