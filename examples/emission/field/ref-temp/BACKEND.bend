import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./CounterCall.bend as K
import ./DecimalCounter.bend as D
import ./DecimalParts.bend as P
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def locals(+xs: List<&2,Nat>,+n: Nat,+record: Nat,+data: Nat,+header: Nat,+i0: Nat,+i1: Nat) -> W.Locals:
  W.SetAt{0n,W.Record{record,0n,K.cells(header,data,n,xs)},
    W.ImageAt{16n,87n,5n,i1,L.last(),W.ImageAt{8n,87n,5n,i0,L.front(),W.BaseLocals{}}}}

def ran(+xs: List<&2,Nat>,+n: Nat,+record: Nat,+data: Nat,+header: Nat,+i0: Nat,+i1: Nat,+m: Nat) ->
  {W.field_counted(Target.code(),locals(xs,n,record,data,header,i0,i1),m,76n) == K.ending(L.front(),L.last(),n,record,header,76n) : W.Counted}:
  {==}

def Target.execution(xs,serial,record,data,header,i0,i1,m):
  +xs = xs
  +serial = serial
  +record = record
  +data = data
  +header = header
  +i0 = i0
  +i1 = i1
  +m = m
  K.carried(Target.code(),C.tree(),Target.inputs(xs,serial,record,data,header,i0,i1),locals(xs,B.low(64n,serial),record,data,header,i0,i1),
    C.inputs(xs,serial),K.env(xs,B.low(64n,serial)),D.entry(xs,B.low(64n,serial)),D.entry(xs,B.low(64n,serial)),
    xs,m,76n,9n,0n,K.ending(L.front(),L.last(),B.low(64n,serial),record,header,76n),
    D.saved(xs,B.low(64n,serial),S.sum(64n,B.low(64n,serial),1n),L.front(),L.last()),
    {==},{==},{==},{==},ran(xs,B.low(64n,serial),record,data,header,i0,i1,m),
    K.finished(L.front(),L.last(),xs,B.low(64n,serial),record,header,76n,m,P.masked(64n,serial)),
    K.source(L.front(),L.last(),xs,B.low(64n,serial),m,P.masked(64n,serial),{==}))
