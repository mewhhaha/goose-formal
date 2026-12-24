import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./SearchCounter.bend as Q
import ./SearchCounterCall.bend as K
import ./SearchCounterRun.bend as X
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The three arguments that the linked theorem spells in its own way. Each
# is compared alone, so neither checker runs a program to match the types.
def passed(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+record: Nat,+data: Nat,+header: Nat,+first: Nat,+rows: Nat,
           +a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat) ->
  {Target.inputs(xs,serial,t,value,record,data,header,first,rows,a,b,c,d,e) ==
   X.args(X.receiver(record,X.cells(header,data,rows,first,B.low(64n,serial),xs,t)),B.low(64n,value),N.statics(N.Images{a,b,c,d,e})) : W.Locals}:
  {==}

def owned(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>) ->
  {S.put(0n,S.buffer(xs),S.put(9n,S.word64(serial),S.put(23n,S.table(t),S.blank()))) == Q.entry(xs,B.low(64n,serial),t) : S.Value}:
  {==}

def opened(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {C.inputs(xs,serial,t,value) == E.env(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{}) : G.Env}:
  {==}

def respelled(+ls: W.Locals,+ms: W.Locals,+v: S.Value,+w: S.Value,+e: G.Env,+f: G.Env,+t: List<&2,List<&2,Nat>>,+m: Nat,
              one: {ls == ms : W.Locals},two: {v == w : S.Value},three: {e == f : G.Env},
              same: {W.search_counter(Target.code(),ms,m,150n,t,9n,0n,w) == G.eval(C.tree(),f,S.Modulo{m}) : S.Value}) ->
  {W.search_counter(Target.code(),ls,m,150n,t,9n,0n,v) == G.eval(C.tree(),e,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,ls,ms,one) : {W.search_counter(Target.code(),_,m,150n,t,9n,0n,v) == G.eval(C.tree(),e,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,v,w,two) : {W.search_counter(Target.code(),ms,m,150n,t,9n,0n,_) == G.eval(C.tree(),e,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,e,f,three) : {W.search_counter(Target.code(),ms,m,150n,t,9n,0n,w) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
  same

def Target.execution(xs,serial,channels,value,record,data,header,first,rows,a,b,c,d,e,m):
  +xs = xs
  +serial = serial
  +t = channels
  +value = value
  +record = record
  +data = data
  +header = header
  +first = first
  +rows = rows
  +a = a
  +b = b
  +c = c
  +d = d
  +e = e
  +m = m
  respelled(Target.inputs(xs,serial,t,value,record,data,header,first,rows,a,b,c,d,e),
    X.args(X.receiver(record,X.cells(header,data,rows,first,B.low(64n,serial),xs,t)),B.low(64n,value),N.statics(N.Images{a,b,c,d,e})),
    S.put(0n,S.buffer(xs),S.put(9n,S.word64(serial),S.put(23n,S.table(t),S.blank()))),Q.entry(xs,B.low(64n,serial),t),
    C.inputs(xs,serial,t,value),E.env(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{}),t,m,
    passed(xs,serial,t,value,record,data,header,first,rows,a,b,c,d,e),owned(xs,serial,t),opened(xs,serial,t,value),
    K.compiled(record,header,data,rows,first,B.low(64n,serial),xs,t,B.low(64n,value),G.EmptyEnv{},N.Images{a,b,c,d,e},m,P.masked(64n,serial),P.masked(64n,value)))
