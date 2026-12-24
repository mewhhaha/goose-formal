import Base
import ./ArrayRefCode.bend as K
import ./ArrayRefMachine.bend as M
import ./ArrayRefQuery.bend as Z
import ./ArrayRefSource.bend as R
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./PROOF.bend as User
import ./SearchCounter.bend as Q
import ./SearchCounterRun.bend as X
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The arguments that the linked theorem spells in its own way. Each is
# compared alone, so neither checker runs a program to match the types.
def passed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+id: Nat,
           +p: Nat,+record: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+data: Nat,+header: Nat,+first: Nat,+rows: Nat,
           +a0: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat,+a5: Nat,+a6: Nat,+a7: Nat) ->
  {Target.inputs(xs,ys,os,serial,t,value,id,p,record,d,h,e,g,data,header,first,rows,a0,a1,a2,a3,a4,a5,a6,a7) ==
   K.args(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,B.low(64n,serial),os,t)),B.low(64n,id),B.low(64n,value),N.Images{a0,a1,a2,a3,a4,a5,a6,a7}) : W.Locals}:
  {==}

def owned(+os: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>) ->
  {S.put(0n,S.buffer(os),S.put(9n,S.word64(serial),S.put(23n,S.table(t),S.blank()))) == Q.entry(os,B.low(64n,serial),t) : S.Value}:
  {==}

def respelled(+ls: W.Locals,+ms: W.Locals,+v: S.Value,+w: S.Value,+c: G.Expr,+b: G.Expr,+e: G.Env,+f: G.Env,
              +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+t: List<&2,List<&2,Nat>>,+m: Nat,+k: Nat,+j: Nat,
              five: {k == j : Nat},one: {ls == ms : W.Locals},two: {v == w : S.Value},three: {c == b : G.Expr},four: {e == f : G.Env},
              same: {W.queried_counter(Target.code(),Target.queries(),ms,m,j,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,w) == G.eval(b,f,S.Modulo{m}) : S.Value}) ->
  {W.queried_counter(Target.code(),Target.queries(),ls,m,k,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,v) == G.eval(c,e,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,ls,ms,one) :
    {W.queried_counter(Target.code(),Target.queries(),_,m,k,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,v) == G.eval(c,e,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,v,w,two) :
    {W.queried_counter(Target.code(),Target.queries(),ms,m,k,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,_) == G.eval(c,e,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Expr,c,b,three) :
    {W.queried_counter(Target.code(),Target.queries(),ms,m,k,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,w) == G.eval(_,e,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,e,f,four) :
    {W.queried_counter(Target.code(),Target.queries(),ms,m,k,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,w) == G.eval(b,_,S.Modulo{m}) : S.Value}
  %Equal.sym(Nat,k,j,five) :
    {W.queried_counter(Target.code(),Target.queries(),ms,m,_,ys,xs,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),t,9n,0n,w) == G.eval(b,f,S.Modulo{m}) : S.Value}
  same

def Target.execution(xs,ys,os,serial,channels,value,id,p,record,d,h,e,g,data,header,first,rows,a0,a1,a2,a3,a4,a5,a6,a7,m):
  +xs = xs
  +ys = ys
  +os = os
  +serial = serial
  +t = channels
  +value = value
  +id = id
  +p = p
  +record = record
  +d = d
  +h = h
  +e = e
  +g = g
  +data = data
  +header = header
  +first = first
  +rows = rows
  +a0 = a0
  +a1 = a1
  +a2 = a2
  +a3 = a3
  +a4 = a4
  +a5 = a5
  +a6 = a6
  +a7 = a7
  +m = m
  respelled(Target.inputs(xs,ys,os,serial,t,value,id,p,record,d,h,e,g,data,header,first,rows,a0,a1,a2,a3,a4,a5,a6,a7),
    K.args(Z.owner(p,d,h,e,g,xs,ys),X.receiver(record,X.cells(header,data,rows,first,B.low(64n,serial),os,t)),B.low(64n,id),B.low(64n,value),N.Images{a0,a1,a2,a3,a4,a5,a6,a7}),
    S.put(0n,S.buffer(os),S.put(9n,S.word64(serial),S.put(23n,S.table(t),S.blank()))),Q.entry(os,B.low(64n,serial),t),
    C.tree(),R.program(),C.inputs(xs,ys,os,serial,t,value,id),R.input(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,value)),xs,ys,t,m,225n,N.room(),
    {==},passed(xs,ys,os,serial,t,value,id,p,record,d,h,e,g,data,header,first,rows,a0,a1,a2,a3,a4,a5,a6,a7),owned(os,serial,t),User.tree(),User.inputs(xs,ys,os,serial,t,value,id),
    M.machine(p,d,h,e,g,xs,ys,B.low(64n,id),data,os,record,header,rows,first,B.low(64n,serial),t,B.low(64n,value),N.Images{a0,a1,a2,a3,a4,a5,a6,a7},m,P.masked(64n,serial),P.masked(64n,value)))
