import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./ArrayPath.bend as A
import ./ArrayPathMachine.bend as P
import ./Target.bend as T

# Every table and address that the function receives. The rows are the
# program text, tokens, nodes, types, symbols and facts. The flag and the
# two numbers a and b are the path on entry, and i is the queried node.
type World is Data:
  Make{text: List<&2,Nat>, tokens: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
       zs: List<&2,List<&2,Nat>>, fs: List<&2,List<&2,Nat>>, a: Nat, b: Nat, c: Bool, i: Nat, p: Nat, q: Nat, r: Nat,
       dt: Nat, ht: Nat, dk: Nat, hk: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, h2: Nat, d3: Nat, image: Nat}

def nodes(o: World) -> List<&2,List<&2,Nat>>:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: xs

def node(o: World) -> Nat:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: i

def cell(+o: World, k: Nat) -> Nat:
  D.value(nodes(o),node(o),k)

def flag(o: World, k: Nat) -> Nat:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,+i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: D.value(zs,D.wide(D.value(xs,i,11n)),k)

def symbols(o: World) -> List<&2,List<&2,Nat>>:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: zs

def miss(o: World) -> S.Value:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: A.miss(b,c)

def locals(o: World) -> W.Locals:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      T.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image)

def program(o: World) -> W.Slot:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      P.program(p,d0,h0,d1,h1,d2,h2,text,tokens,dt,ht,dk,hk,xs,ys,zs)

def state(o: World) -> W.State:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: P.output(P.output_record(r,a,b,c))

def facts(o: World) -> W.Slot:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: P.facts(q,d3,fs)

def output(o: World) -> W.Slot:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: P.output_record(r,a,b,c)

def image(o: World) -> W.Locals:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: W.ImageAt{47n,82n,2n,image,[108n,101n,110n],W.BaseLocals{}}

def head(o: World) -> W.Slot:
  P.nodes(program(o))

def rows(o: World) -> W.Slot:
  P.table(head(o))

def symbol_head(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{_,_,W.Cell{48n,h,_}}}}}}: h
    case _: W.Unknown{}

# The array path query on node j, run in a new frame above the caller's.
def flow(o: World, j: Nat, +m: Nat, +limit: Nat) -> W.Flow:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      P.run(P.code(),P.start(P.inputs(P.Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image},xs,ys,zs,fs,a,b,c,j)),m,limit)

def path(o: World, j: Nat) -> S.Value:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}: A.result(xs,ys,zs,fs,b,c,j)

def answered(+o: World, +j: Nat, +m: Nat) ->
  {P.strict(flow(o,j,m,1n+S.rows(nodes(o)))) == path(o,j) : S.Value}:
  match o:
    case Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      P.compiled(xs,ys,zs,fs,a,b,c,j,P.Nested{p,q,r,d0,h0,d1,h1,d2,h2,d3,text,tokens,dt,ht,dk,hk,image},m)
