import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./Query.bend as Q
import ./TokenLoop.bend as L
import ./TokenCall.bend as C
import ./WindowMachine.bend as M
import ./ArrayPathMachine.bend as P
import ./LenTargetWorld.bend as O
import ./LenTargetMachine.bend as E

# The second part of the function compares the member's token with the
# name len and then calls the array path query on the member's base.
def second(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,tail}: second(tail)
    case W.If32{_,_,W.If32{_,_,tail}}: tail
    case _: W.End{}

# The decision on the Boolean that the comparison leaves.
def decision() -> W.Code:
  second(E.body(E.member()))

def others(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,_,cells}}}: cells
    case _: W.Unknown{}

def fields(st: W.State) -> W.Slot:
  match st:
    case W.Editing{_,f}: f
    case _: W.Unknown{}

def site(+o: O.World, limit: Nat) -> L.Allocation:
  L.Edited{others(O.program(o)),fields(O.state(o)),limit,O.head(o),O.rows(o),W.Long{O.node(o)}}

def input(o: O.World) -> C.Input:
  match o:
    case O.Make{text,tokens,+xs,ys,zs,fs,a,b,c,+i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}:
      C.At{text,tokens,D.wide(D.value(xs,i,3n)),p,ht,dk,hk}

def context(+o: O.World, m: Nat) -> M.Context:
  match o:
    case O.Make{+text,+tokens,+xs,+ys,+zs,+fs,+a,+b,+c,+i,+p,+q,+r,+dt,+ht,+dk,+hk,+d0,+h0,+d1,+h1,+d2,+h2,+d3,+image}:
      M.State{dt,image,m,O.locals(O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image})}

# What the function returns once the comparison ends in the flow f.
def decided(f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  E.finish(E.run(E.failure(),W.leave(E.run(decision(),W.leave(E.run(W.Step{W.Get{5n},W.End{}},f,m,limit)),m,limit)),m,limit),m,limit)

def compared(+o: O.World, ls: W.Locals, +m: Nat, +limit: Nat) -> W.Flow:
  C.evaluate(site(o,limit),input(o),context(o,m),[108n,101n,110n],ls)

def entry(+o: O.World, +s: E.Spot, +m: Nat, +limit: Nat) ->
  {E.rest(o,E.left(s,o),m,limit) ==
   S.choose(S.bit(Nat.is_eq(D.wide(O.cell(o,2n)),21n)),S.choose(S.bit(Cmp.is_lt(Z.compare32(O.cell(o,11n),0n))),
     Q.load(0n,Nat.cmp(O.node(o),S.rows(O.nodes(o))),decided(compared(o,E.left(s,o),m,limit),m,limit)),O.miss(o)),O.miss(o)) : S.Value}:
  match o s:
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Shape{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Flags{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Index{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.First{}: {==}
    case O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image} E.Only{}: {==}
