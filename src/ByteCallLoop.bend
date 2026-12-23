import Base
import ./ByteCallCode.bend as C
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteField.bend as H
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def out(+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+v: Bool) -> S.Value:
  T.write(S.rows(T.initial(a)),xs,ys,i,f,v)

def goal(n: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,j: Nat,+f: Bool) -> S.Value:
  D.scan(n,xs,ys,j,out(a,xs,ys,i,f,True{}),out(a,xs,ys,i,f,False{}))

def rest(full: Bool,+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+j: Nat,+base: W.Locals) -> W.Locals:
  T.fetch(p,T.after(full,p,j,base))

def again(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+j: Nat,full: Bool,
          +base: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  T.loop(u,xs,ys,T.cursor(T.next(xs,j),rest(full,T.owner(a,xs),xs,j,base)),m,mode)

def moved(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +base: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  +p = T.owner(a,xs)
  H.branch(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),T.dead(xs,j),ys,S.link(True{},D.cell(xs,j,10n)),
    T.field(u,xs,ys,T.after(True{},p,j,base),m,mode),C.finish(xs,W.Jump{1n,T.cursor(j,base),C.state(ys)},m,mode),
    again(u,a,xs,ys,j,True{},base,m,mode),again(u,a,xs,ys,j,False{},base,m,mode))

# Follow both exits of the field test to the next loop header.
def follow(+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           +base: W.Locals,+m: Nat,+mode: C.Mode,length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
           +rec: {W.get(base,0n) == T.owner(a,xs) : W.Slot}) ->
  {T.loop(T.step(u),xs,ys,T.cursor(j,base),m,mode) == moved(u,a,xs,ys,j,base,m,mode) : S.Value}:
  +p = T.owner(a,xs)
  +o = Nat.cmp(j,S.rows(xs))
  +start = T.loop(T.step(u),xs,ys,T.cursor(j,base),m,mode)
  +end = C.finish(xs,W.Jump{1n,T.cursor(j,base),C.state(ys)},m,mode)
  +neg = S.bit(Cmp.is_lt(Z.compare(j,0n)))
  +ty = S.link(True{},D.cell(xs,j,10n))
  +hit = T.field(u,xs,ys,T.after(True{},p,j,base),m,mode)
  +n = S.rows(ys)
  +a1 = T.go(u,xs,ys,T.after(True{},p,j,base),m,mode)
  +a2 = T.go(u,xs,ys,T.after(False{},p,j,base),m,mode)
  %T.advance(u,a,xs,ys,j,True{},base,m,mode,rec) :
    {start == S.choose(neg,end,Q.load(1n,o,S.choose(S.bit(T.dead(xs,j)),Q.load(0n,o,T.scalar(n,ys,ty,hit,_)),
      Q.load(1n,o,again(u,a,xs,ys,j,False{},base,m,mode))))) : S.Value}
  %T.advance(u,a,xs,ys,j,False{},base,m,mode,rec) :
    {start == S.choose(neg,end,Q.load(1n,o,S.choose(S.bit(T.dead(xs,j)),Q.load(0n,o,T.scalar(n,ys,ty,hit,a1)),_))) : S.Value}
  %Equal.sym(Nat,n,S.rows(T.initial(a)),length) : {start == T.visit(_,u,a,xs,ys,j,base,m,mode) : S.Value}
  T.turn(u,a,xs,ys,j,base,m,mode,rec)

# Both ways to the next field reach the same cursor with different
# temporary registers. Only the receiver, key and flag must survive.
def one(+n: Nat,+u: W.Code,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,
        +base: W.Locals,+m: Nat,+mode: C.Mode,length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
        +rec: {W.get(base,0n) == T.owner(a,xs) : W.Slot},+key: {W.get(base,1n) == W.Long{i} : W.Slot},
        +flag: {W.shared(base) == T.policy(f) : W.Locals},
        left: {again(u,a,xs,ys,j,True{},base,m,mode) == goal(n,a,xs,ys,i,T.next(xs,j),f) : S.Value},
        right: {again(u,a,xs,ys,j,False{},base,m,mode) == goal(n,a,xs,ys,i,T.next(xs,j),f) : S.Value}) ->
  {T.loop(T.step(u),xs,ys,T.cursor(j,base),m,mode) == goal(1n+n,a,xs,ys,i,j,f) : S.Value}:
  +p = T.owner(a,xs)
  +start = T.loop(T.step(u),xs,ys,T.cursor(j,base),m,mode)
  Equal.trans(S.Value,start,moved(u,a,xs,ys,j,base,m,mode),goal(1n+n,a,xs,ys,i,j,f),
    follow(u,a,xs,ys,j,base,m,mode,length,rec),
    H.agree(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),T.dead(xs,j),ys,S.link(True{},D.cell(xs,j,10n)),
      T.field(u,xs,ys,T.after(True{},p,j,base),m,mode),C.finish(xs,W.Jump{1n,T.cursor(j,base),C.state(ys)},m,mode),
      again(u,a,xs,ys,j,True{},base,m,mode),again(u,a,xs,ys,j,False{},base,m,mode),
      out(a,xs,ys,i,f,True{}),out(a,xs,ys,i,f,False{}),goal(n,a,xs,ys,i,T.next(xs,j),f),
      T.found(u,a,xs,ys,i,f,T.after(True{},p,j,base),m,mode,rec,key,flag),
      T.missed(a,xs,ys,i,f,T.cursor(j,base),m,mode,rec,key,flag),left,right))

def simulate(n: Nat,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,
             +base: W.Locals,+m: Nat,+mode: C.Mode,+length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
             +rec: {W.get(base,0n) == T.owner(a,xs) : W.Slot},+key: {W.get(base,1n) == W.Long{i} : W.Slot},
             +flag: {W.shared(base) == T.policy(f) : W.Locals}) ->
  {T.loop(W.unroll(n,C.ops()),xs,ys,T.cursor(j,base),m,mode) == goal(n,a,xs,ys,i,j,f) : S.Value}:
  match n mode:
    case 0n C.Top{_}: {==}
    case 0n C.Round{}: {==}
    case 1n+ +k +mode:
      +p = T.owner(a,xs)
      one(k,W.unroll(k,C.ops()),a,xs,ys,i,j,f,base,m,mode,length,rec,key,flag,
        simulate(k,a,xs,ys,i,T.next(xs,j),f,rest(True{},p,xs,j,base),m,mode,length,rec,key,flag),
        simulate(k,a,xs,ys,i,T.next(xs,j),f,rest(False{},p,xs,j,base),m,mode,length,rec,key,flag))
