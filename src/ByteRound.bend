import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./ByteField.bend as H
import ./ByteFrame.bend as R
import ./FieldMachine.bend as F
import ./Iteration.bend as I
import ./Refine.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def rows(d: Nat,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  cols : W.Slot = W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Dword{},
    W.Column{32n,6n,W.Dword{},W.Column{48n,10n,W.Dword{},W.Unknown{}}}}}
  W.Rows{d,64n,W.ReadOnly{cols},xs}

def fetch(r: W.Slot,h: Nat,ls: W.Locals) -> W.Locals:
  +r = r
  W.SetAt{7n,r,W.SetAt{3n,W.Header{h,r},ls}}

def chosen(+r: W.Slot,+h: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{j},fetch(r,h,fetch(r,h,ls))}

def next(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  S.link(True{},D.cell(xs,j,6n))

def back(first: Bool,+xs: List<&2,List<&2,Nat>>,+d: Nat,+h: Nat,+j: Nat,+ls: W.Locals) -> W.Locals:
  +r = rows(d,xs)
  prev = Bool.pick(W.Locals,first,chosen(r,h,j,ls),fetch(r,h,ls))
  W.SetAt{6n,W.Long{next(xs,j)},fetch(r,h,prev)}

def run(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,j: Nat,
        p: Nat,d: Nat,h: Nat,e: Nat,a: Nat,+m: Nat,ls: W.Locals,limit: Nat) -> S.Value:
  start = R.start(xs,ys,i,j,p,d,h,e,a,ls)
  R.finish(xs,ys,R.resume(n,ys,start,m),m,limit)

def again(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,j: Nat,
          p: Nat,d: Nat,h: Nat,e: Nat,a: Nat,m: Nat,ls: W.Locals,limit: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: run(k,xs,ys,i,j,p,d,h,e,a,m,ls,limit)

def evaluate(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
             +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+ls: W.Locals,+limit: Nat,+global: W.Locals) -> S.Value:
  +r = R.tree(xs,ys,i,p,d,h,e,a)
  +s = R.start(xs,ys,i,j,p,d,h,e,a,ls)
  yes = R.publish(xs,ys,r,i,True{},global,chosen(rows(d,xs),h,j,s),m,limit,n)
  no = R.publish(xs,ys,r,i,False{},global,s,m,limit,n)
  left = again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(True{},xs,d,h,j,s),limit)
  right = again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(False{},xs,d,h,j,s),limit)
  H.branch(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(B.single(19n,D.cell(xs,j,1n)),0n),
    ys,S.link(True{},D.cell(xs,j,10n)),yes,no,left,right)

def turn(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+ls: W.Locals,+limit: Nat) ->
  {run(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit) ==
   evaluate(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit,W.shared(ls)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def goal(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, j: Nat, +f: Bool) -> S.Value:
  D.scan(n,xs,ys,j,F.machine(xs,ys,i,f,True{}),F.machine(xs,ys,i,f,False{}))

def one(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,
        +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+ls: W.Locals,+limit: Nat,
        flag: {W.shared(ls) == R.policy(f) : W.Locals},
        left: {again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(True{},xs,d,h,j,R.start(xs,ys,i,j,p,d,h,e,a,ls)),limit)
                == goal(n,xs,ys,i,next(xs,j),f) : S.Value},
        right: {again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(False{},xs,d,h,j,R.start(xs,ys,i,j,p,d,h,e,a,ls)),limit)
                == goal(n,xs,ys,i,next(xs,j),f) : S.Value}) ->
  {run(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit) == goal(1n+n,xs,ys,i,j,f) : S.Value}:
  +s = R.start(xs,ys,i,j,p,d,h,e,a,ls)
  +r = R.tree(xs,ys,i,p,d,h,e,a)
  +hit = chosen(rows(d,xs),h,j,s)
  %Equal.sym(S.Value,run(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit),
    evaluate(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit,W.shared(ls)),turn(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit)) :
    {_ == goal(1n+n,xs,ys,i,j,f) : S.Value}
  %Equal.sym(W.Locals,W.shared(ls),R.policy(f),flag) :
    {evaluate(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit,_) == goal(1n+n,xs,ys,i,j,f) : S.Value}
  H.agree(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(B.single(19n,D.cell(xs,j,1n)),0n),
    ys,S.link(True{},D.cell(xs,j,10n)),
    R.publish(xs,ys,r,i,True{},R.policy(f),hit,m,limit,n),
    R.publish(xs,ys,r,i,False{},R.policy(f),s,m,limit,n),
    again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(True{},xs,d,h,j,s),limit),
    again(n,xs,ys,i,next(xs,j),p,d,h,e,a,m,back(False{},xs,d,h,j,s),limit),
    F.machine(xs,ys,i,f,True{}),F.machine(xs,ys,i,f,False{}),goal(n,xs,ys,i,next(xs,j),f),
    R.call(xs,ys,i,f,True{},p,d,h,e,a,m,limit,n,hit),R.call(xs,ys,i,f,False{},p,d,h,e,a,m,limit,n,s),left,right)

def pair(-P: Type, -x: W.Locals, -y: W.Locals, q: {x == y : W.Locals} & {x == y : W.Locals},
         go: {x == y : W.Locals} -> {x == y : W.Locals} -> P) -> P:
  (a,b) = q
  go(a,b)

def copies(-P: Type, -x: W.Locals, -y: W.Locals, q: {x == y : W.Locals},
           go: {x == y : W.Locals} -> {x == y : W.Locals} -> {x == y : W.Locals} -> P) -> P:
  pair(P,x,y,A.duplicate(W.Locals,x,y,q),a => b =>
    pair(P,x,y,A.duplicate(W.Locals,x,y,b),go(a)))

# Invalid links and a jump past the budget both fault. A hit can
# terminate on any iteration including the last one.
def simulate(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+f: Bool,
             +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+ls: W.Locals,+limit: Nat,
             flag: {W.shared(ls) == R.policy(f) : W.Locals}) ->
  {run(n,xs,ys,i,j,p,d,h,e,a,m,ls,limit) == goal(1n+n,xs,ys,i,j,f) : S.Value}:
  match n:
    case 0n: one(0n,xs,ys,i,j,f,p,d,h,e,a,m,ls,limit,flag,{==},{==})
    case 1n+ +k:
      +s = R.start(xs,ys,i,j,p,d,h,e,a,ls)
      copies({run(1n+k,xs,ys,i,j,p,d,h,e,a,m,ls,limit) == goal(2n+k,xs,ys,i,j,f) : S.Value},
        W.shared(ls),R.policy(f),flag,here => left => right =>
        one(1n+k,xs,ys,i,j,f,p,d,h,e,a,m,ls,limit,here,
          simulate(k,xs,ys,i,next(xs,j),f,p,d,h,e,a,m,back(True{},xs,d,h,j,s),limit,left),
          simulate(k,xs,ys,i,next(xs,j),f,p,d,h,e,a,m,back(False{},xs,d,h,j,s),limit,right)))

def scan(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat,+ls: W.Locals,
         flag: {W.shared(ls) == R.policy(f) : W.Locals}) ->
  {R.run(xs,ys,S.rows(xs),R.start(xs,ys,i,D.cell(ys,i,4n),p,d,h,e,a,ls),m,1n+S.rows(xs)) ==
   goal(1n+S.rows(xs),xs,ys,i,D.cell(ys,i,4n),f) : S.Value}:
  +n = S.rows(xs)
  +j = D.cell(ys,i,4n)
  +entry = R.start(xs,ys,i,j,p,d,h,e,a,ls)
  +res = R.resume(n,ys,entry,m)
  %Equal.sym(W.Flow,R.apply(W.End{},res,m,1n+n),res,I.ended_in(res,m,1n+n,48n)) :
    {R.finish(xs,ys,_,m,1n+n) == goal(1n+n,xs,ys,i,j,f) : S.Value}
  simulate(n,xs,ys,i,j,f,p,d,h,e,a,m,ls,1n+n,flag)
