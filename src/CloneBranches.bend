import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CloneCode.bend as C
import ./CloneLoop.bend as U
import ./CloneEnter.bend as N
import ./SizeReturn.bend as R
import ./CodeSplit.bend as A
import ./Signed.bend as Z

def close(f: W.Flow,m: Nat) -> W.Flow:
  W.leave(f)

def last(b: W.Code,c: W.Code) -> W.Code:
  W.Block{C.scan(1n,b),W.Block{C.scan(2n,c),W.End{}}}

def other(a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  W.Block{W.Block{C.scan(0n,a),W.Block{last(b,c),W.End{}}},W.End{}}

# The fallthrough and break labels depend on which test matched.
def rest(k: U.Scan,b: W.Code,c: W.Code,f: W.Flow,+m: Nat) -> U.View:
  match k:
    case U.Fields{}:
      U.look(close(close(W.exec(W.Block{last(b,c),W.End{}},W.leave(f),m),m),m))
    case U.Variants{}:
      U.look(close(close(close(W.exec(W.Block{C.scan(2n,c),W.End{}},W.leave(f),m),m),m),m))
    case U.Items{}: U.look(close(close(close(close(f,m),m),m),m))

def start(k: U.Scan,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot) -> W.Flow:
  match k:
    case U.Items{}: R.start(ls,ys)
    case _: W.push(p,ls,W.EmptyStack{},R.state(ys))

def at(k: U.Scan) -> Nat:
  match k:
    case U.Items{}: 11n
    case _: 25n

def branch(+k: U.Scan,loop: W.Code,b: W.Code,c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> U.View:
  ops = A.after(at(k),C.scan(U.mode(k),loop))
  rest(k,b,c,W.exec(ops,start(k,ls,ys,p),m),m)

def array(child: W.Code,t: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> U.View:
  U.look(close(W.exec(t,W.leave(W.exec(A.after(11n,C.array(child)),R.start(ls,ys),m)),m),m))

def select(+k: Nat,+order: Cmp,+none: U.View,arr: U.View,fields: U.View,variants: U.View,items: U.View) -> U.View:
  +sign = Cmp.is_lt(order)
  +last = Bool.pick(U.View,Nat.is_ne(k,13n),none,items)
  +pair = Bool.pick(U.View,Nat.is_ne(k,9n),last,Bool.pick(U.View,sign,last,variants))
  Bool.pick(U.View,Nat.is_ne(k,5n),
    Bool.pick(U.View,Nat.is_ne(k,8n),pair,Bool.pick(U.View,sign,pair,fields)),arr)

def raw(child: W.Code,+a: W.Code,+b: W.Code,+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
        +p: W.Slot,key: W.Slot,depth: W.Slot) -> U.View:
  +r = S.row_at(ys,i)
  select(S.cell(r,0n),Z.compare(S.cell(r,3n),0n),U.LiveLoop{p,key,depth,W.Flag{False{}},R.state(ys)},
    array(child,other(a,b,c),ls,ys,m),
    branch(U.Fields{},a,b,c,ls,ys,p,m),branch(U.Variants{},b,b,c,ls,ys,p,m),branch(U.Items{},c,b,c,ls,ys,p,m))

def evaluate(+arg: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
             +child: W.Code,+a: W.Code,+b: W.Code,+c: W.Code) ->
  {U.look(N.run(C.cases(child,a,b,c),N.ready(R.owner(arg,xs),i,ls),ys,m)) ==
   raw(child,a,b,c,N.ready(R.owner(arg,xs),i,ls),ys,i,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,2n)) : U.View}:
  {==}
