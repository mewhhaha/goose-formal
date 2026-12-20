import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionEnter.bend as H
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./CodeSplit.bend as A
import ./Signed.bend as Z

# The three blocks have different fallthroughs and branch depths.
def close(f: W.Flow) -> W.Flow:
  W.leave(W.leave(W.leave(f)))

def rest(k: U.Scan,b: W.Code,c: W.Code,f: W.Flow,m: Nat) -> L.View:
  match k:
    case U.Fields{}:
      last : W.Code = W.Block{C.scan(1n,b),W.Block{C.scan(2n,c),W.End{}}}
      L.look(close(W.exec(W.Block{last,W.End{}},W.leave(f),m)))
    case U.Items{}:
      L.look(close(W.leave(W.exec(W.Block{C.scan(2n,c),W.End{}},W.leave(f),m))))
    case U.Variants{}: L.look(close(W.leave(W.leave(f))))

def start(k: U.Scan,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot) -> W.Flow:
  match k:
    case U.Items{}: R.start(ls,ys)
    case _: W.push(p,ls,W.EmptyStack{},R.state(ys))

def at(k: U.Scan) -> Nat:
  match k:
    case U.Items{}: 11n
    case _: 25n

def branch(+k: U.Scan,loop: W.Code,b: W.Code,c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,+m: Nat) -> L.View:
  ops = A.after(at(k),C.scan(U.mode(k),loop))
  rest(k,b,c,W.exec(ops,start(k,ls,ys,p),m),m)

def array(+n: Nat,+z: L.View,o: L.View) -> L.View:
  Bool.pick(L.View,Nat.is_eq(n,0n),z,
    Bool.pick(L.View,Nat.is_eq(n,1n),z,Bool.pick(L.View,Nat.is_ne(n,2n),o,z)))

def select(+k: Nat,+order: Cmp,+other: L.View,arr: L.View,fields: L.View,items: L.View,variants: L.View) -> L.View:
  +sign = Cmp.is_lt(order)
  +last = Bool.pick(L.View,Nat.is_ne(k,9n),other,Bool.pick(L.View,sign,other,variants))
  +pair = Bool.pick(L.View,Nat.is_ne(k,13n),last,items)
  Bool.pick(L.View,Nat.is_ne(k,5n),
    Bool.pick(L.View,Nat.is_ne(k,8n),pair,Bool.pick(L.View,sign,pair,fields)),arr)

def raw(a: W.Code,+b: W.Code,+c: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
        +p: W.Slot,+key: W.Slot,seed: W.Slot) -> L.View:
  +r = S.row_at(ys,i)
  select(S.cell(r,0n),Z.compare(S.cell(r,3n),0n),L.LiveSize{p,key,seed,R.state(ys)},
    array(S.cell(r,9n),L.LiveSize{p,key,W.Long{0n},R.state(ys)},L.LiveSize{p,key,W.Long{1n},R.state(ys)}),
    branch(U.Fields{},a,b,c,ls,ys,p,m),branch(U.Items{},b,b,c,ls,ys,p,m),branch(U.Variants{},c,b,c,ls,ys,p,m))

def evaluate(+arg: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+i: Nat,+m: Nat,
             +a: W.Code,+b: W.Code,+c: W.Code) ->
  {L.look(H.run(C.cases(a,b,c),H.ready(R.owner(arg,xs),i,ls),ys,m)) ==
   raw(a,b,c,H.ready(R.owner(arg,xs),i,ls),ys,i,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,3n)) : L.View}:
  {==}
