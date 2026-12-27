import Base
import ./Signed.bend as Z
import ./Bounds.bend as B
import ./Residue.bend as R
import ./Threshold.bend as H
import ./Complement.bend as C
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# The bound is on the exclusive end of the addressed word.
def scale(i: Nat,n: Nat,fit: Z.Below(i,n)) ->
  Z.Below(Nat.add(Nat.mul(i,8n),8n),1n+Nat.mul(n,8n)):
  match i n:
    case _ 0n:
      match fit:
    case 0n 1n+k: Unit{}
    case 1n+j 1n+k: scale(j,k,fit)

def aligned(n: Nat) -> R.Cong(7n,Nat.mul(n,8n),0n):
  match n:
    case 0n: {==}
    case 1n+k:
      +k = k
      +x = Nat.mul(k,8n)
      R.join(7n,Nat.add(8n,x),x,0n,R.add_period(7n,x),aligned(k))

def shift(k: Nat,i: Nat,n: Nat,fit: Z.Below(Nat.add(i,8n),1n+n)) ->
  Z.Below(Nat.add(Nat.add(Nat.mul(k,8n),i),8n),1n+Nat.add(Nat.mul(k,8n),n)):
  match k:
    case 0n: fit
    case 1n+p: shift(p,i,n,fit)

def address(k: Nat,i: Nat) -> Nat:
  Nat.add(Nat.mul(k,8n),Nat.mul(i,8n))

def top(k: Nat,spare: Nat) -> Nat:
  Nat.add(Nat.mul(k,8n),Nat.add(520n,spare))

def room(+k: Nat,+i: Nat,+spare: Nat,fit: Z.Below(i,65n)) ->
  {W.room(address(k,i),8n,top(k,spare)) == True{} : Bool}:
  +at = address(k,i)
  +end = Nat.add(at,8n)
  +size = top(k,spare)
  %Equal.sym(Nat,Nat.mod(at,8n),0n,R.sum(7n,Nat.mul(k,8n),Nat.mul(i,8n),0n,0n,aligned(k),aligned(i))) :
    {Bool.and(Nat.is_eq(_,0n),Nat.is_le(end,size)) == True{} : Bool}
  H.le(end,size,shift(k,Nat.mul(i,8n),Nat.add(520n,spare),
    B.room(Nat.add(Nat.mul(i,8n),8n),521n,spare,scale(i,65n,fit))))

def checked(+k: Nat,+i: Nat,+spare: Nat,fit: Z.Below(i,65n) & Z.Below(i,65n)) ->
  {Bool.and(Nat.is_le(Nat.add(Nat.mul(i,8n),8n),520n),W.room(address(k,i),8n,top(k,spare))) ==
   True{} : Bool}:
  (a,b) = fit
  +end = Nat.add(Nat.mul(i,8n),8n)
  %Equal.sym(Bool,Nat.is_le(end,520n),True{},H.le(end,520n,scale(i,65n,a))) :
    {Bool.and(_,W.room(address(k,i),8n,top(k,spare))) == True{} : Bool}
  room(k,i,spare,b)

def live(size: Nat,rows: W.WordSpans) -> W.State:
  W.Copying{W.Saved{},size,W.ScratchWords{rows}}

def indexed(base: Nat,i: Nat,size: Nat,rows: W.WordSpans,ls: W.Locals,m: Nat) -> W.Flow:
  +args : W.Stack = W.Push{W.Scaled{i,8n},W.Push{W.Frame{base},W.EmptyStack{}}}
  F.path(W.step_with(W.Add32{},args,ls,live(size,rows),m,0n))

def computed(at: Nat,size: Nat,rows: W.WordSpans,ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{W.Frame{at},W.EmptyStack{}},live(size,rows)}

def access(+k: Nat,+spare: Nat,+i: Nat,+rows: W.WordSpans,+ls: W.Locals,m: Nat,
           width: {W.span_size(Nat.mul(k,8n),rows) == 520n : Nat},fit: Z.Below(i,65n)) ->
  {indexed(Nat.mul(k,8n),i,top(k,spare),rows,ls,m) == computed(address(k,i),top(k,spare),rows,ls) : W.Flow}:
  +at = address(k,i)
  +end = Nat.add(Nat.mul(i,8n),8n)
  +size = top(k,spare)
  +done = computed(at,size,rows,ls)
  %Equal.sym(Nat,W.span_size(Nat.mul(k,8n),rows),520n,width) :
    {F.path(W.Fork{Bool.and(Nat.is_le(end,_),W.room(at,8n,size)),done,W.Trap{}}) == done : W.Flow}
  %Equal.sym(Bool,Bool.and(Nat.is_le(end,520n),W.room(at,8n,size)),True{},checked(k,i,spare,C.twice(i,65n,fit))) :
    {F.path(W.Fork{_,done,W.Trap{}}) == done : W.Flow}
  {==}

# All six regions in insertion order. The three arrays can hold different
# values at every index. The initialization snapshots are independent.
def rows(a: W.WordWrites,b: W.WordWrites,c: W.WordWrites,
         x: W.WordWrites,y: W.WordWrites,z: W.WordWrites) -> W.WordSpans:
  W.WordSpan{1040n,520n,c,W.WordSpan{2600n,520n,z,W.WordSpan{520n,520n,b,
    W.WordSpan{2080n,520n,y,W.WordSpan{0n,520n,a,W.WordSpan{1560n,520n,x,W.NoSpans{}}}}}}}

def prev2(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(0n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(0n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(0n,2600n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)

def prev(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(520n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(520n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(65n,2080n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)

def curr(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(1040n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(1040n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(130n,1560n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)

def temp_a(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(1560n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(1560n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(195n,1040n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)

def temp_b(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(2080n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(2080n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(260n,520n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)

def temp_c(+i: Nat,+ls: W.Locals,m: Nat,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,
           +x: W.WordWrites,+y: W.WordWrites,+z: W.WordWrites,fit: Z.Below(i,65n)) ->
  {indexed(2600n,i,3120n,rows(a,b,c,x,y,z),ls,m) ==
   computed(Nat.add(2600n,Nat.mul(i,8n)),3120n,rows(a,b,c,x,y,z),ls) : W.Flow}:
  access(325n,0n,i,rows(a,b,c,x,y,z),ls,m,{==},fit)
