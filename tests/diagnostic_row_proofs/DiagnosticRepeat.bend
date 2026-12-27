import Base
import ./Bounds.bend as A
import ./Residue.bend as M
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./RoundFlow.bend as P
import ./DiagnosticCode.bend as Q
import ./DiagnosticIndex.bend as I
import ./DiagnosticRows.bend as R
import ./DiagnosticFill.bend as D

# Track the actual locals chain, including the machine's lookup cache
# at backedges. Each additional pass records exactly one offset.
def history(i: Nat,+k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  match i:
    case 0n: R.seed(dst,Nat.mul(k,8n),ls)
    case 1n+j:
      +j = j
      R.stored(1n+j,I.address(k,j),W.window(Q.initialize(),history(j,k,dst,ls)))

def ready(i: Nat,k: Nat,dst: Nat,ls: W.Locals) -> W.Locals:
  W.window(Q.initialize(),history(i,k,dst,ls))

def counter(i: Nat,k: Nat,dst: Nat,ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),29n) == D.cursor(i) : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def bound(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),28n) == W.Offset{65n} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: bound(j,k,dst,ls)

def place(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),27n) == W.Frame{Nat.mul(k,8n)} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: place(j,k,dst,ls)

def target(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),26n) == W.Frame{dst} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: target(j,k,dst,ls)

def value(i: Nat,+k: Nat,+dst: Nat,+ls: W.Locals) ->
  {W.get(ready(i,k,dst,ls),6n) == W.Long{0n} : W.Slot}:
  match i:
    case 0n: {==}
    case 1n+j: value(j,k,dst,ls)

def zeroes(i: Nat) -> W.WordWrites:
  match i:
    case 0n: W.AllZero{}
    case 1n+j:
      +j = j
      D.added(j,zeroes(j))

def zero(bit: Bool) -> {Bool.pick(Nat,bit,0n,0n) == 0n : Nat}:
  match bit:
    case True{}: {==}
    case False{}: {==}

def cleared(i: Nat,+offset: Nat) -> {W.word_value(offset,zeroes(i)) == 0n : Nat}:
  match i:
    case 0n: {==}
    case 1n+j:
      +j = j
      +test = Nat.is_eq(offset,Nat.mul(j,8n))
      %Equal.sym(Nat,W.word_value(offset,zeroes(j)),0n,cleared(j,offset)) :
        {Bool.pick(Nat,test,0n,_) == 0n : Nat}
      zero(test)

def rows(i: Nat,k: Nat,rest: W.WordSpans) -> W.WordSpans:
  D.span(k,zeroes(i),rest)

def back(+i: Nat,+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  W.Jump{0n,history(i,k,dst,ls),R.live(rows(i,k,rest))}

def done(+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  W.Jump{0n,ready(65n,k,dst,ls),R.live(rows(65n,k,rest))}

def continued(n: Nat,i: Nat,k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans,m: Nat) -> W.Flow:
  F.path(W.rounds(1n+n,Q.initialize(),back(i,k,dst,ls,rest),m))

def out(+k: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat) ->
  {continued(0n,65n,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}:
  +locals = ready(65n,k,dst,ls)
  +here = rows(65n,k,rest)
  +exit : W.Flow = W.Jump{1n,locals,R.live(here)}
  P.rounds(0n,Q.initialize(),W.iteration(Q.initialize(),locals,R.live(here),m),m,exit,
    D.header(65n,locals,here,m,counter(65n,k,dst,ls),bound(65n,k,dst,ls)))

def update(+n: Nat,+i: Nat,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
           size: {I.top(k,spare) == 3120n : Nat},fit: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {continued(1n+n,i,k,dst,ls,rest,m) == continued(n,1n+i,k,dst,ls,rest,m) : W.Flow}:
  +locals = ready(i,k,dst,ls)
  +state = R.live(rows(i,k,rest))
  P.rounds(1n+n,Q.initialize(),W.iteration(Q.initialize(),locals,state,m),m,back(1n+i,k,dst,ls,rest),
    D.turn(k,spare,i,locals,zeroes(i),rest,m,counter(i,k,dst,ls),bound(i,k,dst,ls),
      place(i,k,dst,ls),value(i,k,dst,ls),size,fit))

def repeat(n: Nat,+i: Nat,+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
           +size: {I.top(k,spare) == 3120n : Nat},+ends: {Nat.add(i,n) == 65n : Nat}) ->
  {continued(n,i,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}:
  match n:
    case 0n:
      %Equal.sym(Nat,i,65n,Equal.trans(Nat,i,Nat.add(i,0n),65n,Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)) :
        {continued(0n,_,k,dst,ls,rest,m) == done(k,dst,ls,rest) : W.Flow}
      out(k,dst,ls,rest,m)
    case 1n+j:
      +j = j
      +fit : {Nat.is_lt(i,65n) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool}
        M.more(i,j)
      Equal.trans(W.Flow,continued(1n+j,i,k,dst,ls,rest,m),continued(j,1n+i,k,dst,ls,rest,m),done(k,dst,ls,rest),
        update(j,i,k,spare,dst,ls,rest,m,size,fit),
        repeat(j,1n+i,k,spare,dst,ls,rest,m,size,
          Equal.trans(Nat,1n+Nat.add(i,j),Nat.add(i,1n+j),65n,
            Equal.sym(Nat,Nat.add(i,1n+j),1n+Nat.add(i,j),A.right_succ(i,j)),ends)))

# The real bounded-loop dispatch re-enters exactly 65 times and takes
# one last pass through the condition to leave the surrounding block.
def loop_code() -> W.Code:
  W.Loop{Q.initialize(),W.End{}}

def start(+k: Nat,dst: Nat,ls: W.Locals,rest: W.WordSpans) -> W.Flow:
  R.initialized(history(0n,k,dst,ls),rows(0n,k,rest))

def finished(+k: Nat,+spare: Nat,+dst: Nat,+ls: W.Locals,+rest: W.WordSpans,+m: Nat,
             size: {I.top(k,spare) == 3120n : Nat}) ->
  {F.path(W.limited_in(loop_code(),start(k,dst,ls,rest),m,10n,3120n)) == done(k,dst,ls,rest) : W.Flow}:
  repeat(65n,0n,k,spare,dst,ls,rest,m,size,{==})
