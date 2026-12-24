import Base
import ./Arithmetic.bend as Add
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationLine.bend as Li
import ./LocationLoop.bend as Lo
import ./LocationSign.bend as N
import ./LocationTrip.bend as Q
import ./SelectedFlow.bend as F
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The result for a line and a column, or for a loop that failed.
def shown(+xs: List<&2,Nat>,+ys: List<&2,Nat>,v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Pair{S.Word{+l},S.Word{+c}}}: S.Good{S.Buffer{xs,Li.tailed(ys,l,c)}}
    case _: S.Fault{}

def opposite(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def not(+b: Bool,no: {True{} == Bool.not(b) : Bool},yes: A.Truth(b)) -> Empty:
  match b:
    case True{}: %Equal.sym(Bool,True{},False{},no) : A.Truth(_) Unit{}
    case False{}: yes

# Both sides of the loop take the same branch.
def decided(-go: W.Flow -> S.Value,-see: S.Value -> S.Value,+a: Bool,+b: Bool,+g: Bool,+h: Bool,+last: W.Flow,+x: W.Flow,+y: W.Flow,+end: S.Value,+u: S.Value,+v: S.Value,
            bad: {go(W.Trap{}) == see(S.Fault{}) : S.Value},side: {b == Bool.not(g) : Bool},done: {go(last) == see(end) : S.Value},
            left: {go(x) == see(u) : S.Value},right: {go(y) == see(v) : S.Value}) ->
  {go(Lo.choice(a,b,g,h,last,x,y)) == see(Q.pick(a,g,h,end,u,v)) : S.Value}:
  match a b g h:
    case True{} _ _ _: done
    case False{} True{} False{} _: bad
    case False{} False{} False{} _: bad
    case False{} True{} True{} _: Empty.absurd({go(W.Trap{}) == see(Q.pick(False{},True{},h,end,u,v)) : S.Value},not(True{},side,Unit{}))
    case False{} False{} True{} True{}: right
    case False{} False{} True{} False{}: left

def quiet(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> Lo.Quiet:
  Lo.Written{W.Saved{},xs,ys,S.count(ys),S.count(ys),cap,64n,mem}

def resume(+m: Nat,+limit: Nat,f: W.Flow) -> S.Value:
  L.from(C.after(242n,L.line()),W.leave(f),m,limit)

# A bound as a test result, which can be used more than once.
def Fits(+k: Nat,+x: Nat) -> Data: {Nat.is_lt(x,Z.weight(k)) == True{} : Bool}

def bounded(+k: Nat,+x: Nat,fit: Fits(k,x)) -> Z.Below(x,Z.weight(k)):
  R.below(x,Z.weight(k),%Equal.sym(Bool,Nat.is_lt(x,Z.weight(k)),True{},fit) : A.Truth(_)
    Unit{})

def summed(+k: Nat,+a: Nat,+b: Nat) -> Fits(k,S.sum(k,a,b)):
  %Equal.sym(Nat,S.sum(k,a,b),Nat.mod(Nat.add(a,b),Z.weight(k)),Add.addition(k,a,b)) : {Nat.is_lt(_,Z.weight(k)) == True{} : Bool}
  R.smaller(Nat.mod(Nat.add(a,b),Z.weight(k)),Z.weight(k),R.fits(Z.mask(k),Nat.add(a,b)))

def one(+k: Nat) -> Fits(1n+k,1n):
  {==}

# The loop and everything after it, for any number of visits.
def looped(n: Nat,+q: Nat,+d: Nat,+text: List<&2,Nat>,+r: W.Slot,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+o: W.Locals,
           +ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,
           +rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},+low: Fits(64n,l),+high: Fits(64n,c),+out: O.Holds(o,2n,O.out(ptr,xs,cap)),
           +frame: O.Holds(o,3n,W.Frame{0n}),+room: Li.Free(ys,cap,44n)) ->
  {resume(m,limit,Lo.steps(n,q,d,text,r,l,c,i,e,o,Lo.state(quiet(xs,ys,cap,mem)))) == shown(xs,ys,Q.trip(n,63n,text,l,c,i,e)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +st = Lo.state(quiet(xs,ys,cap,mem))
      +after = S.sum(64n,i,1n)
      +o1 = Lo.other(q,d,text,r,l,c,i,e,o)
      +o2 = Lo.newline(q,d,text,r,l,c,i,e,o)
      decided(f => resume(m,limit,f),v => shown(xs,ys,v),Lo.ended(i,e),Lo.beyond(text,i),Lo.within(text,i),Lo.breaks(text,i),
        W.Jump{0n,Lo.frame(Lo.program(q,d,text,r),l,c,i,e,o),st},
        Lo.steps(k,q,d,text,r,l,S.sum(64n,c,1n),after,e,o1,st),Lo.steps(k,q,d,text,r,S.sum(64n,l,1n),1n,after,e,o2,st),
        S.Good{S.Pair{S.Word{l},S.Word{c}}},Q.trip(k,63n,text,l,S.sum(64n,c,1n),after,e),Q.trip(k,63n,text,S.sum(64n,l,1n),1n,after,e),
        {==},opposite(Nat.cmp(i,S.count(text))),
        Li.numbers(l,c,Lo.frame(Lo.program(q,d,text,r),l,c,i,e,o),ptr,xs,ys,cap,mem,m,limit,z,rounds,(bounded(64n,l,low),bounded(64n,c,high)),out,frame,{==},{==},room),
        looped(k,q,d,text,r,l,S.sum(64n,c,1n),after,e,o1,ptr,xs,ys,cap,mem,m,limit,z,rounds,low,summed(64n,c,1n),out,frame,room),
        looped(k,q,d,text,r,S.sum(64n,l,1n),1n,after,e,o2,ptr,xs,ys,cap,mem,m,limit,z,rounds,summed(64n,l,1n),one(63n),out,frame,room))
