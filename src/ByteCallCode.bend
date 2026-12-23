import Base
import ./ByteClass.bend as D
import ./CodeSplit.bend as A
import ./Semantics.bend as S
import ./SlotKind.bend as K
import ./SelectedFlow.bend as G
import ./Target.bend as T
import ./Wasm.bend as W

# The byte-record query as a call made by another function. The linker
# has replaced its field loop by one block for each permitted visit.
def main() -> W.Code:
  A.body(T.query_body())

def ops() -> W.Code:
  A.body(A.block(54n,main()))

def whole(loop: W.Code) -> W.Code:
  A.swap(0n,T.query_body(),A.swap(54n,main(),W.Block{loop,W.End{}}))

def linked(+depth: Nat,+visits: Nat) ->
  {W.descend(1n+depth,visits,T.query_index(),T.query_body()) == whole(W.unroll(visits,ops())) : W.Code}:
  {==}

# A call from straight code may use the budget of its caller. Inside a
# loop round the machine grants neither rounds nor scratch space.
type Mode is Data:
  Top{limit: Nat}
  Round{}

def exec(code: W.Code,f: W.Flow,m: Nat,mode: Mode) -> W.Flow:
  match mode:
    case Top{n}: W.limited(code,f,m,n)
    case Round{}: W.machine(~W.nested,code,f,m,0n,0n,0n)

def still(f: W.Flow,m: Nat) -> {exec(W.End{},f,m,Round{}) == f : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def ended(f: W.Flow,m: Nat,mode: Mode) -> {exec(W.End{},f,m,mode) == f : W.Flow}:
  match mode:
    case Top{n}: G.end_limit(f,m,W.scratch(),n)
    case Round{}: still(f,m)

def rest() -> W.Code:
  A.after(55n,main())

def last() -> W.Code:
  A.after(1n,T.query_body())

def state(ys: List<&2,List<&2,Nat>>) -> W.State:
  W.Revising{W.Saved{},ys,0n,W.Unknown{}}

def start(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(ys)}

# A caller sees one flag and the current type table. Any other normal
# result is kept apart from both a proper answer and a trap.
def result(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,flag: K.Name,saved: K.Name,image: K.Name) -> S.Value:
  match flag saved image:
    case K.Bit{b} K.Kept{} K.Nothing{}: S.Good{D.keep(xs,ys,b)}
    case _ _ _: S.word(0n)

def answer(xs: List<&2,List<&2,Nat>>,s: W.Stack,st: W.State) -> S.Value:
  match s st:
    case W.Push{t,W.EmptyStack{}} W.Revising{p,ys,0n,u}: result(xs,ys,K.kind(t),K.kind(p),K.kind(u))
    case _ _: S.word(0n)

def observe(+xs: List<&2,List<&2,Nat>>,f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),observe(xs,x),observe(xs,y))
    case W.Run{ls,s,st}: answer(xs,s,st)
    case W.Trap{}: S.Fault{}
    case _: S.word(0n)

def finish(+xs: List<&2,List<&2,Nat>>,u: W.Flow,+m: Nat,+mode: Mode) -> S.Value:
  sent = exec(rest(),W.leave(W.leave(u)),m,mode)
  observe(xs,exec(last(),W.leave(sent),m,mode))

# One visit of the original body, entered with the receiver, the key
# and the field cursor in locals 0, 1 and 6.
def run(n: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat,+mode: Mode) -> S.Value:
  finish(xs,exec(W.unroll(n,ops()),start(ls,ys),m,mode),m,mode)
