import Base
import ./ByteClass.bend as D
import ./CodeSplit.bend as A
import ./Semantics.bend as S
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
def answer(xs: List<&2,List<&2,Nat>>,s: W.Stack,st: W.State) -> S.Value:
  match s st:
    case W.Push{W.Flag{b},W.EmptyStack{}} W.Revising{W.Saved{},ys,0n,W.Unknown{}}: S.Good{D.keep(xs,ys,b)}
    case _ _: S.word(0n)

def observe(+xs: List<&2,List<&2,Nat>>,f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),observe(xs,x),observe(xs,y))
    case W.Run{ls,s,st}: answer(xs,s,st)
    case W.Trap{}: S.Fault{}
    case _: S.word(0n)

def close(v: S.Value) -> W.Flow:
  match v:
    case S.Good{S.Pair{S.Bit{b},S.Field{4n,xs,S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}}:
      W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},state(ys)}
    case _: W.Trap{}

def finish(+xs: List<&2,List<&2,Nat>>,u: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  sent = W.limited(rest(),W.leave(W.leave(u)),m,limit)
  observe(xs,W.limited(last(),W.leave(sent),m,limit))

# One visit of the original body, entered with the receiver, the key
# and the field cursor in locals 0, 1 and 6.
def run(n: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  finish(xs,W.limited(W.unroll(n,ops()),start(ls,ys),m,limit),m,limit)
