import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./PushStep.bend as P
import ./PushGuard.bend as H
import ./PushAgreement.bend as Agreement
import ./PushStart.bend as Start
import ./PushSource.bend as R
import ./PushEdits.bend as E

def node(kind: Nat,first: Nat,next: Nat,left: Nat,sym: Nat) -> List<&2,Nat>:
  [0n,0n,kind,0n,first,0n,next,left,0n,0n,0n,sym]

# The outer statement at 1 points to 3, its expression at 2 points to 0.
# The non-call at 2 has an invalid symbol which must never be dereferenced.
def nodes() -> P.Rows():
  [node(11n,1n,0n,0n,0n),node(37n,0n,3n,2n,0n),
   node(12n,0n,0n,0n,99n),node(20n,0n,0n,0n,0n)]

def abi() -> P.ABI:
  P.Inputs{[64n,1024n,560n,1536n,600n,1792n,640n],[],W.Unknown{}}

# Observe both slots at G.Recur. A stale copy would yield (3,1), and
# the wrong next link would yield (0,2).
def captured() ->
  {G.execute(G.plug(R.visit(nodes()),0n,G.Pair{G.Name{4n},G.Name{5n}}),
    G.Bind{4n,S.word(1n),C.inputs(nodes(),[],[],[],0n,0n)},S.Exact{}) ==
   S.Good{S.Pair{S.Word{3n},S.Word{2n}}} : S.Value}:
  {==}

# Now the candidate is a push. Its first argument is a non-name, so
# the expanded receiver walk returns and its caller takes the same edge.
def rejected() -> P.Rows():
  [node(11n,1n,0n,0n,0n),node(37n,0n,3n,2n,0n),node(20n,4n,0n,0n,0n),
   node(20n,0n,0n,0n,0n),node(12n,0n,0n,0n,99n)]

def symbols() -> P.Rows():
  [[0n,0n,0n,0n,0n,64n,0n,0n,0n,24n]]

def no_name() ->
  {G.execute(G.plug(R.visit(rejected()),0n,G.Pair{G.Name{4n},G.Name{5n}}),
    G.Bind{4n,S.word(1n),C.inputs(rejected(),[],symbols(),[],0n,0n)},S.Exact{}) ==
   S.Good{S.Pair{S.Word{3n},S.Word{2n}}} : S.Value}:
  {==}

def owner() -> W.Slot:
  P.owner(abi(),nodes(),[])

def back(next: Nat) -> P.View:
  P.More{owner(),W.Full32{next},P.state(abi())}

def linked(next: W.Code) -> W.Code:
  A.take(8n,P.body(),next)

def complete() -> {linked(P.advance()) == P.body() : W.Code}:
  {==}

def run(next: W.Code) -> P.View:
  P.view(W.iteration(linked(next),P.regs(owner(),1n,W.BaseLocals{}),P.state(abi()),0n))

def advance() -> {run(P.advance()) == back(3n) : P.View}:
  {==}

def renamed() -> {run(E.rename()) == back(3n) : P.View}:
  {==}

def mistaken() -> {run(E.wrong()) == back(0n) : P.View}:
  {==}

# Moving the header alone is harmless for every row and starting state.
# Once the index changes too, the load behaves as if we had put call in
# the cursor register, even when both accesses happen to return the same link.
def independent(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+st: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(E.rename(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) ==
   P.view(W.iteration(P.advance(),P.regs(P.owner(h,xs,ys),st,ls),P.state(h),m)) : P.View}:
  {==}

def expression(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),st: Nat,+call: Nat,+ls: W.Locals,+m: Nat) ->
  {P.view(W.iteration(E.wrong(),H.locals(P.owner(h,xs,ys),st,call,ls),P.state(h),m)) ==
   P.view(W.iteration(P.advance(),P.regs(P.owner(h,xs,ys),call,ls),P.state(h),m)) : P.View}:
  {==}
