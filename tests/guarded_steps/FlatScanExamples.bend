import Base
import ./FlatScanCalls.bend as C
import ./FlatScanFinish.bend as E
import ./FlatScanPath.bend as P
import ./FlatScanRounds.bend as L
import ./FlatScanRule.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeLive.bend as V
import ./SizeReturn.bend as R
import ./TailRule.bend as T
import ./Target.bend as Q
import ./Wasm.bend as W

# One declaration with three fields. The reference to type 3 sets
# relative. The scalar must leave it set. The invalid final field
# breaks with ok cleared and the cursor already advanced to zero.
def nodes() -> T.Rows():
  [[0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n],
   [0n,0n,0n,0n,0n,0n,2n,0n,0n,0n,1n],
   [0n,0n,0n,0n,0n,0n,3n,0n,0n,0n,2n],
   [0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]]

def types(root: Nat,child: Nat) -> T.Rows():
  [[8n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,root,0n,0n],
   [7n,3n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n],
   [3n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n,0n,1n,0n],
   [5n,2n,0n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,3n,child,0n,0n]]

def mode() -> T.Mode:
  T.Plain{S.Exact{}}

def header(ys: T.Rows()) -> R.ABI:
  # Disjoint record, four 64-byte nodes, four 180-byte types and two headers.
  R.Header{64n,512n,768n,800n,1536n,ys}

# Exercise the real linked image body on an array miss that writes bit 3.
# The three unreachable bodies trap if a short circuit is lost.
def trap() -> W.Code:
  W.Step{W.Unreachable{},W.End{}}

def short() -> C.Code:
  C.Bodies{Q.cc_image_type_body(),trap(),trap(),trap()}

def early() -> L.Ready(5n,short(),mode(),header(types(2n,0n)),nodes(),0n,types(2n,0n),1n,False{}):
  ({==},+ls => {==},({==},+ls => Unit{},({==},+ls => Unit{},Unit{})))

# The four-call execution premises can also all hold for one trace.
# Here the selected bodies return false, true, width zero and size one.
def full() -> C.Code:
  C.Bodies{W.Step{W.False32{},W.End{}},W.Step{W.True32{},W.End{}},
    W.Step{W.Const64{0n},W.End{}},W.Step{W.Const64{1n},W.End{}}}

def through(+ys: T.Rows(),+ls: W.Locals) ->
  C.Requires(full(),header(ys),nodes(),ys,1n,ls,0n,G.Frame{ys,ys,ys,1n,ys}):
  ({==},{==},{==},{==},{==})

# On a memo hit even a malformed node table is unobserved.
def hit() ->
  {G.run(mode(),[],types(130n,8n),0n) == X.Flagged{True{},types(130n,8n)} : X.Reply}:
  {==}

def stop() ->
  {G.run(mode(),nodes(),types(2n,0n),0n) == X.Flagged{False{},types(66n,8n)} : X.Reply}:
  {==}

def exhausted() ->
  {G.walk(2n,mode(),nodes(),types(2n,0n),1n,False{}) == G.Fault{} : G.Action}:
  {==}

# Capture the actual local handed to the memo setter after the early break.
def rejected() ->
  {E.finish(W.rounds(5n,C.ops(short()),W.Jump{0n,
    P.regs(P.owner(header(types(2n,0n)),nodes()),0n,1n,False{},W.BaseLocals{}),R.state(types(2n,0n))},0n),0n) ==
   V.LiveSize{P.owner(header(types(2n,0n)),nodes()),W.Long{0n},W.Flag{False{}},R.state(types(2n,8n))} : V.View}:
  +ys = types(2n,0n)
  +h = header(ys)
  +xs = nodes()
  +ls = P.regs(P.owner(h,xs),0n,1n,False{},W.BaseLocals{})
  E.derived(5n,short(),mode(),h,xs,0n,0n,ys,1n,False{},ls,0n,True{},False{},types(2n,8n),
    ({==},{==},{==},{==},{==},{==}),early(),{==})
