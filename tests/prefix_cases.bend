import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as W
import ./Model.bend as M
import ./PrefixRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

# Two records of a compiler table. The outer record 0 holds an integer and
# then record 1, whose growing array 3 is followed by a code element 4.
def field(next: Nat,to: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,next,0n,0n,0n,to]

def padding(next: Nat,to: Nat) -> List<&2,Nat>:
  [0n,B.shift(19n,1n),0n,0n,0n,0n,next,0n,0n,0n,to]

def end() -> Nat:
  Z.mask(32n)

def record(first: Nat) -> List<&2,Nat>:
  [0n,0n,0n,0n,first]

def root(first: Nat) -> List<&2,Nat>:
  [0n,B.shift(43n,1n),5n,0n,first]

def memo(row: List<&2,Nat>,key: Nat,bits: Nat) -> List<&2,Nat>:
  S.set_cell(S.set_cell(row,24n,key),25n,bits)

def types(bits: Nat) -> List<&2,List<&2,Nat>>:
  [memo([8n,0n,0n,0n],0n,bits),[8n,0n,0n,1n],[3n],[5n,2n,0n,0n,0n,0n,0n,0n,0n,3n],[3n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n]]

def nodes(inner: List<&2,Nat>,link: List<&2,Nat>,last: Nat) -> List<&2,List<&2,Nat>>:
  [record(2n),inner,field(3n,2n),link,field(5n,3n),field(end(),last)]

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> S.Value:
  G.eval(Q.entry(),C.inputs(xs,ys,0n),S.Exact{})

def written(r: X.Reply) -> List<&2,Nat>:
  match r:
    case X.Failed{}: []
    case X.Flagged{_,+ys}: [W.bits(ys,0n),W.bits(ys,1n),W.bits(ys,2n),W.bits(ys,3n),W.bits(ys,4n)]

def memos(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  written(R.run(R.plan(xs,ys),S.Exact{},xs,ys,D.At{0n}))

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> S.Value:
  M.run(xs,ys,0n)

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> S.Value:
  G.eval(C.tree(),C.inputs(xs,ys,0n),S.Exact{})

def nested_allowed() -> S.Value: allowed(nodes(record(4n),field(end(),1n),4n),types(0n))
def nested_model() -> S.Value: model(nodes(record(4n),field(end(),1n),4n),types(0n))
def nested_source() -> S.Value: source(nodes(record(4n),field(end(),1n),4n),types(0n))
def nested_memos() -> List<&2,Nat>: memos(nodes(record(4n),field(end(),1n),4n),types(0n))

def rooted_allowed() -> S.Value: allowed(nodes(root(4n),field(end(),1n),4n),types(0n))
def rooted_model() -> S.Value: model(nodes(root(4n),field(end(),1n),4n),types(0n))
def rooted_source() -> S.Value: source(nodes(root(4n),field(end(),1n),4n),types(0n))
def rooted_memos() -> List<&2,Nat>: memos(nodes(root(4n),field(end(),1n),4n),types(0n))

def skipped_allowed() -> S.Value: allowed(nodes(record(4n),padding(end(),1n),4n),types(0n))
def skipped_model() -> S.Value: model(nodes(record(4n),padding(end(),1n),4n),types(0n))
def skipped_source() -> S.Value: source(nodes(record(4n),padding(end(),1n),4n),types(0n))
def skipped_memos() -> List<&2,Nat>: memos(nodes(record(4n),padding(end(),1n),4n),types(0n))

def image_allowed() -> S.Value: allowed(nodes(record(5n),field(end(),1n),4n),types(0n))
def image_model() -> S.Value: model(nodes(record(5n),field(end(),1n),4n),types(0n))
def image_source() -> S.Value: source(nodes(record(5n),field(end(),1n),4n),types(0n))
def image_memos() -> List<&2,Nat>: memos(nodes(record(5n),field(end(),1n),4n),types(0n))

def stored_allowed() -> S.Value: allowed(nodes(record(4n),field(end(),1n),4n),types(B.shift(14n,1n)))
def stored_model() -> S.Value: model(nodes(record(4n),field(end(),1n),4n),types(B.shift(14n,1n)))
def stored_source() -> S.Value: source(nodes(record(4n),field(end(),1n),4n),types(B.shift(14n,1n)))
def stored_memos() -> List<&2,Nat>: memos(nodes(record(4n),field(end(),1n),4n),types(B.shift(14n,1n)))

def cycle_allowed() -> S.Value: allowed(nodes(record(4n),field(end(),1n),0n),types(0n))
def cycle_model() -> S.Value: model(nodes(record(4n),field(end(),1n),0n),types(0n))
def cycle_source() -> S.Value: source(nodes(record(4n),field(end(),1n),0n),types(0n))
def cycle_memos() -> List<&2,Nat>: memos(nodes(record(4n),field(end(),1n),0n),types(0n))
