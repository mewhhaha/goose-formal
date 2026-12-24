import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

# One flag of the serialized alternative.
def bit(+flags: Nat, +mask: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},S.word(flags),S.word(mask)),S.word(0n))

def cut(+x: Nat) -> S.Value:
  S.word(B.low(32n,x))

# Every field of the returned record in declaration order. The literal in
# the source does not name next, so it keeps its default of -1.
def built(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat) -> S.Value:
  S.put(0n,cut(root),S.put(1n,cut(from),S.put(2n,S.word(target),S.put(3n,S.word(bound),
  S.put(4n,S.literal32([127n,127n,127n,127n,15n]),S.put(5n,S.word(component),
  S.put(6n,bit(flags,1n),S.put(7n,bit(flags,2n),S.put(8n,bit(flags,4n),S.blank())))))))))

def Allowed(+bound: Nat, +flags: Nat, +root: Nat, +from: Nat, +target: Nat, +component: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(bound,flags,root,from,target,component),S.Exact{}) == S.bit(True{}) : S.Value}

law alternative:
  for +bound: Nat
  for +flags: Nat
  for +root: Nat
  for +from: Nat
  for +target: Nat
  for +component: Nat
  for allowed: Allowed(bound,flags,root,from,target,component)
  {M.run(bound,flags,root,from,target,component) == built(bound,flags,root,from,target,component) : S.Value}
