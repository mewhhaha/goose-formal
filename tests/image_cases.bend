import Base
import ./ImageRule.bend as A
import ./ImageGraph.bend as D
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Signed.bend as Z

def field(flags: Nat,next: Nat,child: Nat) -> List<&2,Nat>:
  [0n,flags,0n,0n,0n,0n,next,0n,0n,0n,child]

def array(mode: Nat,n: Nat,child: Nat) -> List<&2,Nat>:
  [5n,child,n,0n,0n,0n,0n,0n,0n,mode]

def chain(next: Nat,child: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,1n],field(0n,2n,1n),field(0n,next,child)]

def check(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  S.Value & Maybe<&2,Bool>:
  (G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}),A.result(xs,ys,i))

def scalar() -> S.Value & Maybe<&2,Bool>:
  check([],[[3n]],0n)

def empty() -> S.Value & Maybe<&2,Bool>:
  check([],[],0n)

def negative() -> S.Value & Maybe<&2,Bool>:
  check([],[[3n]],Z.mask(64n))

def fixed() -> S.Value & Maybe<&2,Bool>:
  check([],[array(0n,1n,1n),[7n]],0n)

def stale() -> S.Value & Maybe<&2,Bool>:
  check([],[array(0n,2n,1n)],0n)

def variable() -> S.Value & Maybe<&2,Bool>:
  check([],[array(1n,0n,99n)],0n)

def limited() -> S.Value & Maybe<&2,Bool>:
  check([],[array(2n,Z.mask(64n),99n)],0n)

def concrete() -> S.Value & Maybe<&2,Bool>:
  check([],[array(2n,0n,1n),[3n]],0n)

def cycle() -> S.Value & Maybe<&2,Bool>:
  check([],[array(0n,1n,0n)],0n)

def alternating() -> S.Value & Maybe<&2,Bool>:
  check([field(0n,Z.mask(32n),0n)],[array(0n,1n,1n),[8n]],0n)

def shared() -> S.Value & Maybe<&2,Bool>:
  check(chain(Z.mask(32n),1n),[[8n],[3n]],0n)

def nested() -> S.Value & Maybe<&2,Bool>:
  check(chain(Z.mask(32n),2n),[[8n],[3n],array(0n,1n,3n),[7n]],0n)

def skip() -> S.Value & Maybe<&2,Bool>:
  check([field(Z.weight(19n),Z.mask(32n),9n)],[[8n]],0n)

def missing() -> S.Value & Maybe<&2,Bool>:
  check([],[[8n]],0n)

def escaped() -> S.Value & Maybe<&2,Bool>:
  check(chain(3n,1n),[[8n],[3n]],0n)

def repeated() -> S.Value & Maybe<&2,Bool>:
  check(chain(1n,1n),[[8n],[3n]],0n)

def enum() -> S.Value & Maybe<&2,Bool>:
  check([],[[9n,0n,0n,Z.mask(64n),0n,Z.weight(31n)]],0n)

# The sufficient condition checks the tail even if the first field hits.
def early() -> S.Value & Maybe<&2,Bool>:
  check(chain(3n,1n),[[8n],[7n]],0n)

def inside() -> {scalar() == (S.bit(True{}),Some{False{}}) : S.Value & Maybe<&2,Bool>}:
  {==}

def denied() -> {empty() == (S.bit(False{}),None{}) : S.Value & Maybe<&2,Bool>}:
  {==}

def hit() -> {fixed() == (S.bit(True{}),Some{True{}}) : S.Value & Maybe<&2,Bool>}:
  {==}
