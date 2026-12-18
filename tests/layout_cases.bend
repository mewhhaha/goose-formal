import Base
import ./ClassInvariant.bend as H
import ./SizeGraph.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as T
import ./Requires.bend as C
import ./Signed.bend as Z

def check(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  G.eval(C.entry(),T.inputs(xs,ys,i),S.Exact{})

def field(flags: Nat,next: Nat,child: Nat) -> List<&2,Nat>:
  [0n,flags,0n,0n,0n,0n,next,0n,0n,0n,child]

def chain(+next: Nat,child: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,1n],field(0n,2n,1n),field(0n,next,child)]

def empty() -> S.Value:
  check([],[],0n)

def scalar() -> S.Value:
  check([],[[3n]],0n)

def missing_declaration() -> S.Value:
  check([],[[8n]],0n)

def field_cycle() -> S.Value:
  check(chain(1n,1n),[[8n],[3n]],0n)

def child_cycle() -> S.Value:
  check(chain(Z.mask(32n),0n),[[8n],[3n]],0n)

def hot() -> List<&2,Nat>:
  [8n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n]

def stale() -> S.Value:
  check(chain(Z.mask(32n),4n),[hot(),[3n]],0n)

def bad_next() -> S.Value:
  check(chain(3n,1n),[[8n],[3n]],0n)

def shared() -> S.Value:
  check(chain(Z.mask(32n),1n),[[8n],[3n]],0n)

def nested() -> S.Value:
  check([[0n,0n,0n,0n,1n],field(0n,Z.mask(32n),1n),[0n,0n,0n,0n,3n],
          field(0n,Z.mask(32n),2n)],[[8n],[9n,0n,0n,2n],[3n]],0n)

def padding() -> S.Value:
  check([field(Z.weight(19n),Z.mask(32n),9n)],[[8n]],0n)

def negative() -> S.Value:
  check([],[],Z.mask(64n))

def width() -> Bool:
  S.layout_key(Z.weight(31n),1n+Z.weight(31n),True{})

# Small ground checks are also practical as kernel conversions.
def outside() -> {empty() == S.bit(False{}) : S.Value}:
  {==}

def direct() -> {scalar() == S.bit(True{}) : S.Value}:
  {==}

def missing() -> {missing_declaration() == S.bit(False{}) : S.Value}:
  {==}

def cycle() -> {field_cycle() == S.bit(False{}) : S.Value}:
  {==}

# A syntactically valid tag can still carry a stale class. The parent
# has the right class in every case below, including a stale child
# hidden by a parent hit. A different tag invalidates that child.
def memo(key: Nat, code: Nat) -> List<&2,Nat>:
  [3n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,key,code]

def consistent() -> Bool:
  H.sound(chain(Z.mask(32n),1n),[hot(),memo(1n,6n)])

def stale_child() -> Bool:
  H.sound(chain(Z.mask(32n),1n),[hot(),memo(1n,5n)])

def wrong_key() -> Bool:
  H.sound(chain(Z.mask(32n),1n),[hot(),memo(0n,5n)])

def cleared() -> Bool:
  H.sound(chain(Z.mask(32n),1n),[hot(),memo(1n,4n)])

def stale_root() -> Bool:
  H.sound(chain(Z.mask(32n),1n),[hot(),[3n]])

def changed_key() -> {H.sound([],[memo(1n,1n)]) == True{} : Bool}:
  {==}

def wrong_class() -> {H.sound([],[memo(0n,1n)]) == False{} : Bool}:
  {==}

def matching_class() -> {H.sound([],[memo(0n,2n)]) == True{} : Bool}:
  {==}
