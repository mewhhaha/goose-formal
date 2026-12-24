import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./LiteralTree.bend as L

# Whether control never leaves a node at its end. A return, a break, a
# continue and a node marked as diverging answer yes, except a function.
# A block asks its last statement, unless a jump can leave it early. An if
# asks both branches, and a call asks for one of two builtins.
def marked(+r: List<&2,Nat>) -> Bool:
  +kind = L.link(r,2n)
  Bool.or(Bool.or(Bool.or(Bool.and(Bool.and(Nat.is_ne(B.single(36n,S.cell(r,1n)),0n),Nat.is_ne(kind,3n)),Nat.is_ne(kind,43n)),
    Nat.is_eq(kind,33n)),Nat.is_eq(kind,34n)),Nat.is_eq(kind,35n))

def plain(+r: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(L.link(r,2n),11n),Nat.is_eq(B.single(25n,S.cell(r,1n)),0n))

def present(+r: List<&2,Nat>,+field: Nat) -> Bool:
  Bool.not(L.negative(L.link(r,field)))

def builtin(+s: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_ne(B.masked(64n,S.cell(s,5n),64n),0n),Bool.or(Nat.is_eq(S.cell(s,9n),4n),Nat.is_eq(S.cell(s,9n),5n)))

# The answer at a row, given the answers at the rows it links to.
def answer(+ys: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,last: Bool,right: Bool,third: Bool) -> Bool:
  +kind = L.link(r,2n)
  Bool.pick(Bool,marked(r),True{},
  Bool.pick(Bool,Bool.and(plain(r),present(r,5n)),last,
  Bool.pick(Bool,Nat.is_eq(kind,27n),Bool.and(Bool.and(present(r,9n),right),third),
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,20n),present(r,11n)),builtin(S.row_at(ys,L.link(r,11n))),False{}))))

def bottom(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +k:
      +r = S.row_at(xs,i)
      Bool.pick(Bool,L.negative(i),False{},answer(ys,r,bottom(k,xs,ys,L.link(r,5n)),
        bottom(k,xs,ys,L.link(r,8n)),bottom(k,xs,ys,L.link(r,9n))))

# The same query over the source values of one call. The row is a
# parameter, as are the answers of the calls.
def flag(p: S.Policy,n: S.Value,bit: Nat) -> S.Value:
  S.binary(S.BitAnd{64n},p,S.member(n,1n),S.power(bit))

def differs(p: S.Policy,x: S.Value,n: Nat) -> S.Value:
  S.binary(S.Ne{},p,x,S.word(n))

def linked(p: S.Policy,n: S.Value,field: Nat) -> S.Value:
  S.binary(S.SignedGe32{},p,S.member(n,field),S.word(0n))

def stops(+p: S.Policy,+n: S.Value) -> S.Value:
  +kind = L.child(n,2n)
  L.either(p,L.either(p,L.either(p,L.both(p,L.both(p,differs(p,flag(p,n,36n),0n),differs(p,kind,3n)),differs(p,kind,43n)),
    L.equals(p,kind,33n)),L.equals(p,kind,34n)),L.equals(p,kind,35n))

def called(+p: S.Policy,+s: S.Value) -> S.Value:
  +index = S.member(s,9n)
  L.both(p,differs(p,S.binary(S.BitAnd{64n},p,S.member(s,5n),S.word(64n)),0n),
    L.either(p,L.equals(p,index,4n),L.equals(p,index,5n)))

def kinds(+p: S.Policy,+n: S.Value,+s: S.Value,last: S.Value,right: S.Value,third: S.Value) -> S.Value:
  +kind = L.child(n,2n)
  S.choose(stops(p,n),S.bit(True{}),
  S.choose(L.both(p,L.both(p,L.equals(p,kind,11n),L.equals(p,flag(p,n,25n),0n)),linked(p,n,5n)),last,
  S.choose(L.equals(p,kind,27n),L.both(p,L.both(p,linked(p,n,9n),right),third),
  S.choose(L.both(p,L.equals(p,kind,20n),linked(p,n,11n)),S.seq(s,called(p,s)),S.bit(False{})))))

def turn(+p: S.Policy,+r: S.Value,+i: S.Value,last: S.Value,right: S.Value,third: S.Value) -> S.Value:
  +v = L.row(r,4n,i)
  S.seq(r,S.seq(i,S.choose(S.binary(S.SignedLt{},p,i,S.word(0n)),S.bit(False{}),
    S.seq(v,kinds(p,v,L.row(r,11n,L.child(v,11n)),last,right,third)))))

def walk(n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  match n:
    case 0n: S.seq(r,S.seq(i,S.Fault{}))
    case 1n+ +k:
      +v = L.row(r,4n,i)
      turn(p,r,i,walk(k,p,r,L.child(v,5n)),walk(k,p,r,L.child(v,8n)),walk(k,p,r,L.child(v,9n)))

# The part of a call that depends on its row.
def rest(+k: Nat,+p: S.Policy,+r: S.Value,+v: S.Value) -> S.Value:
  S.seq(v,kinds(p,v,L.row(r,11n,L.child(v,11n)),walk(k,p,r,L.child(v,5n)),walk(k,p,r,L.child(v,8n)),walk(k,p,r,L.child(v,9n))))
