import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalName.bend as N
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The room is exactly what the call can need: 105 fixed bytes, three
# prefixes and five numbers of at most 64 bytes each.
def slide(a: Nat,+k: Nat,+b: Nat) -> {Nat.add(a,Nat.add(k,b)) == Nat.add(k,Nat.add(a,b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +c:
      %Equal.sym(Nat,Nat.add(k,1n+Nat.add(c,b)),1n+Nat.add(k,Nat.add(c,b)),Bounds.right_succ(k,Nat.add(c,b))) :
        {1n+Nat.add(c,Nat.add(k,b)) == _ : Nat}
      %slide(c,k,b) : {1n+Nat.add(c,Nat.add(k,b)) == 1n+_ : Nat}
      {==}

def joined(a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(a,Nat.add(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +x:
      %joined(x,b,c) : {1n+Nat.add(Nat.add(x,b),c) == 1n+_ : Nat}
      {==}

def fits(n: Nat,+a: Nat,+r: Nat,ok: {Nat.is_le(a,r) == True{} : Bool}) -> {Nat.is_le(Nat.add(n,a),Nat.add(n,r)) == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n+k: fits(k,a,r,ok)

def least(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def first(n: Nat,+k: Nat,+r: Nat) -> {Nat.is_le(n,Nat.add(k,Nat.add(n,r))) == True{} : Bool}:
  match n:
    case 0n: least(Nat.add(k,r))
    case 1n+ +c:
      %Equal.sym(Nat,Nat.add(k,1n+Nat.add(c,r)),1n+Nat.add(k,Nat.add(c,r)),Bounds.right_succ(k,Nat.add(c,r))) :
        {Nat.is_le(1n+c,_) == True{} : Bool}
      first(c,k,r)

# The free bytes before each part.
def f5(+n: Nat) -> Nat: 10n+Nat.add(n,71n)
def f4(+n: Nat) -> Nat: Nat.add(71n,f5(n))
def f3(+n: Nat) -> Nat: 14n+Nat.add(n,Nat.add(64n,f4(n)))
def f2(+n: Nat) -> Nat: Nat.add(131n,f3(n))
def f1(+n: Nat) -> Nat: Nat.add(n,Nat.add(64n,f2(n)))
def room(+n: Nat) -> Nat: 425n+Nat.add(Nat.add(n,n),n)

# Every space test of the call, in order. a1 to a6 are the free bytes
# before each run of literals.
def tests(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat,+a5: Nat,+a6: Nat) -> List<&2,Bool>:
  Nat.is_le(n,Nat.add(15n,a1)) <> Nat.is_le(n,a1) <> Nat.is_le(n,Nat.add(15n,a1)) <> Nat.is_le(n,a1) <> Nat.is_le(n,a1) <> Nat.is_eq(n,n) <> Nat.is_le(n,a1) <> N.called(Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),a1)) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(3n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(3n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(131n,a2) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(1n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(1n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(11n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(11n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_le(n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_eq(n,n) <> Nat.is_le(14n+n,a3) <> N.called(Nat.is_eq(n,n),Nat.is_le(14n+Nat.add(n,64n),a3)) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(3n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(3n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(71n,a4) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(8n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(8n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_le(n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_eq(n,n) <> Nat.is_le(10n+n,a5) <> N.called(Nat.is_eq(n,n),Nat.is_le(10n+Nat.add(n,64n),a5)) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nil{}

def after5(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat,+a5: Nat) -> List<&2,Bool>:
  tests(n,a1,a2,a3,a4,a5,Nat.sub(a5,10n+Nat.add(n,64n)))
def after3(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat) -> List<&2,Bool>:
  after5(n,a1,a2,a3,a4,Nat.sub(a4,71n))
def after2(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat) -> List<&2,Bool>:
  after3(n,a1,a2,a3,Nat.sub(a3,14n+Nat.add(n,64n)))
def after1(+n: Nat,+a1: Nat,+a2: Nat) -> List<&2,Bool>:
  after2(n,a1,a2,Nat.sub(a2,131n))
def after0(+n: Nat,+a1: Nat) -> List<&2,Bool>:
  after1(n,a1,Nat.sub(a1,Nat.add(n,64n)))

# What is left once the common length is taken away.
def taken(n: Nat,+a: Nat,+b: Nat,+r: Nat,ok: {Nat.sub(b,a) == r : Nat}) -> {Nat.sub(Nat.add(n,b),Nat.add(n,a)) == r : Nat}:
  match n:
    case 0n: ok
    case 1n+ +k: taken(k,a,b,r,ok)

def enough(+n: Nat) -> {f1(n) == room(n) : Nat}:
  %Equal.sym(Nat,Nat.add(n,71n),71n+n,Bounds.swap(n,71n)) :
    {Nat.add(n,Nat.add(209n,Nat.add(n,Nat.add(145n,_)))) == room(n) : Nat}
  %Equal.sym(Nat,Nat.add(n,Nat.add(216n,n)),Nat.add(216n,Nat.add(n,n)),slide(n,216n,n)) :
    {Nat.add(n,Nat.add(209n,_)) == room(n) : Nat}
  %Equal.sym(Nat,Nat.add(n,Nat.add(425n,Nat.add(n,n))),Nat.add(425n,Nat.add(n,Nat.add(n,n))),slide(n,425n,Nat.add(n,n))) :
    {_ == room(n) : Nat}
  %joined(n,n,n) : {Nat.add(425n,_) == room(n) : Nat}
  {==}

def known(+e: Bool,+b0: Bool,+b1: Bool,+b2: Bool,+c0: Bool,+c1: Bool,+c2: Bool,+c3: Bool,+d0: Bool,+d1: Bool,+d2: Bool,+d3: Bool) -> List<&2,Bool>:
  b0 <> b1 <> b0 <> b1 <> b1 <> e <> b1 <> N.called(e,b2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> c3 <> True{} <> c3 <> c3 <> c3 <> c0 <> c1 <> c0 <> c1 <> c1 <> e <> c1 <> N.called(e,c2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> d3 <> True{} <> d3 <> d3 <> d3 <> d0 <> d1 <> d0 <> d1 <> d1 <> e <> d1 <> N.called(e,d2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> Nil{}

def Yes(b: Bool) -> Type: {b == True{} : Bool}

def settled(+end: W.Ended,+e: Bool,+b0: Bool,+b1: Bool,+b2: Bool,+c0: Bool,+c1: Bool,+c2: Bool,+c3: Bool,+d0: Bool,+d1: Bool,+d2: Bool,+d3: Bool,
            he: {True{} == e : Bool},hb0: Yes(b0),hb1: Yes(b1),hb2: Yes(b2),hc0: Yes(c0),hc1: Yes(c1),hc2: Yes(c2),hc3: Yes(c3),
            hd0: Yes(d0),hd1: Yes(d1),hd2: Yes(d2),hd3: Yes(d3)) ->
  {F.guarded(known(e,b0,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}:
  %he : {F.guarded(known(_,b0,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b0,True{},hb0) : {F.guarded(known(True{},_,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b1,True{},hb1) : {F.guarded(known(True{},True{},_,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b2,True{},hb2) : {F.guarded(known(True{},True{},True{},_,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c0,True{},hc0) : {F.guarded(known(True{},True{},True{},True{},_,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c1,True{},hc1) : {F.guarded(known(True{},True{},True{},True{},True{},_,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c2,True{},hc2) : {F.guarded(known(True{},True{},True{},True{},True{},True{},_,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c3,True{},hc3) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},_,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d0,True{},hd0) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},_,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d1,True{},hd1) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},_,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d2,True{},hd2) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},_,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d3,True{},hd3) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},_),end) == end : W.Ended}
  {==}

def fitting(+n: Nat,+end: W.Ended) ->
  {F.guarded(tests(n,f1(n),f2(n),f3(n),f4(n),f5(n),7n),end) == end : W.Ended}:
  +r1 = Nat.add(64n,f2(n))
  +r3 = Nat.add(64n,f4(n))
  settled(end,Nat.is_eq(n,n),Nat.is_le(n,Nat.add(15n,f1(n))),Nat.is_le(n,f1(n)),Nat.is_le(Nat.add(n,64n),f1(n)),
    Nat.is_le(n,f3(n)),Nat.is_le(n,Nat.add(n,r3)),Nat.is_le(Nat.add(n,64n),Nat.add(n,r3)),Nat.is_le(0n,Nat.add(n,r3)),
    Nat.is_le(n,f5(n)),Nat.is_le(n,Nat.add(n,71n)),Nat.is_le(Nat.add(n,64n),Nat.add(n,71n)),Nat.is_le(0n,Nat.add(n,71n)),
    Parts.valid(n),first(n,15n,r1),first(n,0n,r1),fits(n,64n,r1,{==}),
    first(n,14n,r3),first(n,0n,r3),fits(n,64n,r3,{==}),least(Nat.add(n,r3)),
    first(n,10n,71n),first(n,0n,71n),fits(n,64n,71n,{==}),least(Nat.add(n,71n)))

def cleared(+n: Nat,+end: W.Ended) -> {F.guarded(after0(n,room(n)),end) == end : W.Ended}:
  %enough(n) : {F.guarded(after0(n,_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(f1(n),Nat.add(n,64n)),f2(n),taken(n,64n,Nat.add(64n,f2(n)),f2(n),{==})) :
    {F.guarded(after1(n,f1(n),_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(Nat.add(n,Nat.add(64n,f4(n))),Nat.add(n,64n)),f4(n),taken(n,64n,Nat.add(64n,f4(n)),f4(n),{==})) :
    {F.guarded(after3(n,f1(n),f2(n),f3(n),_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(Nat.add(n,71n),Nat.add(n,64n)),7n,taken(n,64n,71n,7n,{==})) :
    {F.guarded(tests(n,f1(n),f2(n),f3(n),f4(n),f5(n),_),end) == end : W.Ended}
  fitting(n,end)
