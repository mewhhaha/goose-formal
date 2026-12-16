import Base
import ./Semantics.bend as S
import ./Loan.bend as L
import ./Memory.bend as M

# A word denotes its four bytes, in memory order. Each incoming word
# is the load at that step, even if an earlier write aliases the source.
type Quartet is Data:
  Octets{a: Nat, b: Nat, c: Nat, d: Nat}

def first(x: Quartet) -> Nat:
  match x:
    case Octets{a,b,c,d}: a

def second(x: Quartet) -> Nat:
  match x:
    case Octets{a,b,c,d}: b

def third(x: Quartet) -> Nat:
  match x:
    case Octets{a,b,c,d}: c

def fourth(x: Quartet) -> Nat:
  match x:
    case Octets{a,b,c,d}: d

def word(+f: Quartet) -> List<&2,Nat>:
  [first(f),second(f),third(f),fourth(f)]

def pair(a: Quartet, b: Quartet) -> List<&2,Nat>:
  M.append(word(a),word(b))

def words(a: Quartet, b: Quartet, c: Quartet, d: Quartet) -> List<&2,Nat>:
  M.append(pair(a,b),pair(c,d))

def put(i: Nat, v: Quartet) -> L.Effect:
  L.Call{i,L.Write{word(v)}}

def updates(i: Nat, j: Nat, k: Nat, x: Quartet, y: Quartet, z: Quartet, w: Quartet) -> L.Effect:
  L.Then{put(0n,x),L.Then{put(i,y),L.Then{put(j,z),put(k,w)}}}

def Four(+i: Nat, +j: Nat, +k: Nat) -> Type:
  @+a:Quartet -> @+b:Quartet -> @+c:Quartet -> @+d:Quartet ->
  @+x:Quartet -> @+y:Quartet -> @+z:Quartet -> @+w:Quartet ->
  L.Frame(updates(i,j,k,x,y,z,w),words(a,b,c,d),words(x,y,z,w))

def step(+p: List<&2,Nat>, +a: Quartet, +b: Quartet, +q: List<&2,Nat>) ->
  L.Frame(put(S.count(p),b),L.image(p,word(a),q),L.image(p,word(b),q)):
  L.reborrow(L.Write{word(b)},p,word(a),word(b),q,L.store(word(a),word(b),{==}))

law update:
  Four(4n,8n,12n)

def update():
  +a => +b => +c => +d => +x => +y => +z => +w =>
    +out = words(x,y,z,w)
    +last : L.Effect = L.Then{put(8n,z),put(12n,w)}
    L.sequence(put(0n,x),L.Then{put(4n,y),last},words(a,b,c,d),words(x,b,c,d),out,
      step([],a,x,M.append(word(b),pair(c,d))),
      L.sequence(put(4n,y),last,words(x,b,c,d),words(x,y,c,d),out,step(word(x),b,y,pair(c,d)),
        L.sequence(put(8n,z),put(12n,w),words(x,y,c,d),words(x,y,z,d),out,
          step(pair(x,y),c,z,word(d)),step(M.append(pair(x,y),word(z)),d,w,[]))))
