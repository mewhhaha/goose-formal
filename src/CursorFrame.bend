import Base
import ./Summary.bend as Q
import ./Memory.bend as M
import ./Loan.bend as L

# Arbitrary octets in memory order. The frame ends at half_angle.
# Its suffix contains the rest of the cursor and all subsequent memory.
type Wide is Data:
  Octets64{lo: Q.Quartet, hi: Q.Quartet}

type Fixed is Data:
  Surround{source: Wide, end: Wide, tokens: Wide, flags: Q.Quartet}

def low(w: Wide) -> Q.Quartet:
  match w:
    case Octets64{lo,_}: lo

def high(w: Wide) -> Q.Quartet:
  match w:
    case Octets64{_,hi}: hi

def part(f: Fixed, i: Nat) -> Wide:
  match f i:
    case Surround{s,_,_,_} 0n: s
    case Surround{_,e,_,_} 1n: e
    case Surround{_,_,t,_} 2n+_: t

def rest(f: Fixed) -> Q.Quartet:
  match f:
    case Surround{_,_,_,s}: s

def raw(+w: Wide) -> List<&2,Nat>:
  Q.pair(low(w),high(w))

def before(f: Fixed) -> List<&2,Nat>:
  raw(part(f,0n))

def middle(+f: Fixed) -> List<&2,Nat>:
  M.append(raw(part(f,1n)),raw(part(f,2n)))

def flags(f: Fixed) -> List<&2,Nat>:
  Q.word(rest(f))

def prefix(+f: Fixed, w: Wide) -> List<&2,Nat>:
  M.append(before(f),M.append(raw(w),middle(f)))

def image(+f: Fixed, w: Wide, k: Nat, h: Nat) -> List<&2,Nat>:
  M.append(prefix(f,w),k <> M.append(flags(f),[h]))

def clear(off: Nat) -> L.Effect:
  L.Call{off,L.Write{[0n]}}

def write(i: Nat, j: Nat, at: Wide, k: Nat) -> L.Effect:
  L.Then{L.Call{i,L.Write{raw(at)}},L.Call{j,L.Write{[k]}}}

def reset(+f: Fixed, +w: Wide, +k: Nat, +h: Nat) ->
  L.Frame(clear(37n),image(f,w,k,h),image(f,w,k,0n)):
  L.reborrow(L.Write{[0n]},M.append(prefix(f,w),k <> flags(f)),[h],[0n],[],L.store([h],[0n],{==}))

def publish(+f: Fixed, +a: Wide, +b: Wide, +x: Nat, +y: Nat) ->
  L.Frame(write(8n,32n,b,y),image(f,a,x,0n),image(f,b,y,0n)):
  +tail = M.append(flags(f),[0n])
  L.sequence(L.Call{8n,L.Write{raw(b)}},L.Call{32n,L.Write{[y]}},
    image(f,a,x,0n),image(f,b,x,0n),image(f,b,y,0n),
    L.reborrow(L.Write{raw(b)},before(f),raw(a),raw(b),M.append(middle(f),x <> tail),
      L.store(raw(a),raw(b),{==})),
    L.reborrow(L.Write{[y]},prefix(f,b),[x],[y],tail,L.store([x],[y],{==})))

def stores(+i: Nat, +j: Nat, h: Nat, +again: Bool, b: Wide, y: Nat, c: Wide, z: Nat) -> L.Effect:
  L.Then{clear(h),L.Then{write(i,j,b,y),Bool.pick(L.Effect,again,write(i,j,c,z),L.Observe{})}}

def after(+f: Fixed, again: Bool, b: Wide, y: Nat, c: Wide, z: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,again,image(f,c,z,0n),image(f,b,y,0n))

def last(+f: Fixed, +again: Bool, +b: Wide, +y: Nat, +c: Wide, +z: Nat) ->
  L.Frame(Bool.pick(L.Effect,again,write(8n,32n,c,z),L.Observe{}),image(f,b,y,0n),after(f,again,b,y,c,z)):
  match again:
    case True{}: publish(f,b,c,y,z)
    case False{}: L.read(image(f,b,y,0n))

def Updates(+i: Nat, +j: Nat, +h: Nat) -> Type:
  @+f:Fixed -> @+again:Bool -> @+a:Wide -> @+x:Nat -> @+old:Nat ->
  @+b:Wide -> @+y:Nat -> @+c:Wide -> @+z:Nat ->
    L.Frame(stores(i,j,h,again,b,y,c,z),image(f,a,x,old),after(f,again,b,y,c,z))

def checked() -> Updates(8n,32n,37n):
  +f => +again => +a => +x => +old => +b => +y => +c => +z =>
    +first = write(8n,32n,b,y)
    +next = Bool.pick(L.Effect,again,write(8n,32n,c,z),L.Observe{})
    +out = after(f,again,b,y,c,z)
    L.sequence(clear(37n),L.Then{first,next},image(f,a,x,old),image(f,a,x,0n),out,
      reset(f,a,x,old),
      L.sequence(first,next,image(f,a,x,0n),image(f,b,y,0n),out,
        publish(f,a,b,x,y),last(f,again,b,y,c,z)))
