import Base
import ./Hoists.bend as H

# Two reasons why a store cannot reach a cached descriptor. The first
# uses positions and the second uses the kind of data in each cell.

def Le(a: Nat, b: Nat) -> Type:
  match a b:
    case 0n _: Unit
    case 1n+_ 0n: Empty
    case 1n+x 1n+y: Le(x,y)

def same(a: Nat) -> Le(a,a):
  match a:
    case 0n: Unit{}
    case 1n+x: same(x)

def grow(a: Nat, b: Nat, le: Le(a,b)) -> Le(a,1n+b):
  match a b:
    case 0n _: Unit{}
    case 1n+_ 0n: match le:
    case 1n+x 1n+y: grow(x,y,le)

def trans(a: Nat, b: Nat, c: Nat, ab: Le(a,b), bc: Le(b,c)) -> Le(a,c):
  match a b c:
    case 0n _ _: Unit{}
    case 1n+_ 0n _: match ab:
    case 1n+_ 1n+_ 0n: match bc:
    case 1n+x 1n+y 1n+z: trans(x,y,z,ab,bc)

# A bound is a proof, not data, so each second use needs its own copy.
def both(a: Nat, b: Nat, le: Le(a,b)) -> Le(a,b) & Le(a,b):
  match a b:
    case 0n _: (Unit{},Unit{})
    case 1n+_ 0n: match le:
    case 1n+x 1n+y: both(x,y,le)

def split(i: Nat, j: Nat, no: H.Apart(i,j)) -> H.Apart(i,j) & H.Apart(i,j):
  match i j:
    case 0n 0n: match no:
    case 0n 1n+_: (Unit{},Unit{})
    case 1n+_ 0n: (Unit{},Unit{})
    case 1n+a 1n+b: split(a,b,no)

def each(-A: Type, -B: Type, -C: Type, pair: A & A, f: A -> B, g: A -> C) -> B & C:
  match pair:
    case (a,b): (f(a),g(b))

def less(i: Nat, j: Nat, lt: Le(1n+i,j)) -> H.Apart(i,j):
  match i j:
    case 0n 0n: match lt:
    case 0n 1n+_: Unit{}
    case 1n+_ 0n: match lt:
    case 1n+a 1n+b: less(a,b,lt)

def more(i: Nat, j: Nat, lt: Le(1n+j,i)) -> H.Apart(i,j):
  match i j:
    case 0n 0n: match lt:
    case 0n 1n+_: Unit{}
    case 1n+_ 0n: Unit{}
    case 1n+a 1n+b: more(a,b,lt)

# The position after `width` cells starting at `at`.
def end(width: Nat, at: Nat) -> Nat:
  match width:
    case 0n: at
    case 1n+n: end(n,1n+at)

def reach(width: Nat, +at: Nat) -> Le(at,end(width,at)):
  match width:
    case 0n: same(at)
    case 1n+ +n: trans(at,1n+at,end(n,1n+at),grow(at,at,same(at)),reach(n,1n+at))

def inside(i: Nat, w: Nat, +at: Nat, lt: Le(1n+i,w)) -> Le(1n+end(i,at),end(w,at)):
  match i w:
    case _ 0n: match lt:
    case 0n 1n+n: reach(n,1n+at)
    case 1n+j 1n+n: inside(j,n,1n+at,lt)

def before(width: Nat, +i: Nat, +at: Nat, lt: Le(1n+i,at)) -> H.Miss(width,i,at):
  match width:
    case 0n: Unit{}
    case 1n+ +n:
      each(Le(1n+i,at),H.Apart(i,at),H.Miss(n,i,1n+at),both(1n+i,at,lt),
        a => less(i,at,a),b => before(n,i,1n+at,grow(1n+i,at,b)))

def after(width: Nat, +i: Nat, +at: Nat, le: Le(end(width,at),i)) -> H.Miss(width,i,at):
  match width:
    case 0n: Unit{}
    case 1n+ +n:
      each(Le(end(n,1n+at),i),H.Apart(i,at),H.Miss(n,i,1n+at),both(end(n,1n+at),i,le),
        a => more(i,at,trans(1n+at,end(n,1n+at),i,reach(n,1n+at),a)),b => after(n,i,1n+at,b))

# Storage laid out one slot after another from any base. The slots can
# be the locals of a frame, the fields of a record, or older storage
# followed by the frame of the current call.
def size(slots: List<&2,Nat>, k: Nat) -> Nat:
  match slots k:
    case Nil{} _: 0n
    case w <> _ 0n: w
    case _ <> rest 1n+j: size(rest,j)

def start(slots: List<&2,Nat>, k: Nat, base: Nat) -> Nat:
  match slots k:
    case Nil{} _: base
    case _ <> _ 0n: base
    case w <> rest 1n+j: start(rest,j,end(w,base))

def floor(slots: List<&2,Nat>, k: Nat, +base: Nat) -> Le(base,start(slots,k,base)):
  match slots k:
    case Nil{} _: same(base)
    case _ <> _ 0n: same(base)
    case +w <> +rest 1n+ +j:
      trans(base,end(w,base),start(rest,j,end(w,base)),reach(w,base),floor(rest,j,end(w,base)))

# Cell i of slot j misses every cell of a different slot k.
def slots(xs: List<&2,Nat>, j: Nat, k: Nat, +i: Nat, +base: Nat,
          distinct: H.Apart(j,k), within: Le(1n+i,size(xs,j))) ->
  H.Miss(size(xs,k),end(i,start(xs,j,base)),start(xs,k,base)):
  match xs j k:
    case Nil{} _ _: match within:
    case _ <> _ 0n 0n: match distinct:
    case +w <> +rest 0n 1n+ +l:
      before(size(rest,l),end(i,base),start(rest,l,end(w,base)),
        trans(1n+end(i,base),end(w,base),start(rest,l,end(w,base)),
          inside(i,w,base,within),floor(rest,l,end(w,base))))
    case +w <> +rest 1n+ +l 0n:
      after(w,end(i,start(rest,l,end(w,base))),base,
        trans(end(w,base),start(rest,l,end(w,base)),end(i,start(rest,l,end(w,base))),
          floor(rest,l,end(w,base)),reach(i,start(rest,l,end(w,base)))))
    case w <> rest 1n+l 1n+m: slots(rest,l,m,i,end(w,base),distinct,within)

# A descriptor may be one field deep inside a slot.
def prefix(w: Nat, total: Nat, +i: Nat, +at: Nat, fits: Le(w,total), no: H.Miss(total,i,at)) -> H.Miss(w,i,at):
  match w total:
    case 0n _: Unit{}
    case 1n+_ 0n: match fits:
    case 1n+n 1n+t:
      (first,rest) = no
      (first,prefix(n,t,i,1n+at,fits,rest))

def part(skip: Nat, +w: Nat, total: Nat, +i: Nat, +at: Nat, fits: Le(Nat.add(skip,w),total),
         no: H.Miss(total,i,at)) -> H.Miss(w,i,end(skip,at)):
  match skip total:
    case 0n +t: prefix(w,t,i,at,fits,no)
    case 1n+_ 0n: match fits:
    case 1n+n 1n+t:
      (_,rest) = no
      part(n,w,t,i,1n+at,fits,rest)

# Cell i of slot j misses a descriptor of width w inside slot k. For a
# reference received from the caller, slot 0 is all of the older storage.
def nested(+xs: List<&2,Nat>, +j: Nat, +k: Nat, +i: Nat, +skip: Nat, +w: Nat, +base: Nat,
           distinct: H.Apart(j,k), within: Le(1n+i,size(xs,j)), fits: Le(Nat.add(skip,w),size(xs,k))) ->
  H.Miss(w,end(i,start(xs,j,base)),end(skip,start(xs,k,base))):
  part(skip,w,size(xs,k),end(i,start(xs,j,base)),start(xs,k,base),fits,slots(xs,j,k,i,base,distinct,within))

# Each live cell holds one kind of data. The kinds distinguish plain
# element data, spare capacity, and descriptors of each type.
def Holds(width: Nat, +at: Nat, +kinds: List<&2,Nat>, +t: Nat) -> Type:
  match width:
    case 0n: Unit
    case 1n+n: {t == H.read(at,kinds) : Nat} & Holds(n,1n+at,kinds,t)

def never(a: Nat, no: H.Apart(a,a)) -> Empty:
  match a:
    case 0n: no
    case 1n+x: never(x,no)

def apart(i: Nat, j: Nat, kinds: List<&2,Nat>, no: H.Apart(H.read(i,kinds),H.read(j,kinds))) -> H.Apart(i,j):
  match i j kinds:
    case 0n 0n Nil{}: match no:
    case 0n 0n x <> _: never(x,no)
    case 0n 1n+_ _: Unit{}
    case 1n+_ 0n _: Unit{}
    case 1n+_ 1n+_ Nil{}: match no:
    case 1n+a 1n+b _ <> xs: apart(a,b,xs,no)

def kinds(width: Nat, +i: Nat, +at: Nat, +map: List<&2,Nat>, +t: Nat,
          no: H.Apart(H.read(i,map),t), typed: Holds(width,at,map,t)) -> H.Miss(width,i,at):
  match width:
    case 0n: Unit{}
    case 1n+ +n:
      (first,rest) = typed
      each(H.Apart(H.read(i,map),t),H.Apart(i,at),H.Miss(n,i,1n+at),split(H.read(i,map),t,no),
        a => apart(i,at,map,%first : H.Apart(H.read(i,map),_) a),b => kinds(n,i,1n+at,map,t,b,rest))
