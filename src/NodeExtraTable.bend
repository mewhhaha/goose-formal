import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Enlarge.bend as E
import ./Groups.bend as D
import ./Links.bend as L
import ./NodeExtras.bend as X
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Refine.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

def found(+b: Bool, +n: Nat, +t: J.Table, +m: Nat, +i: Nat, same: {J.stop(t,i) == b : Bool}) ->
  {X.scan(1n+n,t,m,i) == Bool.pick(Nat,b,i,X.scan(n,t,m,N.tick(m,i))) : Nat}:
  %same : {X.scan(1n+n,t,m,i) == Bool.pick(Nat,_,i,X.scan(n,t,m,N.tick(m,i))) : Nat}
  {==}

# The scan returns the slot that the search relation describes.
def scanned(n: Nat, d: Nat, +t: J.Table, +m: Nat, +i: Nat, +j: Nat, room: Z.Below(d,n), path: J.First(d,t,m,i,j)) ->
  {X.scan(n,t,m,i) == j : Nat}:
  match n d:
    case 0n +e: Empty.absurd({i == j : Nat},B.impossible(e,room))
    case 1n+ +k 0n:
      (inside,hit,last) = path
      %Equal.sym(Nat,X.scan(1n+k,t,m,i),i,found(True{},k,t,m,i,hit)) : {_ == j : Nat}
      last
    case 1n+ +k 1n+ +e:
      (inside,miss,rest) = path
      %Equal.sym(Nat,X.scan(1n+k,t,m,i),X.scan(k,t,m,N.tick(m,i)),found(False{},k,t,m,i,miss)) : {_ == j : Nat}
      scanned(k,e,t,m,N.tick(m,i),j,room,rest)

# Changing a cell keeps the other rows.
def size(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat) -> {S.rows(X.put(xs,i,v)) == S.rows(xs) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n+n:
      +t = t
      %Equal.sym(Nat,S.rows(X.put(t,n,v)),S.rows(t),size(t,n,v)) : {1n+_ == 1n+S.rows(t) : Nat} {==}

def first_cell(row: List<&2,Nat>, +v: Nat) -> {S.cell(S.set_cell(row,0n,v),0n) == v : Nat}:
  match row:
    case Nil{}: {==}
    case h <> t: {==}

def written(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat, inside: Z.Below(i,S.rows(xs))) -> {T.get(X.put(xs,i,v),i) == v : Nat}:
  match xs i:
    case Nil{} +j: Empty.absurd({T.get([],j) == v : Nat},B.impossible(j,inside))
    case h <> t 0n: first_cell(h,v)
    case h <> t 1n+n: written(t,n,v,inside)

def kept(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, +v: Nat, other: {Nat.is_eq(k,i) == False{} : Bool}) ->
  {T.get(X.put(xs,i,v),k) == T.get(xs,k) : Nat}:
  match xs i k:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: Empty.absurd({T.get(X.put(h <> t,0n,v),0n) == T.get(h <> t,0n) : Nat},E.conflict(Equal.sym(Bool,True{},False{},other)))
    case h <> t 0n 1n+l: {==}
    case h <> t 1n+j 0n: {==}
    case h <> t 1n+j 1n+l: kept(t,j,l,v,other)

# Slots in use. A table with fewer than its length has a free slot.
def used(xs: List<&2,List<&2,Nat>>) -> Nat:
  match xs:
    case Nil{}: 0n
    case row <> more: Nat.add(Bool.pick(Nat,Nat.is_eq(S.cell(row,0n),0n),0n,1n),used(more))

def earlier(n: Nat, m: Nat, less: Z.Below(1n+n,m)) -> Z.Below(n,m):
  match n m:
    case _ 0n: less
    case 0n 1n+k: Unit{}
    case 1n+l 1n+k: earlier(l,k,less)

def bumped(b: Bool, +n: Nat, +m: Nat, less: Z.Below(n,m)) -> Z.Below(Nat.add(Bool.pick(Nat,b,0n,1n),n),1n+m):
  match b:
    case True{}: A.weaken(n,m,less)
    case False{}: less

def replaced(a: Bool, b: Bool, +n: Nat, +m: Nat, less: Z.Below(Nat.add(Bool.pick(Nat,a,0n,1n),n),m)) ->
  Z.Below(Nat.add(Bool.pick(Nat,b,0n,1n),n),1n+m):
  match a b:
    case True{} True{}: A.weaken(n,m,less)
    case True{} False{}: less
    case False{} True{}: A.weaken(n,m,earlier(n,m,less))
    case False{} False{}: A.weaken(1n+n,m,less)

def shifted(b: Bool, +n: Nat, +k: Nat, +m: Nat, less: Z.Below(Nat.add(Bool.pick(Nat,b,0n,1n),n),m),
            rest: @+l:Nat -> Z.Below(n,l) -> Z.Below(k,1n+l)) -> Z.Below(Nat.add(Bool.pick(Nat,b,0n,1n),k),1n+m):
  match b:
    case True{}: rest(m,less)
    case False{}:
      match m:
        case 0n: Empty.absurd(Z.Below(1n+k,1n),B.impossible(1n+n,less))
        case 1n+l: rest(l,less)

# One store uses at most one more slot.
def taken(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat, +m: Nat, less: Z.Below(used(xs),m)) -> Z.Below(used(X.put(xs,i,v)),1n+m):
  match xs i:
    case Nil{} _: A.weaken(0n,m,less)
    case +h <> +t 0n: replaced(Nat.is_eq(S.cell(h,0n),0n),Nat.is_eq(S.cell(S.set_cell(h,0n,v),0n),0n),used(t),m,less)
    case +h <> +t 1n+ +n: shifted(Nat.is_eq(S.cell(h,0n),0n),used(t),used(X.put(t,n,v)),m,less,+l => fewer => taken(t,n,v,l,fewer))

def open_slot(b: Bool, +n: Nat, +m: Nat, less: Z.Below(Nat.add(Bool.pick(Nat,b,0n,1n),n),1n+m), +rest: Bool,
              later: Z.Below(n,m) -> {rest == True{} : Bool}) -> {Bool.or(b,rest) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: later(less)

def vacant(xs: List<&2,List<&2,Nat>>, less: Z.Below(used(xs),S.rows(xs))) -> {S.vacancy(xs) == True{} : Bool}:
  match xs:
    case Nil{}: Empty.absurd({False{} == True{} : Bool},less)
    case +row <> +more: open_slot(Nat.is_eq(S.cell(row,0n),0n),used(more),S.rows(more),less,S.vacancy(more),fewer => vacant(more,fewer))

def unused(n: Nat) -> {used(X.zeros(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: unused(k)

# References stay valid when rows are added.
def ordered(x: Nat, y: Nat, z: Nat, a: {Nat.is_le(x,y) == True{} : Bool}, b: {Nat.is_le(y,z) == True{} : Bool}) -> {Nat.is_le(x,z) == True{} : Bool}:
  match x y z:
    case 0n _ 0n: {==}
    case 0n _ 1n+k: {==}
    case 1n+i 0n _: Empty.absurd({Nat.is_le(1n+i,z) == True{} : Bool},E.conflict(a))
    case 1n+i 1n+j 0n: Empty.absurd({Nat.is_le(1n+i,0n) == True{} : Bool},E.conflict(b))
    case 1n+i 1n+j 1n+k: ordered(i,j,k,a,b)

def both(-T: Type, a: Bool, b: Bool, ok: {Bool.and(a,b) == True{} : Bool}, done: {a == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}: done({==},ok)
    case False{}: Empty.absurd(T,E.conflict(ok))

def joined(+a: Bool, +b: Bool, one: {a == True{} : Bool}, two: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},one) : {Bool.and(_,b) == True{} : Bool}
  two

# Take a checked entry apart and put it back with changed facts.
def rework(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, ok: {Bool.and(a,Bool.and(b,c)) == True{} : Bool},
           left: {b == True{} : Bool} -> {d == True{} : Bool}, right: {c == True{} : Bool} -> {e == True{} : Bool}) ->
  {Bool.and(a,Bool.and(d,e)) == True{} : Bool}:
  both({Bool.and(a,Bool.and(d,e)) == True{} : Bool},a,Bool.and(b,c),ok,p => more =>
    both({Bool.and(a,Bool.and(d,e)) == True{} : Bool},b,c,more,q => r => joined(a,Bool.and(d,e),p,joined(d,e,left(q),right(r)))))

def last(+a: Bool, +b: Bool, +c: Bool, ok: {Bool.and(a,Bool.and(b,c)) == True{} : Bool}) -> {c == True{} : Bool}:
  both({c == True{} : Bool},a,Bool.and(b,c),ok,p => more => both({c == True{} : Bool},b,c,more,q => r => r))

def Entry(+x: Nat, +count: Nat) -> Data:
  {Bool.and(Bool.not(Z.high(31n,x)),Nat.is_le(x,count)) == True{} : Bool}

def valid(+a: Bool, +b: Bool, +c: Bool, one: {Bool.and(a,b) == True{} : Bool}, two: {c == True{} : Bool}) -> {Bool.and(a,Bool.and(b,c)) == True{} : Bool}:
  both({Bool.and(a,Bool.and(b,c)) == True{} : Bool},a,b,one,p => q => joined(a,Bool.and(b,c),p,joined(b,c,q,two)))

def later(xs: List<&2,List<&2,Nat>>, +n: Nat, +m: Nat, +more: {Nat.is_le(n,m) == True{} : Bool}, ok: {S.references(xs,n) == True{} : Bool}) ->
  {S.references(xs,m) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +row <> +rest:
      +x = S.cell(row,0n)
      rework(Bool.not(Z.high(31n,x)),Nat.is_le(x,n),S.references(rest,n),Nat.is_le(x,m),S.references(rest,m),ok,
        small => ordered(x,n,m,small,more),after => later(rest,n,m,more,after))

def stored(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat, +n: Nat, +fits: Entry(v,n), ok: {S.references(xs,n) == True{} : Bool}) ->
  {S.references(X.put(xs,i,v),n) == True{} : Bool}:
  match xs i:
    case Nil{} _: {==}
    case +row <> +rest 0n:
      +x = S.cell(row,0n)
      %Equal.sym(Nat,S.cell(S.set_cell(row,0n,v),0n),v,first_cell(row,v)) :
        {Bool.and(Bool.not(Z.high(31n,_)),Bool.and(Nat.is_le(_,n),S.references(rest,n))) == True{} : Bool}
      valid(Bool.not(Z.high(31n,v)),Nat.is_le(v,n),S.references(rest,n),fits,last(Bool.not(Z.high(31n,x)),Nat.is_le(x,n),S.references(rest,n),ok))
    case +row <> +rest 1n+ +k:
      +x = S.cell(row,0n)
      rework(Bool.not(Z.high(31n,x)),Nat.is_le(x,n),S.references(rest,n),Nat.is_le(x,n),S.references(X.put(rest,k,v),n),ok,
        small => small,after => stored(rest,k,v,n,fits,after))

def blank(n: Nat, +count: Nat) -> {S.references(X.zeros(n),count) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k:
      match count:
        case 0n: blank(k,0n)
        case 1n+ +c: blank(k,1n+c)

# A power of two stays one after doubling.
def closer(+e: Nat, +n: Nat, one: Bool, +even: Bool, +half: Bool, +less: Bool, ok: {Bool.or(one,Bool.and(even,half)) == True{} : Bool},
           rest: {half == True{} : Bool} -> {less == True{} : Bool}) -> {Bool.or(one,Bool.and(even,less)) == True{} : Bool}:
  match one:
    case True{}: {==}
    case False{}:
      both({Bool.and(even,less) == True{} : Bool},even,half,ok,a => b => joined(even,less,a,rest(b)))

def unsigned_zero(e: Nat) -> {Z.high(e,0n) == False{} : Bool}:
  match e:
    case 0n: {==}
    case 1n+k: {==}

def halved(+e: Nat, n: Nat, low: {Z.high(1n+e,n) == False{} : Bool}) -> {Z.high(e,B.half(n)) == False{} : Bool}:
  match n:
    case 0n: unsigned_zero(e)
    case 1n+ +p:
      %Equal.sym(Nat,B.half(1n+p),Nat.div(1n+p,2n),D.division(1n+p)) : {Z.high(e,_) == False{} : Bool}
      low

def lower(d: Nat, +n: Nat, low: {Z.high(d,n) == False{} : Bool}, ok: {S.power_of_two(1n+d,n) == True{} : Bool}) -> {S.power_of_two(d,n) == True{} : Bool}:
  match d:
    case 0n:
      match n:
        case 0n: ok
        case 1n+k: Empty.absurd({False{} == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},low)))
    case 1n+ +e:
      closer(e,n,Nat.is_eq(n,1n),Bool.not(B.odd(n)),S.power_of_two(1n+e,B.half(n)),S.power_of_two(e,B.half(n)),ok,
        half => lower(e,B.half(n),halved(e,n,low),half))

def either(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def doubled(+d: Nat, +n: Nat, ok: {S.power_of_two(d,n) == True{} : Bool}) -> {S.power_of_two(1n+d,Z.twice(n)) == True{} : Bool}:
  %Equal.sym(Bool,B.odd(Z.twice(n)),False{},B.even(n)) : {Bool.or(Nat.is_eq(Z.twice(n),1n),Bool.and(Bool.not(_),S.power_of_two(d,B.half(Z.twice(n))))) == True{} : Bool}
  %Equal.sym(Nat,B.half(Z.twice(n)),n,B.halve(n)) : {Bool.or(Nat.is_eq(Z.twice(n),1n),Bool.and(True{},S.power_of_two(d,_))) == True{} : Bool}
  %Equal.sym(Bool,S.power_of_two(d,n),True{},ok) : {Bool.or(Nat.is_eq(Z.twice(n),1n),Bool.and(True{},_)) == True{} : Bool}
  either(Nat.is_eq(Z.twice(n),1n))
