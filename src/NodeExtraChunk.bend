import Base
import ./Arithmetic.bend as A
import ./Bits.bend as B
import ./DecimalStep.bend as D
import ./Edges.bend as Edge
import ./Enlarge.bend as E
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncResult.bend as Y
import ./TypeSyncSize.bend as T
import ./Wasm.bend as W

# The numbers in one visit of the loop that enlarges an index. The index
# has n entries and x more are missing. A visit adds all of them, or 1024.
def ahead(n: Nat, +x: Nat) -> {Nat.is_lt(n,Nat.add(n,1n+x)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: ahead(k,x)

def longer(a: Nat, b: Nat, less: {Nat.is_lt(a,b) == True{} : Bool}) -> {Nat.is_lt(a,1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_lt(1n+i,1n) == True{} : Bool},E.conflict(less))
    case 1n+i 1n+j: longer(i,j,less)

def behind(n: Nat, +x: Nat) -> {Nat.is_lt(x,1n+Nat.add(n,x)) == True{} : Bool}:
  match n:
    case 0n: E.last(x)
    case 1n+ +k: longer(x,1n+Nat.add(k,x),behind(k,x))

def left(n: Nat, +x: Nat) -> {Nat.sub(Nat.add(n,x),n) == x : Nat}:
  match n x:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+k x: left(k,x)

def holds(n: Nat, +x: Nat) -> Z.Below(n,1n+Nat.add(n,x)):
  match n:
    case 0n: Unit{}
    case 1n+k: holds(k,x)

def missing(+n: Nat, +x: Nat) -> {S.difference(64n,Nat.add(n,x),n) == x : Nat}:
  Equal.trans(Nat,S.difference(64n,Nat.add(n,x),n),Nat.sub(Nat.add(n,x),n),x,D.reduced(64n,Nat.add(n,x),n,holds(n,x)),left(n,x))

def total(+w: Nat, +a: Nat, +b: Nat, +low: {Z.high(w,Nat.add(a,b)) == False{} : Bool}) -> {S.sum(w,a,b) == Nat.add(a,b) : Nat}:
  Equal.trans(Nat,S.sum(w,a,b),Nat.mod(Nat.add(a,b),Z.weight(w)),Nat.add(a,b),A.addition(w,a,b),T.wrapped(w,Nat.add(a,b),low))

def scaled(+w: Nat, +a: Nat, +low: {Z.high(w,Nat.mul(a,4n)) == False{} : Bool}) -> {S.multiply(w,a,4n) == Nat.mul(a,4n) : Nat}:
  D.whole(w,a,4n,E.below(w,Nat.mul(a,4n),low))

def least(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def within(a: Nat, b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_le(Nat.mul(a,4n),Nat.mul(b,4n)) == True{} : Bool}:
  match a b:
    case 0n b: least(Nat.mul(b,4n))
    case 1n+i 0n: Empty.absurd({Nat.is_le(Nat.mul(1n+i,4n),0n) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j: within(i,j,le)

def wide(a: Nat, b: Nat, +c: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_le(a,Nat.add(b,c)) == True{} : Bool}:
  match a b:
    case 0n b: least(Nat.add(b,c))
    case 1n+i 0n: Empty.absurd({Nat.is_le(1n+i,c) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j: wide(i,j,c,le)

def strict(a: Nat, b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_lt(a,1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_lt(1n+i,1n) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j: strict(i,j,le)

def ungreater(a: Nat, b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_gt(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_gt(1n+i,0n) == False{} : Bool},E.conflict(le))
    case 1n+i 1n+j: ungreater(i,j,le)

def capped(a: Nat, b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {W.greater(a,b) == False{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+i 0n: Empty.absurd({W.greater(1n+i,0n) == False{} : Bool},E.conflict(le))
    case 1n+i 1n+j: ungreater(i,j,le)

def rows(n: Nat, +row: List<&2,Nat>) -> {S.rows(S.repeated_rows(n,row)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,S.rows(S.repeated_rows(k,row)),k,rows(k,row)) : {1n+_ == 1n+k : Nat}
      {==}

# The rest of n+x entries above c more.
def split(c: Nat, x: Nat, more: {Nat.is_lt(c,x) == True{} : Bool}) -> {Nat.add(c,Nat.sub(x,c)) == x : Nat}:
  match c x:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+ +i 0n: Empty.absurd({Nat.add(1n+i,Nat.sub(0n,1n+i)) == 0n : Nat},E.conflict(more))
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,Nat.add(i,Nat.sub(j,i)),j,split(i,j,more)) : {1n+_ == 1n+j : Nat}
      {==}

def signed(+k: Nat, +x: Nat, +c: Nat, +b: Bool, low: {Z.high(k,x) == False{} : Bool}, same: {Nat.is_le(x,c) == b : Bool}) -> {Cmp.is_le(Z.order(Z.high(k,x),False{},x,c)) == b : Bool}:
  %Equal.sym(Bool,Z.high(k,x),False{},low) : {Cmp.is_le(Z.order(_,False{},x,c)) == b : Bool}
  same

def unsigned(+k: Nat, +n: Nat, +z: Nat, +b: Bool, one: {Z.high(k,n) == False{} : Bool}, two: {Z.high(k,z) == False{} : Bool}, same: {Nat.is_lt(n,z) == b : Bool}) ->
  {Bool.not(Cmp.is_lt(Z.order(Z.high(k,n),Z.high(k,z),n,z))) == Bool.not(b) : Bool}:
  %Equal.sym(Bool,Z.high(k,n),False{},one) : {Bool.not(Cmp.is_lt(Z.order(_,Z.high(k,z),n,z))) == Bool.not(b) : Bool}
  %Equal.sym(Bool,Z.high(k,z),False{},two) : {Bool.not(Cmp.is_lt(Z.order(False{},_,n,z))) == Bool.not(b) : Bool}
  %Equal.sym(Bool,Nat.is_lt(n,z),b,same) : {Bool.not(_) == Bool.not(b) : Bool}
  {==}

def grouped(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(a,Nat.add(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Nat.add(Nat.add(i,b),c),Nat.add(i,Nat.add(b,c)),grouped(i,b,c)) : {1n+_ == 1n+Nat.add(i,Nat.add(b,c)) : Nat}
      {==}

def loose(a: Nat, b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_le(a,1n+b) == True{} : Bool}:
  match a b:
    case 0n b: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_le(1n+i,1n) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j: loose(i,j,le)

def dropped(c: Nat, +r: Nat, +k: Nat, le: {Nat.is_le(Nat.add(c,r),k) == True{} : Bool}) -> {Nat.is_le(r,k) == True{} : Bool}:
  match c k:
    case 0n k: le
    case 1n+i 0n: Empty.absurd({Nat.is_le(r,0n) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+ +j: loose(r,j,dropped(i,r,j,le))

# A run of zeros in two parts.
def zeros(c: Nat, +r: Nat) -> {S.join_rows(S.repeated_rows(c,[0n]),X.zeros(r)) == X.zeros(Nat.add(c,r)) : List<&2,List<&2,Nat>>}:
  match c:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(S.repeated_rows(i,[0n]),X.zeros(r)),X.zeros(Nat.add(i,r)),zeros(i,r)) : {[0n] <> _ == [0n] <> X.zeros(Nat.add(i,r)) : List<&2,List<&2,Nat>>}
      {==}

def grown(d: List<&2,List<&2,Nat>>, +c: Nat, +r: Nat) ->
  {S.join_rows(S.join_rows(d,S.repeated_rows(c,[0n])),X.zeros(r)) == S.join_rows(d,X.zeros(Nat.add(c,r))) : List<&2,List<&2,Nat>>}:
  match d:
    case Nil{}: zeros(c,r)
    case +h <> +t:
      %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(S.join_rows(t,S.repeated_rows(c,[0n])),X.zeros(r)),S.join_rows(t,X.zeros(Nat.add(c,r))),grown(t,c,r)) :
        {h <> _ == h <> S.join_rows(t,X.zeros(Nat.add(c,r))) : List<&2,List<&2,Nat>>}
      {==}

def whole(d: List<&2,List<&2,Nat>>) -> {S.join_rows(d,Nil{}) == d : List<&2,List<&2,Nat>>}:
  match d:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(t,Nil{}),t,whole(t)) : {h <> _ == h <> t : List<&2,List<&2,Nat>>}
      {==}

# The index after a visit and what is still missing.
def moved(+d: List<&2,List<&2,Nat>>, +c: Nat, +r: Nat, +size: Nat, same: {Nat.add(S.rows(d),Nat.add(c,r)) == size : Nat}) -> {Nat.add(S.rows(S.join_rows(d,S.repeated_rows(c,[0n]))),r) == size : Nat}:
  %Equal.sym(Nat,S.rows(S.join_rows(d,S.repeated_rows(c,[0n]))),Nat.add(S.rows(d),S.rows(S.repeated_rows(c,[0n]))),E.joined(d,S.repeated_rows(c,[0n]))) : {Nat.add(_,r) == size : Nat}
  %Equal.sym(Nat,S.rows(S.repeated_rows(c,[0n])),c,rows(c,[0n])) : {Nat.add(Nat.add(S.rows(d),_),r) == size : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(S.rows(d),c),r),Nat.add(S.rows(d),Nat.add(c,r)),grouped(S.rows(d),c,r)) : {_ == size : Nat}
  same

def right_zero(n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Nat.add(i,0n),i,right_zero(i)) : {1n+_ == 1n+i : Nat}
      {==}

# More than c entries are missing.
def beyond(c: Nat, x: Nat, no: {Nat.is_le(x,c) == False{} : Bool}) -> {Nat.is_lt(c,x) == True{} : Bool}:
  match c x:
    case _ 0n: Empty.absurd({Nat.is_lt(c,0n) == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},no)))
    case 0n 1n+j: {==}
    case 1n+i 1n+j: beyond(i,j,no)

def front(n: Nat, +x: Nat) -> {Nat.is_lt(n,1n+Nat.add(n,x)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: front(k,x)

def never(n: Nat) -> {Nat.is_lt(n,n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: never(k)
