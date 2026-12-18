import Base
import ./Semantics.bend as S
import ./Bits.bend as Bit
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./MemoRows.bend as M
import ./TwoBits.bend as Two
import ./Store.bend as Store
import ./Revision.bend as R
import ./Mask.bend as Mask

# A size publication writes the class code plus one to the low two
# bits. The entire high part is irrelevant to the next lookup.
def decode(+bits: Nat) -> Maybe<&2,D.Class>:
  D.cached(False{},Bit.odd(bits),Bit.odd(Bit.half(bits)))

def low(+x: Bool, +y: Bool, +tail: Nat) ->
  {decode(Bit.push(x,Bit.push(y,tail))) == D.cached(False{},x,y) : Maybe<&2,D.Class>}:
  +n = Bit.push(y,tail)
  +v = Bit.push(x,n)
  %Mask.low_bit(y,tail) : {decode(v) == D.cached(False{},x,_) : Maybe<&2,D.Class>}
  %Mask.rest(x,n) : {decode(v) == D.cached(False{},x,Bit.odd(_)) : Maybe<&2,D.Class>}
  %Mask.low_bit(x,n) : {decode(v) == D.cached(False{},_,Bit.odd(Bit.half(v))) : Maybe<&2,D.Class>}
  {==}

def packed(old: Nat, c: D.Class) -> Nat:
  Bit.value(Two.patch(32n,0n,old,1n+D.size(c)))

def published(+old: Nat, +c: D.Class) ->
  {decode(packed(old,c)) == Some{c} : Maybe<&2,D.Class>}:
  match c:
    case D.Class0{}: low(True{},False{},Bit.value(Bit.union(Bit.digits(30n,Bit.half(Bit.half(old))),Bit.digits(30n,0n))))
    case D.Class1{}: low(False{},True{},Bit.value(Bit.union(Bit.digits(30n,Bit.half(Bit.half(old))),Bit.digits(30n,0n))))
    case D.Class2{}: low(True{},True{},Bit.value(Bit.union(Bit.digits(30n,Bit.half(Bit.half(old))),Bit.digits(30n,0n))))

def reset(+ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_ne(M.tag(M.reset(ys,i,v),i),v) == False{} : Bool}:
  +base = S.replaced(ys,i,24n,v)
  +after = M.tag(M.reset(ys,i,v),i)
  %Store.same(v) : {Nat.is_ne(after,v) == Bool.not(_) : Bool}
  %R.read(ys,i,24n,v,R.active(Nat.is_lt(i,S.rows(ys)),ok)) :
    {Nat.is_ne(after,v) == Nat.is_ne(_,v) : Bool}
  %F.field(base,i,i,24n,25n,0n,Unit{}) : {Nat.is_ne(after,v) == Nat.is_ne(_,v) : Bool}
  {==}

def tag(+ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +miss: Bool,
        ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}, test: {Nat.is_ne(M.tag(ys,i),v) == miss : Bool}) ->
  {Nat.is_ne(M.tag(Bool.pick(List<&2,List<&2,Nat>>,miss,M.reset(ys,i,v),ys),i),v) == False{} : Bool}:
  match miss:
    case True{}: reset(ys,i,v,ok)
    case False{}: test

def read(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: D.Class, +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {D.lookup(D.changed(ys,i,c),i) == Some{c} : Maybe<&2,D.Class>}:
  +key = Bit.low(32n,i)
  +base = M.clean(ys,i,key)
  +out = D.changed(ys,i,c)
  +bits = packed(M.bits(base,i),c)
  +valid : {Nat.is_lt(i,S.rows(base)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(base),S.rows(ys),F.choose(F.Count{},ys,M.reset(ys,i,key),Nat.is_ne(M.tag(ys,i),key),
      Equal.trans(Nat,S.rows(M.reset(ys,i,key)),S.rows(S.replaced(ys,i,24n,key)),S.rows(ys),
        M.length(S.replaced(ys,i,24n,key),i,25n,0n),M.length(ys,i,24n,key)))) :
      {Nat.is_lt(i,_) == True{} : Bool} ok
  +value = M.bits(out,i)
  %Equal.sym(Nat,M.tag(out,i),M.tag(base,i),F.field(base,i,i,24n,25n,bits,Unit{})) :
    {D.cached(Nat.is_ne(_,key),Bit.odd(value),Bit.odd(Bit.half(value))) == Some{c} : Maybe<&2,D.Class>}
  %Equal.sym(Bool,Nat.is_ne(M.tag(base,i),key),False{},tag(ys,i,key,Nat.is_ne(M.tag(ys,i),key),ok,{==})) :
    {D.cached(_,Bit.odd(value),Bit.odd(Bit.half(value))) == Some{c} : Maybe<&2,D.Class>}
  %Equal.sym(Nat,value,bits,R.read(base,i,25n,bits,R.active(Nat.is_lt(i,S.rows(base)),valid))) :
    {decode(_) == Some{c} : Maybe<&2,D.Class>}
  published(M.bits(base,i),c)

def other(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +k: Nat, +v: Nat,
          apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(S.replaced(ys,i,k,v),j) == S.row_at(ys,j) : List<&2,Nat>}:
  match ys i j:
    case Nil{} _ _: {==}
    case +r <> +rs 0n 0n:
      U.impossible({S.set_cell(r,k,v) == r : List<&2,Nat>},Equal.sym(Bool,True{},False{},apart))
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case _ <> +rs 1n+ +x 1n+ +y: other(rs,x,y,k,v,apart)

def cleaned(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +miss: Bool,
            +apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(Bool.pick(List<&2,List<&2,Nat>>,miss,M.reset(ys,i,v),ys),j) == S.row_at(ys,j) : List<&2,Nat>}:
  match miss:
    case False{}: {==}
    case True{}:
      +first = S.replaced(ys,i,24n,v)
      Equal.trans(List<&2,Nat>,S.row_at(M.reset(ys,i,v),j),S.row_at(first,j),S.row_at(ys,j),
        other(first,i,j,25n,0n,apart),other(ys,i,j,24n,v,apart))

def lookup(+r: List<&2,Nat>, i: Nat) -> Maybe<&2,D.Class>:
  +old = S.cell(r,25n)
  D.cached(Nat.is_ne(S.cell(r,24n),Bit.low(32n,i)),Bit.odd(old),Bit.odd(Bit.half(old)))

def unchanged(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +c: D.Class,
              +apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {D.lookup(D.changed(ys,i,c),j) == D.lookup(ys,j) : Maybe<&2,D.Class>}:
  +key = Bit.low(32n,i)
  +base = M.clean(ys,i,key)
  +out = D.changed(ys,i,c)
  %cleaned(ys,i,j,key,Nat.is_ne(M.tag(ys,i),key),apart) :
    {D.lookup(out,j) == lookup(_,j) : Maybe<&2,D.Class>}
  %other(base,i,j,25n,packed(M.bits(base,i),c),apart) :
    {D.lookup(out,j) == lookup(_,j) : Maybe<&2,D.Class>}
  {==}
