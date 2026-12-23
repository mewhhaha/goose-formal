import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Threshold.bend as Th
import ./SizeTotal.bend as U
import ./Token.bend as Tk
import ./RowBound.bend as H
import ./NumericRange.bend as NR
import ./NumericForm.bend as NF
import ./NumericChoice.bend as NC
import ./NumericBound.bend as NB

# The two built-in integer banks start at type 2 (signed) and 6
# (unsigned). Search only four widths, preserving the original type
# when none match. Floating aliases and storage types take precedence.
def integer(+xs: List<&2,List<&2,Nat>>,id: Nat,+r: List<&2,Nat>) -> Nat:
  first = Bool.pick(Nat,Nat.is_ne(B.masked(64n,S.cell(r,5n),1n),0n),6n,2n)
  NR.find(4n,xs,id,S.cell(r,2n),first)

def alias(xs: List<&2,List<&2,Nat>>,+id: Nat,+r: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,Nat.is_eq(S.cell(r,0n),4n),
    Bool.pick(Nat,Nat.is_eq(S.cell(r,2n),32n),10n,11n),
    Bool.pick(Nat,Nat.is_ne(S.cell(r,0n),3n),id,
      Bool.pick(Nat,Nat.is_eq(S.cell(r,10n),1n),5n,integer(xs,id,r))))

def result(+xs: List<&2,List<&2,Nat>>,+id: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_le(Z.compare(id,11n)),id,alias(xs,id,S.row_at(xs,id)))

def lift(+b: Bool,+x: Nat,+y: Nat,+left: S.Value,+right: S.Value,
         yes: {left == S.word(x) : S.Value},no: {right == S.word(y) : S.Value}) ->
  {S.choose(S.bit(b),left,right) == S.word(Bool.pick(Nat,b,x,y)) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def bank(+flag: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+w: Nat,fit: Z.Below(11n,S.rows(xs))) ->
  {NC.search(flag,1n+S.rows(xs),xs,id,w,S.Exact{}) ==
    S.word(NR.find(4n,xs,id,w,Bool.pick(Nat,flag,6n,2n))) : S.Value}:
  match flag:
    case True{}: NB.bank(xs,id,w,True{},fit)
    case False{}: NB.bank(xs,id,w,False{},fit)

def resolved(+xs: List<&2,List<&2,Nat>>,+id: Nat,+r: List<&2,Nat>,fit: Z.Below(11n,S.rows(xs))) ->
  {NC.read(xs,id,r,S.Exact{}) == S.word(alias(xs,id,r)) : S.Value}:
  +single = Nat.is_eq(S.cell(r,2n),32n)
  +skip = Nat.is_ne(S.cell(r,0n),3n)
  +storage = Nat.is_eq(S.cell(r,10n),1n)
  +int = NC.search(NC.unsigned(r),1n+S.rows(xs),xs,id,S.cell(r,2n),S.Exact{})
  +value = integer(xs,id,r)
  +other = Bool.pick(Nat,storage,5n,value)
  +last = S.choose(S.bit(storage),S.word(5n),int)
  lift(Nat.is_eq(S.cell(r,0n),4n),Bool.pick(Nat,single,10n,11n),Bool.pick(Nat,skip,id,other),
    S.choose(S.bit(single),S.word(10n),S.word(11n)),S.choose(S.bit(skip),S.word(id),last),
    lift(single,10n,11n,S.word(10n),S.word(11n),{==},{==}),
    NB.hit(skip,id,other,last,NB.hit(storage,5n,value,int,bank(NC.unsigned(r),xs,id,S.cell(r,2n),fit))))

def greater(a: Nat,b: Nat,order: {Nat.is_le(a,b) == False{} : Bool}) -> Z.Below(b,a):
  match a b:
    case 0n 0n: U.impossible(Empty,Equal.sym(Bool,True{},False{},order))
    case 0n 1n+n: U.impossible(Empty,Equal.sym(Bool,True{},False{},order))
    case 1n+n 0n: Unit{}
    case 1n+n 1n+m: greater(n,m,order)

# Signed comparison against 11 also covers the negative sentinels.
def large(sign: Bool,+id: Nat,yes: {Cmp.is_le(Z.order(sign,False{},id,11n)) == False{} : Bool}) ->
  Z.Below(11n,id):
  match sign:
    case True{}: U.impossible(Z.Below(11n,id),Equal.sym(Bool,True{},False{},yes))
    case False{}: greater(id,11n,yes)

def checked(+xs: List<&2,List<&2,Nat>>,+id: Nat,
            ok: {S.bit(Nat.is_lt(id,S.rows(xs))) == S.bit(True{}) : S.Value},
            high: Z.Below(11n,id)) ->
  {S.within(Nat.is_lt(id,S.rows(xs)),NC.read(xs,id,S.row_at(xs,id),S.Exact{})) ==
   S.word(alias(xs,id,S.row_at(xs,id))) : S.Value}:
  +size = S.rows(xs)
  +inside = Tk.enabled(True{},Nat.is_lt(id,size),Tk.yes(S.bit(Nat.is_lt(id,size)),ok))
  %Equal.sym(Bool,Nat.is_lt(id,size),True{},inside) :
    {S.within(_,NC.read(xs,id,S.row_at(xs,id),S.Exact{})) == S.word(alias(xs,id,S.row_at(xs,id))) : S.Value}
  resolved(xs,id,S.row_at(xs,id),Th.grow(11n,id,size,high,A.weaken(id,size,H.less(id,size,inside))))

def never(sign: Bool,id: Nat,
          eq: {Cmp.is_le(Z.order(sign,False{},id,11n)) == False{} : Bool},
          below: {Cmp.is_lt(Z.order(sign,False{},id,0n)) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match sign:
    case True{}: Equal.sym(Bool,True{},False{},eq)
    case False{}:
      match id:
        case 0n: below
        case 1n+n: below

# The query is total for negative and built-in types and for every row.
def guards(+small: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+neg: Bool,
           eq: {Cmp.is_le(Z.compare(id,11n)) == small : Bool},
           below: {Cmp.is_lt(Z.compare(id,0n)) == neg : Bool},
           ok: {S.choose(S.bit(small),S.bit(True{}),S.bit(Nat.is_lt(id,S.rows(xs)))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(neg),S.word(id),S.choose(S.bit(small),S.word(id),
    S.within(Nat.is_lt(id,S.rows(xs)),NC.read(xs,id,S.row_at(xs,id),S.Exact{})))) ==
    S.word(Bool.pick(Nat,small,id,alias(xs,id,S.row_at(xs,id)))) : S.Value}:
  match small neg:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: checked(xs,id,ok,large(Z.high(63n,id),id,eq))
    case False{} True{}:
      U.impossible({S.word(id) == S.word(alias(xs,id,S.row_at(xs,id))) : S.Value},never(Z.high(63n,id),id,eq,below))

def total(+xs: List<&2,List<&2,Nat>>,+id: Nat,
          ok: {S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.bit(True{}),S.bit(Nat.is_lt(id,S.rows(xs)))) ==
               S.bit(True{}) : S.Value}) ->
  {NF.run(xs,id,S.Exact{}) == S.word(result(xs,id)) : S.Value}:
  %Equal.sym(S.Value,NF.run(xs,id,S.Exact{}),NC.run(xs,id,S.Exact{}),NC.normal(xs,id,S.Exact{})) :
    {_ == S.word(result(xs,id)) : S.Value}
  guards(Cmp.is_le(Z.compare(id,11n)),xs,id,Cmp.is_lt(Z.compare(id,0n)),{==},{==},ok)
