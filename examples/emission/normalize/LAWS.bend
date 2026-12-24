import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Model.bend as Model

# Column zero of a type row is its kind, two its width in bits and five
# its flags. An ID outside the table has no kind.
def known(+types: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  K.valid(Z.high(63n,id),Z.high(63n,S.rows(types)),Nat.is_lt(id,S.rows(types)))

def column(types: List<&2,List<&2,Nat>>, id: Nat, field: Nat) -> Nat:
  S.cell(S.row_at(types,id),field)

# TF_UNSIGNED is the lowest flag.
def unsigned(types: List<&2,List<&2,Nat>>, id: Nat) -> Bool:
  Q.matches(Q.BitAt{column(types,id,5n),0n,63n})

# i32.const 255, i32.const 65535 and i32.and, or i32.extend8_s and
# i32.extend16_s. Wider integers need no code.
def integer(byte: Bool, short: Bool, +unsigned: Bool) -> List<&2,Nat>:
  S.concat(
    Bool.pick(List<&2,Nat>,byte,Bool.pick(List<&2,Nat>,unsigned,[65n,255n,1n,113n],[192n]),[]),
    Bool.pick(List<&2,Nat>,short,Bool.pick(List<&2,Nat>,unsigned,[65n,255n,255n,3n,113n],[193n]),[]))

# A Boolean is tested twice with i32.eqz.
def code(boolean: Bool, number: Bool, digits: List<&2,Nat>) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,boolean,[69n,69n],Bool.pick(List<&2,Nat>,number,digits,[]))

def normalize(+types: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,Nat>:
  +kind = column(types,id,0n)
  +width = column(types,id,2n)
  Bool.pick(List<&2,Nat>,known(types,id),
    code(Nat.is_eq(kind,2n),Nat.is_eq(kind,3n),
      integer(Nat.is_eq(width,8n),Nat.is_eq(width,16n),
        unsigned(types,id))),[])

law emit:
  for +types: List<&2,List<&2,Nat>>
  for +out: List<&2,Nat>
  for +id: Nat
  {Model.run(types,out,id) == S.Good{S.Buffer{out,normalize(types,id)}} : S.Value}
