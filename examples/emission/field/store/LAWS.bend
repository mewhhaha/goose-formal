import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# g_v
def local() -> List<&2,Nat>:
  [103n,95n,118n]

# memcpy((unsigned char*)&
def copy() -> List<&2,Nat>:
  [109n,101n,109n,99n,112n,121n,40n,40n,117n,110n,115n,105n,103n,110n,101n,100n,32n,99n,104n,97n,114n,42n,41n,38n]

# ,sizeof
def size() -> List<&2,Nat>:
  [44n,115n,105n,122n,101n,111n,102n,32n]

# NAME.fFIELD=g_vVALUE; and a newline.
def member(+name: List<&2,Nat>,+object: Nat,+field: Nat,+value: Nat) -> P.Parts:
  P.PlainName{name,object,P.PlainName{[46n,102n],field,P.PlainBytes{[61n],P.PlainName{local(),value,P.ClosingBytes{[59n,10n]}}}}}

# memcpy((unsigned char*)&NAME+OFFSET,&g_vVALUE,sizeof g_vVALUE); and a
# newline. Only a positive offset is written.
def copied(+name: List<&2,Nat>,+object: Nat,+more: Bool,+offset: Nat,+value: Nat) -> P.Parts:
  P.PlainBytes{copy(),P.PlainName{name,object,P.PlainOption{more,[43n],offset,
    P.PlainBytes{[44n,38n],P.PlainName{local(),value,P.PlainBytes{size(),P.PlainName{local(),value,P.ClosingBytes{[41n,59n,10n]}}}}}}}}

def store(packed: Bool,+name: List<&2,Nat>,+object: Nat,+field: Nat,+offset: Nat,+value: Nat) -> P.Parts:
  match packed:
    case True{}: member(name,object,field,value)
    case False{}: copied(name,object,Cmp.is_gt(Z.compare(offset,0n)),offset,value)

# A packed value is stored in its C struct member. Other values are
# copied to their byte offset. The name is any text the caller passes.
law emit:
  for +xs: List<&2,Nat>
  for +name: List<&2,Nat>
  for +object: Nat
  for +packed: Bool
  for +field: Nat
  for +offset: Nat
  for +value: Nat
  {Model.run(xs,name,object,packed,field,offset,value) ==
   S.Good{S.Buffer{xs,P.text(store(packed,name,B.low(64n,object),B.low(64n,field),B.low(64n,offset),B.low(64n,value)))}} : S.Value}
