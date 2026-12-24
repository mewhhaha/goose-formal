import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# The integer field takes the 64-bit pattern of the value, whatever it
# held before. The record's other fields are not observed or written.
law stored:
  for +old: Nat
  for +value: Nat
  {Model.run(old,value) == S.put(0n,S.word(S.bits64(value)),S.blank()) : S.Value}
