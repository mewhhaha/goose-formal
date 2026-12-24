import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# Column 1 of the symbol table is the type of a symbol.
def type_id(+symbols: List<&2,List<&2,Nat>>, +symbol: Nat) -> Nat:
  S.cell(S.row_at(symbols,S.bits64(symbol)),1n)

# "#undef g_s"
def undef() -> List<&2,Nat>:
  [35n,117n,110n,100n,101n,102n,32n,103n,95n,115n]

# A line break and "#define g_s"
def define() -> List<&2,Nat>:
  [10n,35n,100n,101n,102n,105n,110n,101n,32n,103n,95n,115n]

# " (*(g_t"
def cast() -> List<&2,Nat>:
  [32n,40n,42n,40n,103n,95n,116n]

# "*)g_address(g_v"
def address() -> List<&2,Nat>:
  [42n,41n,103n,95n,97n,100n,100n,114n,101n,115n,115n,40n,103n,95n,118n]

# "))" and a line break
def close() -> List<&2,Nat>:
  [41n,41n,10n]

# #undef g_s<symbol>
# #define g_s<symbol> (*(g_t<type>*)g_address(g_v<target>))
def lines(+symbol: Nat, +kind: Nat, +target: Nat) -> List<&2,Nat>:
  S.concat(undef(),S.concat(S.signed_digits(symbol),S.concat(define(),S.concat(S.signed_digits(symbol),
    S.concat(cast(),S.concat(S.signed_digits(kind),S.concat(address(),S.concat(S.signed_digits(target),close()))))))))

law emit:
  for +symbols: List<&2,List<&2,Nat>>
  for +xs: List<&2,Nat>
  for +symbol: Nat
  for +target: Nat
  for inside: {Nat.is_lt(S.bits64(symbol),S.rows(symbols)) == True{} : Bool}
  for fits: {B.low(64n,type_id(symbols,symbol)) == type_id(symbols,symbol) : Nat}
  {Model.run(symbols,xs,symbol,target) ==
   S.Good{S.Buffer{xs,lines(S.bits64(symbol),type_id(symbols,symbol),S.bits64(target))}} : S.Value}
