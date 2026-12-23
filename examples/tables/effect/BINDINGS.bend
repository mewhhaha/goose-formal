import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Wasm.bend as W
import ./Target.bend as T

# The captured callee and its extracted loops, with the slots of the
# receiver, set, key, ends, and the locals of both loops. A caller uses
# other slots for the same proof.
def tree() -> G.Expr:
  C.body1()

def scan(n: Nat, v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value, v4: S.Value, v5: S.Value, v6: S.Value) -> S.Value:
  M.rounds1_0(n,v0,v1,v2,v3,v4,v5,v6)

def halve(n: Nat, v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value, v4: S.Value, v5: S.Value, v6: S.Value) -> S.Value:
  M.rounds1_1(n,v0,v1,v2,v3,v4,v5,v6)

def v0() -> Nat:
  7n

def v1() -> Nat:
  8n

def v2() -> Nat:
  9n

def v3() -> Nat:
  10n

def v4() -> Nat:
  11n

def v5() -> Nat:
  12n

def v6() -> Nat:
  13n

def v7() -> Nat:
  14n

def v8() -> Nat:
  15n

def v9() -> Nat:
  16n

def v10() -> Nat:
  17n

# The compiled function, and the record its first parameter points at.
# A caller's record can hold more fields and more columns.
def quote() -> W.Code:
  T.callee1099()

type ABI is Data:
  Memory{record: Nat, sets: Nat, alts: Nat, first: W.Slot, columns: W.Slot, rest: W.Slot}

def record(at: Nat, a: ABI, sets: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  match a:
    case Memory{r,d,e,first,columns,rest}:
      W.Record{r,at,W.Cell{64n,first,W.Cell{160n,W.Inline{W.Rows{d,37n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}},sets}},
        W.Cell{184n,W.Inline{W.Rows{e,27n,W.Column{0n,0n,W.Dword{},columns},xs}},rest}}}}
