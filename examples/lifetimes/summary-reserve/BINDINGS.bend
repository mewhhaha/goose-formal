import Base
import ./Semantics.bend as S

# Receiver fields and initial capacity. The first size is twice
# 2^width. The sizing proof spends two units of that half.
def slots() -> Nat: 35n
def count() -> Nat: 36n
def base() -> Nat: 2048n
def width() -> Nat: 10n
def spare() -> Nat: 1022n

def mixed() -> Bool: False{}
def marker() -> Nat: 1n

def first(w: Nat) -> S.Cell: S.Ones{64n}
def rest(w: Nat) -> List<&2,S.Cell>: [S.Ones{1n+w},S.Ones{32n}]
