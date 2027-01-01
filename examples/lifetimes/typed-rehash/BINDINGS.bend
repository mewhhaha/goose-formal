import Base
import ./Semantics.bend as S

# Receiver fields and initial capacity. The first size is twice
# 2^width. The sizing proof spends two units of that half.
def slots() -> Nat: 189n
def count() -> Nat: 190n
def base() -> Nat: 128n
def width() -> Nat: 6n
def spare() -> Nat: 62n

def mixed() -> Bool: True{}
def marker() -> Nat: 2n

def first(w: Nat) -> S.Cell: S.Ones{32n}
def rest(w: Nat) -> List<&2,S.Cell>: [S.Ones{32n},S.Ones{1n+w}]
