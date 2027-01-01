import Base
import ./Semantics.bend as S

# Receiver fields and initial capacity. The first size is twice
# 2^width. The sizing proof spends two units of that half.
def slots() -> Nat: 210n
def count() -> Nat: 211n
def base() -> Nat: 256n
def width() -> Nat: 7n
def spare() -> Nat: 126n

def mixed() -> Bool: True{}
def marker() -> Nat: 0n

def first(w: Nat) -> S.Cell: S.Ones{1n+w}
def rest(w: Nat) -> List<&2,S.Cell>: [S.Ones{32n},S.Ones{32n}]
