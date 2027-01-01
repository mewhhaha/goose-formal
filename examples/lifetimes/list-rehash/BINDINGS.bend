import Base
import ./Semantics.bend as S

# Receiver fields and initial capacity. The first size is twice
# 2^width. The sizing proof spends two units of that half.
def slots() -> Nat: 57n
def count() -> Nat: 58n
def base() -> Nat: 1024n
def width() -> Nat: 9n
def spare() -> Nat: 510n

def mixed() -> Bool: False{}
def marker() -> Nat: 1n

def first(w: Nat) -> S.Cell: S.Ones{64n}
def rest(w: Nat) -> List<&2,S.Cell>: [S.Ones{1n+w},S.Scalar{0n}]
