import Base
import ./Semantics.bend as S

# Byte equality independent of the compiler-specific traversal proof.
def scan(n: Nat, +a: S.Value, +b: S.Value, +i: Nat) -> S.Value:
  match n:
    case 0n:
      S.bit(True{})
    case 1n+k:
      S.bind(S.apply(~S.index,a,S.word(i)),+x =>
        S.choose(S.binary(S.Ne{},S.Exact{},x,S.apply(~S.index,b,S.word(i))),
          S.bit(False{}),scan(k,a,b,1n+i)))

def condition(+a: S.Value, +b: S.Value, rest: S.Value) -> S.Value:
  S.seq(a,S.seq(b,S.choose(S.binary(S.Ne{},S.Exact{},S.length(a),S.length(b)),S.bit(False{}),rest)))

def plain(+a: S.Value, +b: S.Value) -> S.Value:
  condition(a,b,scan(S.span(a),a,b,0n))

# Only the first value controls the unfolding budget. A fault before
# entry stays strict and no proof of the second argument is needed.
def Input(v: S.Value) -> Type:
  match v:
    case S.Good{S.View{at,n,data}}:
      Unit
    case S.Fault{}:
      Unit
    case _:
      Empty
