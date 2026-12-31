import Base
import ./Bits.bend as B
import ./LifetimeWords.bend as A
import ./Semantics.bend as S
import ./Wasm.bend as W

# Keep the surrounding instruction stream abstract while proving its inner block.
def bridge(+code: W.Code,+whole: W.Code,+ls: W.Locals,+m: Nat,
           +start: S.Value,+packed: S.Value,+end: S.Value,+actual: S.Value,
           same: {code == whole : W.Code},
           began: {W.run(whole,ls,m) == start : S.Value},
           ready: {start == packed : S.Value},
           loop: {packed == end : S.Value},
           result: {actual == end : S.Value}) ->
  {W.run(code,ls,m) == actual : S.Value}:
  %Equal.sym(W.Code,code,whole,same) : {W.run(_,ls,m) == actual : S.Value}
  Equal.trans(S.Value,W.run(whole,ls,m),start,actual,began,
    Equal.trans(S.Value,start,packed,actual,ready,
      Equal.trans(S.Value,packed,end,actual,loop,Equal.sym(S.Value,actual,end,result))))

# Resolve the three branches independently of the rest of the computation.
def select(+a: Bool,+b: Bool,+c: Bool,k: @+z:Nat -> S.Value,
           row000: S.Value,
           row001: S.Value,
           row010: S.Value,
           row011: S.Value,
           row100: S.Value,
           row101: S.Value,
           row110: S.Value,
           row111: S.Value,
           hit0: {row000 == k(0n) : S.Value},
           hit1: {row001 == k(B.word_or(64n,0n,4n)) : S.Value},
           hit2: {row010 == k(B.word_or(64n,0n,2n)) : S.Value},
           hit3: {row011 == k(B.word_or(64n,B.word_or(64n,0n,2n),4n)) : S.Value},
           hit4: {row100 == k(B.word_or(64n,0n,1n)) : S.Value},
           hit5: {row101 == k(B.word_or(64n,B.word_or(64n,0n,1n),4n)) : S.Value},
           hit6: {row110 == k(B.word_or(64n,B.word_or(64n,0n,1n),2n)) : S.Value},
           hit7: {row111 == k(B.word_or(64n,B.word_or(64n,B.word_or(64n,0n,1n),2n),4n)) : S.Value}) ->
  {S.choose(S.bit(Bool.not(a)),
     S.choose(S.bit(Bool.not(b)),
       S.choose(S.bit(Bool.not(c)),row000,row001),
       S.choose(S.bit(Bool.not(c)),row010,row011)),
     S.choose(S.bit(Bool.not(b)),
       S.choose(S.bit(Bool.not(c)),row100,row101),
       S.choose(S.bit(Bool.not(c)),row110,row111))) == k(A.flags(a,b,c)) : S.Value}:
  match a b c:
    case False{} False{} False{}:
      hit0
    case False{} False{} True{}:
      hit1
    case False{} True{} False{}:
      hit2
    case False{} True{} True{}:
      hit3
    case True{} False{} False{}:
      hit4
    case True{} False{} True{}:
      hit5
    case True{} True{} False{}:
      hit6
    case True{} True{} True{}:
      hit7
