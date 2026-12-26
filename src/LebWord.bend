import Base
import ./Bits.bend as B
import ./Leb.bend as Leb
import ./LebAlone.bend as Alone
import ./LebMachine.bend as Machine
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The compiled writer adds the digits of a number below 2^64. The number and the code
# stay variables while the masked number is replaced.
def renamed(+base: W.Locals, +fn: W.Code, +xs: List<&2,Nat>, +n: Nat, +ptr: Nat, +m: Nat, +a: Nat, +b: Nat, same: {a == b : Nat},
            run: {W.run(fn,Machine.arguments_in(base,ptr,xs,a),m) == S.Good{S.Buffer{xs,Leb.encode(n,a)}} : S.Value}) ->
  {W.run(fn,Machine.arguments_in(base,ptr,xs,b),m) == S.Good{S.Buffer{xs,Leb.encode(n,b)}} : S.Value}:
  %same : {W.run(fn,Machine.arguments_in(base,ptr,xs,_),m) == S.Good{S.Buffer{xs,Leb.encode(n,_)}} : S.Value}
  run

def written(+base: W.Locals, +fn: W.Code, same: {fn == Alone.code() : W.Code}, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat,
            fit: Z.Below(x,Z.weight(64n))) ->
  {W.run(fn,Machine.arguments_in(base,ptr,xs,x),m) == S.Good{S.Buffer{xs,Leb.encode(10n,x)}} : S.Value}:
  renamed(base,fn,xs,10n,ptr,m,B.low(64n,x),x,B.recover(64n,x,fit),Alone.called_in(base,fn,same,xs,x,ptr,m))

# The same for locals that are written in another way. A program that is known runs whenever
# two forms of it are compared, so both the code and the locals are variables here.
def placed(+fn: W.Code, +from: W.Locals, +ls: W.Locals, +m: Nat, +to: S.Value, same: {from == ls : W.Locals},
           run: {W.run(fn,from,m) == to : S.Value}) -> {W.run(fn,ls,m) == to : S.Value}:
  %same : {W.run(fn,_,m) == to : S.Value}
  run
