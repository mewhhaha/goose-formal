import Base
import ./Binding.bend as I
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./ConstantWrap.bend as Wrap
import ./Decimal.bend as N
import ./DecimalCapacity.bend as K
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Division.bend as V
import ./Grid.bend as G
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  H.turns(T.writer0())

def site() -> H.Site:
  H.site(T.writer0(),T.writer_room0())

# Appends the finished suffix, then restores the frame.
def rest() -> H.Rest:
  H.rest(T.writer0())

# The body starts with the buffer and the word. A caller supplies the
# same two arguments, so the proof covers a nested call as well.
def frame(xs: List<&2,Nat>,x: Nat,ptr: Nat) -> W.Locals:
  W.SetAt{1n,W.Wide{S.bits64(x)},W.SetAt{0n,W.Output{ptr,xs,H.spare(site()),W.Unknown{}},W.BaseLocals{}}}

# Compare the stated body and arguments without running them.
def started(+code: W.Code,+body: W.Code,+ls: W.Locals,+args: W.Locals,+m: Nat,+out: S.Value,
            same: {body == code : W.Code},call: {args == ls : W.Locals},ok: {W.run(body,args,m) == out : S.Value}) ->
  {W.run(code,ls,m) == out : S.Value}:
  %same : {W.run(_,ls,m) == out : S.Value}
  %call : {W.run(body,_,m) == out : S.Value}
  ok

def result(xs: List<&2,Nat>,zs: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,zs}}

# The copy after the loop, from any position of the finished array.
def copied(+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  H.settle(site(),rest(),W.Jump{0n,H.seed(site(),ls,ptr,xs,at,0n),H.state(site(),xs,H.digits(zs,at,mem))},m,limit)

def copied0(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(20n,ls,ptr,xs,[],mem,m,limit) == result(xs,[]) : S.Value}:
  {==}

def copied1(+d0: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(19n,ls,ptr,xs,[d0],mem,m,limit) == result(xs,[d0]) : S.Value}:
  {==}

def copied2(+d0: Nat,+d1: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(18n,ls,ptr,xs,[d0,d1],mem,m,limit) == result(xs,[d0,d1]) : S.Value}:
  {==}

def copied3(+d0: Nat,+d1: Nat,+d2: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(17n,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == result(xs,[d0,d1,d2]) : S.Value}:
  {==}

def copied4(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(16n,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == result(xs,[d0,d1,d2,d3]) : S.Value}:
  {==}

def copied5(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(15n,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4]) : S.Value}:
  {==}

def copied6(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(14n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5]) : S.Value}:
  {==}

def copied7(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(13n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6]) : S.Value}:
  {==}

def copied8(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(12n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}:
  {==}

def copied9(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(11n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}:
  {==}

def copied10(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(10n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}:
  {==}

def copied11(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(9n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}:
  {==}

def copied12(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(8n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}:
  {==}

def copied13(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(7n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}:
  {==}

def copied14(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(6n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}:
  {==}

def copied15(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(5n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}:
  {==}

def copied16(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(4n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}:
  {==}

def copied17(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(3n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}:
  {==}

def copied18(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(2n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}:
  {==}

def copied19(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+d18: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(1n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}:
  {==}

def copied20(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+d18: Nat,+d19: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {copied(0n,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19]) : S.Value}:
  {==}

def zero(at: Nat) -> {Nat.sub(at,0n) == at : Nat}:
  match at:
    case 0n: {==}
    case 1n+_: {==}

def drop(+at: Nat,j: Nat) -> {Nat.sub(Nat.add(j,at),j) == at : Nat}:
  match j:
    case 0n: zero(at)
    case 1n+i: drop(at,i)

def position(+at: Nat,j: Nat,+n: Nat,eq: {Nat.add(j,at) == n : Nat}) -> {Nat.sub(n,j) == at : Nat}:
  %eq : {Nat.sub(_,j) == at : Nat}
  drop(at,j)

def Beyond(n: Nat) -> Type:
  match n:
    case 21n+_: Unit
    case _: Empty

# The position and the digits together span the array.
def last(+at: Nat,+zs: List<&2,Nat>,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: {Nat.add(S.count(zs),at) == 20n : Nat}) ->
  {copied(at,ls,ptr,xs,zs,mem,m,limit) == result(xs,zs) : S.Value}:
  match zs:
    case Nil{}:
      %position(at,0n,20n,span) : {copied(_,ls,ptr,xs,[],mem,m,limit) == result(xs,[]) : S.Value}
      copied0(ls,ptr,xs,mem,m,limit)
    case +d0 <> Nil{}:
      %position(at,1n,20n,span) : {copied(_,ls,ptr,xs,[d0],mem,m,limit) == result(xs,[d0]) : S.Value}
      copied1(d0,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> Nil{}:
      %position(at,2n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1],mem,m,limit) == result(xs,[d0,d1]) : S.Value}
      copied2(d0,d1,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> Nil{}:
      %position(at,3n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == result(xs,[d0,d1,d2]) : S.Value}
      copied3(d0,d1,d2,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> Nil{}:
      %position(at,4n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == result(xs,[d0,d1,d2,d3]) : S.Value}
      copied4(d0,d1,d2,d3,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> Nil{}:
      %position(at,5n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4]) : S.Value}
      copied5(d0,d1,d2,d3,d4,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> Nil{}:
      %position(at,6n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5]) : S.Value}
      copied6(d0,d1,d2,d3,d4,d5,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> Nil{}:
      %position(at,7n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6]) : S.Value}
      copied7(d0,d1,d2,d3,d4,d5,d6,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> Nil{}:
      %position(at,8n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}
      copied8(d0,d1,d2,d3,d4,d5,d6,d7,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> Nil{}:
      %position(at,9n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}
      copied9(d0,d1,d2,d3,d4,d5,d6,d7,d8,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> Nil{}:
      %position(at,10n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}
      copied10(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> Nil{}:
      %position(at,11n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}
      copied11(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> Nil{}:
      %position(at,12n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}
      copied12(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> Nil{}:
      %position(at,13n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}
      copied13(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> Nil{}:
      %position(at,14n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}
      copied14(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> Nil{}:
      %position(at,15n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}
      copied15(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> Nil{}:
      %position(at,16n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}
      copied16(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> Nil{}:
      %position(at,17n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}
      copied17(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> Nil{}:
      %position(at,18n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}
      copied18(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> Nil{}:
      %position(at,19n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}
      copied19(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> Nil{}:
      %position(at,20n,20n,span) : {copied(_,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19],mem,m,limit) == result(xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19]) : S.Value}
      copied20(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +d20 <> +t:
      G.absurd({copied(at,ls,ptr,xs,d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> d20 <> t,mem,m,limit) ==
        result(xs,d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> d20 <> t) : S.Value},
        %span : Beyond(_)
        Unit{})

def stop(+n: Nat,+r: H.Rest,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+at: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {H.run(n,ops(),site(),r,ls,ptr,xs,at,0n,mem,m,limit) ==
   H.settle(site(),r,W.Jump{0n,H.seed(site(),ls,ptr,xs,at,0n),H.state(site(),xs,mem)},m,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

# One exact turn of the emitted body, with every check it performs.
def step(+n: Nat,+r: H.Rest,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+i: Nat,+y: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {H.run(1n+n,ops(),site(),r,ls,ptr,xs,1n+i,1n+y,mem,m,limit) ==
   H.turned(n,ops(),site(),r,ls,ptr,xs,1n+i,1n+y,S.difference(64n,i,0n),H.ascii(Nat.mod(1n+y,10n)),mem,m,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def under(i: Nat,n: Nat,fit: Z.Below(i,n)) -> {Nat.is_ge(i,n) == False{} : Bool}:
  match i n:
    case 0n 0n: match fit:
    case 1n+_ 0n: match fit:
    case 0n 1n+_: {==}
    case 1n+j 1n+k: under(j,k,fit)

def fits(i: Nat,n: Nat,fit: Z.Below(i,n)) -> {Nat.is_le(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 1n+_ 0n: match fit:
    case 0n 1n+_: {==}
    case 1n+j 1n+k: fits(j,k,fit)

# The low byte of the wrapped sum is the ASCII digit.
def digit(r: Nat,fit: Z.Below(r,10n)) -> {H.ascii(r) == Nat.add(48n,r) : Nat}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++s: G.absurd({H.ascii(10n+s) == Nat.add(48n,10n+s) : Nat},G.never(s,fit))

def checks(+a: Bool,+b: Bool,+c: Bool,+fail: S.Value,+next: S.Value,
           p: {a == False{} : Bool},q: {b == True{} : Bool},r: {c == True{} : Bool}) ->
  {S.choose(S.bit(a),fail,S.choose(S.bit(b),S.choose(S.bit(c),next,fail),fail)) == next : S.Value}:
  %Equal.sym(Bool,a,False{},p) : {S.choose(S.bit(_),fail,S.choose(S.bit(b),S.choose(S.bit(c),next,fail),fail)) == next : S.Value}
  %Equal.sym(Bool,b,True{},q) : {S.choose(S.bit(_),S.choose(S.bit(c),next,fail),fail) == next : S.Value}
  %Equal.sym(Bool,c,True{},r) : {S.choose(S.bit(_),next,fail) == next : S.Value}
  {==}

def open(+n: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+j: Nat,+x: Nat,+c: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
         below: Z.Below(j,20n) & (Z.Below(j,H.top(site())) & Z.Below(j,Nat.add(20n,H.extra(site()))))) ->
  {H.turned(n,ops(),site(),rest(),ls,ptr,xs,1n+j,x,S.difference(64n,j,0n),c,mem,m,limit) ==
   H.run(n,ops(),site(),rest(),H.carried(site(),ls,ptr,xs,1n+j,x,j,Nat.div(x,10n),c),ptr,xs,j,Nat.div(x,10n),W.SetAt{j,W.Small{c},mem},m,limit) : S.Value}:
  (p,wider) = below
  (q,short) = wider
  +r = rest()
  +top = H.top(site())
  +fail = H.settle(site(),r,W.Trap{},m,limit)
  +next = H.run(n,ops(),site(),r,H.carried(site(),ls,ptr,xs,1n+j,x,j,Nat.div(x,10n),c),ptr,xs,j,Nat.div(x,10n),W.SetAt{j,W.Small{c},mem},m,limit)
  %Equal.sym(Nat,S.difference(64n,j,0n),j,Wrap.sub_zero(64n,j)) :
    {H.turned(n,ops(),site(),r,ls,ptr,xs,1n+j,x,_,c,mem,m,limit) == next : S.Value}
  checks(Nat.is_ge(j,20n),Nat.is_le(j,top),Nat.is_le(Nat.add(j,1n),top),fail,next,under(j,20n,p),fits(j,top,q),
    %Equal.sym(Nat,Nat.add(j,1n),1n+j,A.swap(j,1n)) : {Nat.is_le(_,top) == True{} : Bool}
    fits(j,Nat.add(20n,H.extra(site())),short))

def wide(j: Nat,n: Nat,k: Nat,fit: Z.Below(j,n)) -> Z.Below(j,Nat.add(n,k)):
  match j n:
    case 0n 0n: match fit:
    case 1n+_ 0n: match fit:
    case 0n 1n+_: Unit{}
    case 1n+i 1n+l: wide(i,l,k,fit)

# Room for the position follows from the digits already stored.
def lower(+c: Nat,+j: Nat,span: {Nat.add(c,1n+j) == 20n : Nat}) -> Z.Below(j,20n):
  %span : Z.Below(j,_)
  %Equal.sym(Nat,Nat.add(c,1n+j),1n+Nat.add(c,j),A.right_succ(c,j)) : Z.Below(j,_)
  D.after_prefix(c,j)

def ranges(+j: Nat,first: Z.Below(j,20n),rest: Z.Below(j,20n) & Z.Below(j,20n)) ->
  Z.Below(j,20n) & (Z.Below(j,H.top(site())) & Z.Below(j,Nat.add(20n,H.extra(site())))):
  (p,q) = rest
  (first,(wide(j,20n,1n+H.extra(site()),p),wide(j,20n,H.extra(site()),q)))

def room(+j: Nat,fit: Z.Below(j,20n) & Z.Below(j,20n)) -> Z.Below(j,20n) & (Z.Below(j,H.top(site())) & Z.Below(j,Nat.add(20n,H.extra(site())))):
  (p,q) = fit
  ranges(j,p,C.twice(j,20n,q))

def again(+j: Nat,+y: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          span: {Nat.add(S.count(zs),1n+j) == 20n : Nat} & {Nat.add(S.count(zs),1n+j) == 20n : Nat},
          fits: Z.Below(Nat.div(1n+y,10n),K.power(j,10n)) & Z.Below(Nat.mod(1n+y,10n),10n),
          ih: @+next:W.Locals -> {Nat.add(1n+S.count(zs),j) == 20n : Nat} -> Z.Below(Nat.div(1n+y,10n),K.power(j,10n)) ->
            {H.run(j,ops(),site(),rest(),next,ptr,xs,j,Nat.div(1n+y,10n),H.digits(Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,j,mem),m,limit) ==
             result(xs,S.decimal(j,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)) : S.Value}) ->
  {H.run(1n+j,ops(),site(),rest(),ls,ptr,xs,1n+j,1n+y,H.digits(zs,1n+j,mem),m,limit) ==
   result(xs,S.decimal(1n+j,1n+y,zs)) : S.Value}:
  (here,there) = span
  (bound,small) = fits
  +after = rest()
  +r = Nat.mod(1n+y,10n)
  +q = Nat.div(1n+y,10n)
  +c = H.ascii(r)
  +old = H.digits(zs,1n+j,mem)
  +answer = result(xs,S.decimal(1n+j,1n+y,zs))
  +next = H.run(j,ops(),site(),after,H.carried(site(),ls,ptr,xs,1n+j,1n+y,j,q,c),ptr,xs,j,q,W.SetAt{j,W.Small{c},old},m,limit)
  +mid = H.turned(j,ops(),site(),after,ls,ptr,xs,1n+j,1n+y,S.difference(64n,j,0n),c,old,m,limit)
  Equal.trans(S.Value,H.run(1n+j,ops(),site(),after,ls,ptr,xs,1n+j,1n+y,old,m,limit),mid,answer,step(j,after,ls,ptr,xs,j,y,old,m,limit),
    Equal.trans(S.Value,mid,next,answer,open(j,ls,ptr,xs,j,1n+y,c,old,m,limit,room(j,C.twice(j,20n,lower(S.count(zs),j,here)))),
      %Equal.sym(Nat,H.ascii(r),Nat.add(48n,r),digit(r,small)) :
        {H.run(j,ops(),site(),after,H.carried(site(),ls,ptr,xs,1n+j,1n+y,j,q,c),ptr,xs,j,q,W.SetAt{j,W.Small{_},old},m,limit) == answer : S.Value}
      ih(H.carried(site(),ls,ptr,xs,1n+j,1n+y,j,q,c),
        %A.right_succ(S.count(zs),j) : {_ == 20n : Nat}
        there,bound)))

def ended(+k: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          span: {Nat.add(S.count(zs),k) == 20n : Nat}) ->
  {H.run(k,ops(),site(),rest(),ls,ptr,xs,k,0n,H.digits(zs,k,mem),m,limit) == result(xs,S.decimal(k,0n,zs)) : S.Value}:
  %Equal.sym(List<&2,Nat>,S.decimal(k,0n,zs),zs,D.nothing(k,zs)) :
    {H.run(k,ops(),site(),rest(),ls,ptr,xs,k,0n,H.digits(zs,k,mem),m,limit) == result(xs,_) : S.Value}
  Equal.trans(S.Value,H.run(k,ops(),site(),rest(),ls,ptr,xs,k,0n,H.digits(zs,k,mem),m,limit),copied(k,ls,ptr,xs,zs,mem,m,limit),result(xs,zs),
    stop(k,rest(),ls,ptr,xs,k,H.digits(zs,k,mem),m,limit),last(k,zs,ls,ptr,xs,mem,m,limit,span))

# Every turn stores one digit in front of the others. The position is
# the number of turns that may still be needed.
law traversal:
  for +k: Nat
  for +x: Nat
  for +ls: W.Locals
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +zs: List<&2,Nat>
  for +mem: W.Locals
  for +m: Nat
  for +limit: Nat
  for span: {Nat.add(S.count(zs),k) == 20n : Nat} & {Nat.add(S.count(zs),k) == 20n : Nat}
  for bound: Z.Below(x,K.power(k,10n))
  {H.run(k,ops(),site(),rest(),ls,ptr,xs,k,x,H.digits(zs,k,mem),m,limit) == result(xs,S.decimal(k,x,zs)) : S.Value}

def traversal(k,x,ls,ptr,xs,zs,mem,m,limit,span,bound):
  match k x:
    case +i 0n:
      (here,_) = span
      ended(i,ls,ptr,xs,zs,mem,m,limit,here)
    case 0n 1n++y:
      G.absurd({H.run(0n,ops(),site(),rest(),ls,ptr,xs,0n,1n+y,H.digits(zs,0n,mem),m,limit) == result(xs,S.decimal(0n,1n+y,zs)) : S.Value},G.never(y,bound))
    case 1n++j 1n++y:
      again(j,y,ls,ptr,xs,zs,mem,m,limit,span,
        N.places(9n,K.power(j,10n),1n+y,Nat.div(1n+y,10n),Nat.mod(1n+y,10n),bound,V.magnitude(1n+y,9n)),
        +next => eq => p => traversal(j,Nat.div(1n+y,10n),next,ptr,xs,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,mem,m,limit,
          R.duplicate(Nat,Nat.add(1n+S.count(zs),j),20n,eq),p))

def enter(+n: Nat,+r: H.Rest,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,+limit: Nat) ->
  {H.section(1n+n,ops(),site(),r,ptr,xs,x,m,limit) ==
   H.settle(site(),r,H.proceed(site(),W.End{},H.first(n,ops(),site(),ptr,xs,x,m),m,limit),m,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def begin(+n: Nat,+r: H.Rest,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,+limit: Nat) ->
  {H.section(1n+n,ops(),site(),r,ptr,xs,x,m,limit) ==
   H.run(n,ops(),site(),r,H.ready(site(),ptr,xs,x),ptr,xs,20n,x,H.cleared(),m,limit) : S.Value}:
  +f = H.first(n,ops(),site(),ptr,xs,x,m)
  Equal.trans(S.Value,H.section(1n+n,ops(),site(),r,ptr,xs,x,m,limit),H.settle(site(),r,H.proceed(site(),W.End{},f,m,limit),m,limit),H.follow(site(),r,f,m,limit),
    enter(n,r,ptr,xs,x,m,limit),
    %Equal.sym(W.Flow,H.proceed(site(),W.End{},f,m,limit),f,H.ended(site(),f,m,limit)) : {H.settle(site(),r,_,m,limit) == H.follow(site(),r,f,m,limit) : S.Value}
    H.followed(site(),r,f,m,limit))

def long(+n: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,+limit: Nat,rounds: {21n == n : Nat},fit: Z.Below(x,Z.weight(64n))) ->
  {H.section(n,ops(),site(),rest(),ptr,xs,x,m,limit) == result(xs,S.decimal(20n,x,[])) : S.Value}:
  %rounds : {H.section(_,ops(),site(),rest(),ptr,xs,x,m,limit) == result(xs,S.decimal(20n,x,[])) : S.Value}
  Equal.trans(S.Value,H.section(21n,ops(),site(),rest(),ptr,xs,x,m,limit),
    H.run(20n,ops(),site(),rest(),H.ready(site(),ptr,xs,x),ptr,xs,20n,x,H.cleared(),m,limit),result(xs,S.decimal(20n,x,[])),
    begin(20n,rest(),ptr,xs,x,m,limit),
    traversal(20n,x,H.ready(site(),ptr,xs,x),ptr,xs,[],H.cleared(),m,limit,({==},{==}),K.capacity(x,fit)))
