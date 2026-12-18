import Base
import ./Bits.bend as B
import ./LebMachine.bend as H
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedConst.bend as K
import ./SignedMachine.bend as U
import ./SignedOp.bend as O
import ./SignedOpMachine.bend as P
import ./SignedWrite.bend as J
import ./Wasm.bend as W

def checked(+code: W.Code,+ls: W.Locals,+m: Nat,space: {W.reservation(code) == 56n : Nat}) ->
  {W.signed_const(code,ls,m) == W.constant_result(code,ls,m) : S.Value}:
  +v = W.constant_result(code,ls,m)
  %Equal.sym(Nat,W.reservation(code),56n,space) :
    {Bool.pick(S.Value,Nat.is_le(56n,_),v,S.Fault{}) == v : S.Value}
  {==}

def digit32(x: Nat) -> Nat:
  B.low(8n,B.masked(32n,B.low(32n,x),127n))

def plain(+x: Nat) -> {digit32(x) == B.low(7n,B.extend(31n,32n,B.low(32n,x))) : Nat}:
  +i = B.low(32n,x)
  %K.low(x) : {digit32(x) == _ : Nat}
  %M.retain(7n,1n,i) : {digit32(x) == _ : Nat}
  %M.low_mask(7n,25n,i) : {digit32(x) == B.low(8n,_) : Nat}
  {==}

def paths(+xs: List<&2,Nat>,+op: Nat,+v: Nat,upper: Cmp,digit: Nat) -> S.Value:
  U.range(S.lower_bound(6n,v),Cmp.is_ge(upper),O.result(xs,op,[digit]),P.paths(xs,op,v))

def emitted(+xs: List<&2,Nat>,+op: Nat,+v: Nat,+upper: Cmp,+d: Nat,
            cmp: {upper == Z.compare(v,64n) : Cmp},first: {d == B.low(7n,v) : Nat}) ->
  {paths(xs,op,v,upper,d) == O.result(xs,op,K.bytes(v)) : S.Value}:
  +goal = O.result(xs,op,K.bytes(v))
  +yes = O.result(xs,op,[B.low(7n,v)])
  +no = O.result(xs,op,O.bytes(v))
  +c = Z.compare(v,64n)
  +lo = S.lower_bound(6n,v)
  %Equal.sym(Cmp,upper,c,cmp) : {paths(xs,op,v,_,d) == goal : S.Value}
  %Equal.sym(Nat,d,B.low(7n,v),first) : {paths(xs,op,v,c,_) == goal : S.Value}
  %Equal.sym(S.Value,P.paths(xs,op,v),no,P.emitted(xs,op,v)) :
    {U.range(lo,Cmp.is_ge(c),yes,_) == goal : S.Value}
  %Equal.sym(S.Value,U.range(lo,Cmp.is_ge(c),yes,no),S.choose(J.predicate(6n,v,J.small(v)),yes,no),
    U.small(v,yes,no)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,J.small(v),S.bit(Z.fits(6n,v)),J.upper(v)) :
    {S.choose(J.predicate(6n,v,_),yes,no) == goal : S.Value}
  O.pick(lo,Z.fits(6n,v),xs,op,[B.low(7n,v)],O.bytes(v))

def paths32(+xs: List<&2,Nat>,+x: Nat) -> S.Value:
  U.range(S.lower_bound(6n,B.extend(31n,32n,B.low(32n,x))),Cmp.is_ge(Z.compare32(B.low(32n,x),64n)),
     S.Good{S.Buffer{xs,[65n,B.low(8n,B.masked(32n,B.low(32n,x),127n))]}},P.paths(xs,65n,B.extend(31n,32n,B.low(32n,x))))

def paths64(xs: List<&2,Nat>,+x: Nat) -> S.Value:
  paths(xs,66n,x,Z.compare(x,64n),H.digit(x))

def emitted32(+xs: List<&2,Nat>,+x: Nat) ->
  {paths32(xs,x) == O.result(xs,65n,K.bytes(B.extend(31n,32n,B.low(32n,x)))) : S.Value}:
  +i = B.low(32n,x)
  emitted(xs,65n,B.extend(31n,32n,B.low(32n,x)),Z.compare32(i,64n),digit32(x),K.compare(i),plain(x))

def emitted64(+xs: List<&2,Nat>,+x: Nat) ->
  {paths64(xs,x) == O.result(xs,66n,K.bytes(x)) : S.Value}:
  emitted(xs,66n,x,Z.compare(x,64n),H.digit(x),{==},H.plain(x))
