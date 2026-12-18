import Base
import ./Bits.bend as B
import ./CursorMachine.bend as C
import ./CursorGroups.bend as Q
import ./LebMachine.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMachine.bend as U
import ./SignedOp.bend as O
import ./Wasm.bend as W

def copied(ok: Bool,+xs: List<&2,Nat>,+ds: List<&2,Nat>) ->
  {S.within(ok,S.Good{S.Buffer{xs,ds}}) ==
   S.apply(~S.splice,S.buffer(xs),S.within(ok,S.Good{S.Buffer{Nil{},ds}})) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def append(+xs: List<&2,Nat>,+ds: List<&2,Nat>,+data: List<&2,Nat>) ->
  {W.append_groups(xs,S.Good{Q.result(ds,data,1n)}) == O.copy(xs,S.Good{Q.result(ds,data,1n)}) : S.Value}:
  +end = Nat.add(S.count(ds),1n)
  +buf = Q.patch(ds,data,1n)
  copied(Nat.is_le(end,S.count(buf)),xs,S.take_bytes(end,buf))

def scratch(op: Nat,x: Nat) -> S.Value:
  W.group_entry(True{},x,op <> S.zero_rows(10n),1n)

def slow(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {W.append_groups(xs,scratch(op,x)) == O.slow(xs,op,x) : S.Value}:
  +data : List<&2,Nat> = op <> S.zero_rows(10n)
  +written = S.slice_groups(True{},S.view(data),S.word(1n),S.word(x))
  +ds = Q.bytes(True{},x)
  %Equal.sym(S.Value,scratch(op,x),written,C.result(True{},data,1n,x)) :
    {W.append_groups(xs,_) == O.copy(xs,written) : S.Value}
  +exact = Q.valid(True{},data,1n,x,{==})
  %Equal.sym(S.Value,written,S.Good{Q.result(ds,data,1n)},exact) :
    {W.append_groups(xs,_) == O.copy(xs,written) : S.Value}
  %Equal.sym(S.Value,written,S.Good{Q.result(ds,data,1n)},exact) :
    {W.append_groups(xs,S.Good{Q.result(ds,data,1n)}) == O.copy(xs,_) : S.Value}
  append(xs,ds,data)

def fast(xs: List<&2,Nat>,op: Nat,+x: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[op,H.leading(x),H.digit(S.signed_shift(x,7n))]}}

def triplet(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {fast(xs,op,x) == O.fast(xs,op,x) : S.Value}:
  +q = S.signed_shift(x,7n)
  %Equal.sym(S.Value,O.fast(xs,op,x),O.result(xs,op,O.pair(x)),O.triplet(xs,op,x)) : {fast(xs,op,x) == _ : S.Value}
  %H.start_byte(x) : {fast(xs,op,x) == S.Good{S.Buffer{xs,[op,_,B.low(7n,q)]}} : S.Value}
  %H.plain(q) : {fast(xs,op,x) == S.Good{S.Buffer{xs,[op,H.leading(x),_]}} : S.Value}
  {==}

def paths(+xs: List<&2,Nat>,+op: Nat,+x: Nat) -> S.Value:
  U.range(S.lower_bound(13n,x),Bool.not(Z.fits(13n,x)),fast(xs,op,x),W.append_groups(xs,scratch(op,x)))

def emitted(+xs: List<&2,Nat>,+op: Nat,+x: Nat) ->
  {paths(xs,op,x) == O.result(xs,op,O.bytes(x)) : S.Value}:
  +lo = S.lower_bound(13n,x)
  +hi = Z.fits(13n,x)
  %O.emit(xs,op,x) : {paths(xs,op,x) == _ : S.Value}
  %triplet(xs,op,x) :
    {paths(xs,op,x) == S.choose(S.binary(S.And{},S.Exact{},S.bit(lo),S.bit(hi)),_,O.slow(xs,op,x)) : S.Value}
  %slow(xs,op,x) :
    {paths(xs,op,x) == S.choose(S.binary(S.And{},S.Exact{},S.bit(lo),S.bit(hi)),fast(xs,op,x),_) : S.Value}
  U.medium(lo,hi,fast(xs,op,x),W.append_groups(xs,scratch(op,x)))
