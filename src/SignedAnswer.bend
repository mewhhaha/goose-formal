import Base
import ./Bits.bend as B
import ./CursorGroups.bend as Q
import ./KnownNumber.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOp.bend as O
import ./SignedOpMachine.bend as M
import ./Wasm.bend as W

# What an instruction writer for a signed number leaves behind the bytes of its
# buffer. Both programs first write the opcode and the groups of the number to
# a scratch area of eleven bytes. The groups keep their name here, so that a
# proof about the caller doesn't write them out.
def answer(xs: List<&2,Nat>, op: Nat, x: Nat) -> S.Value:
  S.Good{S.Buffer{xs,op <> S.immediate(True{},x)}}

def groups(op: Nat, x: Nat) -> S.Value:
  S.slice_groups(True{},S.view(op <> S.zero_rows(10n)),S.word(1n),S.word(x))

def named(+xs: List<&2,Nat>, +op: Nat, +x: Nat) -> {O.slow(xs,op,x) == answer(xs,op,x) : S.Value}:
  %Equal.sym(List<&2,Nat>,S.immediate(True{},x),Q.bytes(True{},x),Q.encoded(True{},x)) :
    {O.slow(xs,op,x) == S.Good{S.Buffer{xs,op <> _}} : S.Value}
  O.written(xs,op,x)

def compiled(+xs: List<&2,Nat>, +op: Nat, +x: Nat) ->
  {answer(xs,op,x) == W.append_groups(xs,W.group_entry(True{},x,op <> S.zero_rows(10n),1n)) : S.Value}:
  %named(xs,op,x) : {_ == W.append_groups(xs,M.scratch(op,x)) : S.Value}
  Equal.sym(S.Value,W.append_groups(xs,M.scratch(op,x)),O.slow(xs,op,x),M.slow(xs,op,x))

# The source passes the scratch area to a function, which fails if the area does.
def passed(+xs: List<&2,Nat>, area: S.Value) ->
  {O.copy(xs,area) == S.seq(area,S.apply(~S.splice,S.buffer(xs),S.cursor_prefix(area))) : S.Value}:
  match area:
    case S.Good{a}: {==}
    case S.Fault{}: {==}

def source(+xs: List<&2,Nat>, +op: Nat, +x: Nat) ->
  {answer(xs,op,x) == S.seq(groups(op,x),S.apply(~S.splice,S.buffer(xs),S.cursor_prefix(groups(op,x)))) : S.Value}:
  %named(xs,op,x) : {_ == S.seq(groups(op,x),S.apply(~S.splice,S.buffer(xs),S.cursor_prefix(groups(op,x)))) : S.Value}
  passed(xs,groups(op,x))

# The lowest seven bits of any number fit in a byte. A caller's number can be
# a negative one, whose bits the kernel would count out to compare the masks.
def seven(+x: Nat) -> Z.Below(B.masked(64n,x,127n),Z.weight(8n)):
  K.masked(7n,57n,1n,8n,x,B.masked(64n,x,127n),{==},{==})
