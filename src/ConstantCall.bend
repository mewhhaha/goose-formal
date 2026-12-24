import Base
import ./Bits.bend as B
import ./EmissionRoom.bend as Room
import ./LebWrite.bend as LW
import ./Parts.bend as Parts
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAddress.bend as A
import ./SignedAddressMachine.bend as AM
import ./SignedConst.bend as SC
import ./SignedConstMachine.bend as SM
import ./Wasm.bend as W

# An address constant with a value that is not known. Its first byte is
# always there, so later calls can add to the bytes without its digits.
def digits(+x: Nat, wide: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,wide,SC.bytes(x),SC.bytes(SC.wide(x)))

def bytes(+x: Nat, +wide: Bool) -> List<&2,Nat>:
  Bool.pick(Nat,wide,66n,65n) <> digits(x,wide)

def spelled(+x: Nat, wide: Bool) -> {A.bytes(x,wide) == bytes(x,wide) : List<&2,Nat>}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def written(+xs: List<&2,Nat>, +x: Nat, +wide: Bool, +from: S.Value, it: {from == S.Good{S.Buffer{xs,A.bytes(x,wide)}} : S.Value}) ->
  {from == S.Good{S.Buffer{xs,bytes(x,wide)}} : S.Value}:
  %spelled(x,wide) : {from == S.Good{S.Buffer{xs,_}} : S.Value}
  it

def source(+xs: List<&2,Nat>, +x: Nat, +wide: Bool) ->
  {A.source(xs,x,wide) == S.Good{S.Buffer{xs,bytes(x,wide)}} : S.Value}:
  written(xs,x,wide,A.source(xs,x,wide),A.emitted(xs,x,wide))

# The compiled writer, given its run without the check of its stack.
# Both values are variables here, so the kernel never opens them.
def compiled(+code: W.Code, +ls: W.Locals, +m: Nat, +paths: S.Value, +to: S.Value, space: {W.reservation(code) == 56n : Nat},
             ran: {W.constant_result(code,ls,m) == paths : S.Value}, are: {paths == to : S.Value}) ->
  {W.signed_const(code,ls,m) == to : S.Value}:
  Equal.trans(S.Value,W.signed_const(code,ls,m),W.constant_result(code,ls,m),to,SM.checked(code,ls,m,space),
    Equal.trans(S.Value,W.constant_result(code,ls,m),paths,to,ran,are))

def paths(+xs: List<&2,Nat>, +x: Nat, +wide: Bool) ->
  {AM.paths(xs,x,wide) == S.Good{S.Buffer{xs,bytes(x,wide)}} : S.Value}:
  written(xs,x,wide,AM.paths(xs,x,wide),AM.emitted(xs,x,wide))

def size(+x: Nat, +wide: Bool) -> Z.Below(S.count(bytes(x,wide)),12n):
  %spelled(x,wide) : Z.Below(S.count(_),12n)
  Room.constant_size(x,wide)

# A callee adds its byte to a buffer that its caller passes on. The
# compiled writers keep every part, so both sides name the parts alike.
def apart(+xs: List<&2,Nat>, +z: Nat, +zs: List<&2,Nat>, +w: Nat) ->
  {S.concat(xs,z <> S.append(zs,w)) == S.concat(S.concat(xs,z <> zs),[w]) : List<&2,Nat>}:
  +parts = S.concat(S.concat(xs,z <> zs),[w])
  %Equal.sym(List<&2,Nat>,S.append(zs,w),S.concat(zs,[w]),LW.last(zs,w)) : {S.concat(xs,z <> _) == parts : List<&2,Nat>}
  Equal.sym(List<&2,Nat>,parts,S.concat(xs,z <> S.concat(zs,[w])),Parts.assoc(xs,z <> zs,[w]))

def counted(+zs: List<&2,Nat>, +w: Nat) -> {S.count(S.append(zs,w)) == 1n+S.count(zs) : Nat}:
  match zs:
    case Nil{}: {==}
    case z <> +rest:
      %Equal.sym(Nat,S.count(S.append(rest,w)),1n+S.count(rest),counted(rest,w)) : {1n+_ == 2n+S.count(rest) : Nat}
      {==}

def longer(+x: Nat, +wide: Bool, +w: Nat) -> Z.Below(S.count(Bool.pick(Nat,wide,66n,65n) <> S.append(digits(x,wide),w)),13n):
  %Equal.sym(Nat,S.count(S.append(digits(x,wide),w)),1n+S.count(digits(x,wide)),counted(digits(x,wide),w)) : Z.Below(1n+_,13n)
  size(x,wide)

# An entry condition on a length, as the bound that the size lemmas use.
# The length is a variable, so Bend never spells the bound itself.
def bounded(+n: Nat, ok: {Bool.not(Z.high(31n,n)) == True{} : Bool}) -> Z.Below(n,Z.weight(31n)):
  +bound = Z.weight(31n)
  +small = Bool.not(Z.high(31n,n))
  Room.inside(n,bound,Equal.trans(Bool,Nat.is_lt(n,bound),small,True{},Equal.sym(Bool,small,Nat.is_lt(n,bound),Z.within(31n,n)),ok))

def allowed(+n: Nat, room: Z.Below(n,Z.weight(31n))) -> {Bool.not(Z.high(31n,n)) == True{} : Bool}:
  +bound = Z.weight(31n)
  Equal.trans(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,bound),True{},Z.within(31n,n),Room.below(n,bound,room))

# A callee that adds nothing for one value of a flag leaves the buffer as it was.
def grown(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +n: Nat, +k: Nat, +cap: Nat, short: Z.Below(S.count(ys),1n+n),
          room: Z.Below(Nat.add(n,Nat.add(k,S.count(xs))),cap)) -> Z.Below(Nat.add(k,S.count(S.joined(xs,ys))),cap):
  match ys:
    case Nil{}: Room.start(n,Nat.add(k,S.count(xs)),cap,room)
    case +y <> +more: Room.grown(xs,y <> more,n,k,cap,short,room)

# One more part of the code, out of the bytes that the condition leaves.
# All numbers are variables here, for the same reason.
def spent(+n: Nat, +k: Nat, +x: Nat, +all: Nat, +cap: Nat, sum: {Nat.add(n,k) == all : Nat}, room: Z.Below(Nat.add(all,x),cap)) ->
  Z.Below(Nat.add(n,Nat.add(k,x)),cap):
  %B.associate(n,k,x) : Z.Below(_,cap)
  %Equal.sym(Nat,Nat.add(n,k),all,sum) : Z.Below(Nat.add(_,x),cap)
  room

def written_part(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +n: Nat, +k: Nat, +all: Nat, +cap: Nat, sum: {Nat.add(n,k) == all : Nat},
                 short: Z.Below(S.count(ys),1n+n), room: Z.Below(Nat.add(all,S.count(xs)),cap)) ->
  Z.Below(Nat.add(k,S.count(S.concat(xs,ys))),cap):
  Room.grown(xs,ys,n,k,cap,short,spent(n,k,S.count(xs),all,cap,sum,room))

def joined_part(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +n: Nat, +k: Nat, +all: Nat, +cap: Nat, sum: {Nat.add(n,k) == all : Nat},
                short: Z.Below(S.count(ys),1n+n), room: Z.Below(Nat.add(all,S.count(xs)),cap)) ->
  Z.Below(Nat.add(k,S.count(S.joined(xs,ys))),cap):
  grown(xs,ys,n,k,cap,short,spent(n,k,S.count(xs),all,cap,sum,room))
